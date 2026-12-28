/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified file. The IsSolution definition and finiteness statement are adapted
from FormalConjectures/ErdosProblems/1058.lean. The proofs below are new.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Two prime factors of a factorial plus one -/

set_option autoImplicit false

open Finset
open scoped Classical
namespace FactorialPrimes

section Differences

/-- The m-th forward difference of an integer sequence. -/
private def delta : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | m + 1, f => delta m (fun j => f (j+1) - f j)

private lemma delta_add (m : ℕ) (f g : ℕ → ℤ) (j : ℕ) :
    delta m (fun i => f i + g i) j = delta m f j + delta m g j := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [delta]
    rw [show (fun i => f (i+1) + g (i+1) - (f i + g i)) =
        (fun i => (f (i+1) - f i) + (g (i+1) - g i)) from funext (by intro i; ring)]
    exact ih _ _

private lemma delta_sub (m : ℕ) (f g : ℕ → ℤ) (j : ℕ) :
    delta m (fun i => f i - g i) j = delta m f j - delta m g j := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [delta]
    rw [show (fun i => f (i+1) - g (i+1) - (f i - g i)) =
        (fun i => (f (i+1) - f i) - (g (i+1) - g i)) from funext (by intro i; ring)]
    exact ih _ _

private lemma delta_scale (m : ℕ) (c : ℤ) (f : ℕ → ℤ) (j : ℕ) :
    delta m (fun i => c * f i) j = c * delta m f j := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [delta, ← mul_sub]
    exact ih _

private lemma delta_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (j : ℕ) :
    delta m (fun i => ∑ k ∈ s, f k i) j = ∑ k ∈ s, delta m (f k) j := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [delta, ← sum_sub_distrib]
    exact ih (fun k i => f k (i+1) - f k i)

private def term (v : ℤ) (s i : ℕ) : ℤ := v^i * (i : ℤ)^s

private lemma term_step (v : ℤ) (s : ℕ) :
    (fun i => term v s (i+1) - term v s i) =
      fun i => (v - 1) * term v s i +
        ∑ k ∈ range s, (v * s.choose k) * term v k i := by
  funext i
  have e : ((i : ℤ) + 1)^s =
      (∑ k ∈ range s, (i : ℤ)^k * s.choose k) + (i : ℤ)^s := by
    rw [add_pow, sum_range_succ]
    simp
  simp only [term, Nat.cast_add, Nat.cast_one, e, pow_succ v]
  have sum : (∑ k ∈ range s, (v * (s.choose k : ℤ)) * (v^i * (i : ℤ)^k)) =
      (v^i * v) * ∑ k ∈ range s, (i : ℤ)^k * s.choose k := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum]
  ring

/-- Each difference consumes a power of the index or gains a factor of two. -/
private lemma delta_factor (v : ℤ) (hv : 2 ∣ v - 1) (m d s j : ℕ) (h : s + d ≤ m) :
    (2 : ℤ)^d ∣ delta m (term v s) j := by
  induction m generalizing s d with
  | zero =>
    have : d = 0 := by omega
    simp [this]
  | succ m ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [delta, term_step, delta_add, delta_scale, delta_sum]
      apply dvd_add
      · rw [pow_succ']
        exact mul_dvd_mul hv (ih d s (by omega))
      · refine Finset.dvd_sum ?_
        intro k hk
        rw [delta_scale]
        have hk' := mem_range.mp hk
        exact dvd_mul_of_dvd_right (ih (d+1) k (by omega)) _

private lemma propagate {d : ℤ} (k : ℕ) (f : ℕ → ℤ)
    (h0 : ∀ i < k, d ∣ f i) (hδ : ∀ j, d ∣ delta k f j) :
    ∀ j, d ∣ f j := by
  induction k generalizing f with
  | zero => exact hδ
  | succ k ih =>
    have step : ∀ i, d ∣ f (i+1) - f i := ih (fun i => f (i+1) - f i)
      (fun i hi => dvd_sub (h0 _ (by omega)) (h0 _ (by omega))) hδ
    intro j
    induction j with
    | zero => exact h0 0 (by omega)
    | succ j hj => simpa using dvd_add (step j) hj

end Differences

/-- A pair of exponents indexing a monomial. -/
abbrev Index (R S : ℕ) := Fin R × Fin S

def value {R S : ℕ} (F : Index R S → ℕ) (x y : ℕ) : ℕ :=
  ∑ z, F z * x^z.1.val * y^z.2.val

private lemma value_delta {R S : ℕ} (F : Index R S → ℕ)
    (C T D j : ℕ) (ht : (2 : ℤ) ∣ (T : ℤ) - 1) :
    (2 : ℤ)^D ∣ delta (D+S) (fun y => (value F (C*T^y) y : ℤ)) j := by
  have e : (fun y => (value F (C*T^y) y : ℤ)) =
      fun y => ∑ z : Index R S, ((F z : ℤ) * (C : ℤ)^z.1.val) *
        term ((T : ℤ)^z.1.val) z.2.val y := by
    funext y
    simp only [value, term, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    apply sum_congr rfl
    intro z _
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm y]
    ring
  rw [e, delta_sum]
  refine Finset.dvd_sum ?_
  intro z _
  rw [delta_scale]
  apply dvd_mul_of_dvd_right
  apply delta_factor
  · simpa using ht.trans (sub_dvd_pow_sub_pow (T : ℤ) 1 z.1.val)
  · have := z.2.isLt
    omega

/-- A single list of D+S residues determines all values on an exponential progression. -/
private lemma extend_values {R S : ℕ} (F G : Index R S → ℕ)
    (C T D : ℕ) (ht : (2 : ℤ) ∣ (T : ℤ) - 1)
    (h : ∀ y < D+S, value F (C*T^y) y ≡ value G (C*T^y) y [MOD 2^D]) :
    ∀ y, value F (C*T^y) y ≡ value G (C*T^y) y [MOD 2^D] := by
  intro y
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
  refine propagate (D+S) (fun i => (value G (C*T^i) i : ℤ) - value F (C*T^i) i) ?_ ?_ y
  · intro i hi
    have hi' := (Int.natCast_modEq_iff.mpr (h i hi)).dvd
    simpa using hi'
  · intro i
    rw [delta_sub]
    exact dvd_sub (value_delta G C T D i ht) (value_delta F C T D i ht)

private lemma small_relation (R S B D C T : ℕ) (hsize : D*(D+S) < B*(R*S))
    (ht : (2 : ℤ) ∣ (T : ℤ) - 1) :
    ∃ F G : Index R S → ℕ, F ≠ G ∧ (∀ z, F z < 2^B) ∧ (∀ z, G z < 2^B) ∧
      ∀ y, value F (C*T^y) y ≡ value G (C*T^y) y [MOD 2^D] := by
  let code : (Index R S → Fin (2^B)) → Fin (D+S) → Fin (2^D) :=
    fun F y => ⟨value (fun z => (F z).val) (C*T^y.val) y.val % 2^D, Nat.mod_lt _ (by positivity)⟩
  have hc : Fintype.card (Fin (D+S) → Fin (2^D)) <
      Fintype.card (Index R S → Fin (2^B)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Index, Fintype.card_prod, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hsize
  obtain ⟨F,G,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  refine ⟨fun z => (F z).val, fun z => (G z).val, ?_, fun z => (F z).isLt, fun z => (G z).isLt,
    extend_values _ _ C T D ht ?_⟩
  · exact fun h => hne (funext fun z => Fin.ext (congrFun h z))
  · intro y hy
    exact congrArg Fin.val (congrFun eq ⟨y,hy⟩)

section Interpolation

open Polynomial Matrix
open scoped Matrix
variable {R S : ℕ}

/-- In each column the entry degrees agree, so every permutation term
has the same degree. Its top coefficient can be read off before expansion. -/
private lemma det_top (M : Matrix (Fin R) (Fin R) ℤ[X]) (d : Fin R → ℕ)
    (hn : ∀ i j, M i j ≠ 0) (hd : ∀ i j, (M i j).natDegree = d j) :
    M.det.natDegree ≤ ∑ j, d j ∧
    M.det.coeff (∑ j, d j) = (M.map Polynomial.leadingCoeff).det := by
  have deg (σ : Equiv.Perm (Fin R)) :
      (∏ j, M (σ j) j).natDegree = ∑ j, d j := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => hn (σ j) j)]
    exact sum_congr rfl (fun j _ => hd _ j)
  constructor
  · rw [det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    rw [Units.smul_def]
    exact (natDegree_smul_le _ _).trans (deg σ).le
  · rw [det_apply, det_apply, finsetSum_coeff]
    refine sum_congr rfl ?_
    intro σ _
    have hc : (∏ j, M (σ j) j).coeff (∑ j, d j) = ∏ j, (M (σ j) j).leadingCoeff := by
      rw [← deg σ, ← leadingCoeff, Polynomial.leadingCoeff_prod]
    simp only [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, hc, Matrix.map_apply]

private noncomputable def shifts (g : Fin R → ℤ[X]) (q a : ℤ) : Matrix (Fin R) (Fin R) ℤ[X] :=
  Matrix.of fun k r =>
    C ((q^r.val)^k.val) * (g r).comp (X + C (a * (k.val : ℤ)))

/-- A shifted polynomial determinant has a Vandermonde top coefficient. -/
private lemma shifts_regular (g : Fin R → ℤ[X]) (hg : ∀ r, g r ≠ 0)
    (q a : ℤ) (hq : 1 < q) :
    (shifts g q a).det ≠ 0 ∧ (shifts g q a).det.natDegree ≤ ∑ r, (g r).natDegree := by
  let v := fun r : Fin R => q^r.val
  let M := shifts g q a
  have ne (k r : Fin R) : (v r)^k.val ≠ 0 := by
    have : q ≠ 0 := by omega
    exact pow_ne_zero _ (pow_ne_zero _ this)
  have lc (k r : Fin R) : (M k r).leadingCoeff = (g r).leadingCoeff * (v r)^k.val := by
    change (C ((v r)^k.val) * (g r).comp (X+C (a*(k.val : ℤ)))).leadingCoeff = _
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_X_add_C, one_pow, mul_one, mul_comm]
  have hn (k r : Fin R) : M k r ≠ 0 := by
    rw [← leadingCoeff_ne_zero, lc]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hg r)) (ne k r)
  have hd (k r : Fin R) : (M k r).natDegree = (g r).natDegree := by
    change (C ((v r)^k.val) * (g r).comp (X+C (a*(k.val : ℤ)))).natDegree = _
    rw [natDegree_C_mul (ne k r), natDegree_comp, natDegree_X_add_C, mul_one]
  obtain ⟨bd, hc⟩ := det_top M (fun r => (g r).natDegree) hn hd
  refine ⟨?_, bd⟩
  have id : M.map Polynomial.leadingCoeff =
      Matrix.of (fun k r => (g r).leadingCoeff * (vandermonde v)ᵀ k r) := by
    ext k r
    simpa only [Matrix.map_apply, of_apply, transpose_apply, vandermonde_apply] using lc k r
  have vi : Function.Injective v := by
    intro i j h
    exact Fin.ext ((pow_right_strictMono₀ hq).injective h)
  rw [id, Matrix.det_mul_row, det_transpose] at hc
  have prod_ne : (∏ i, (g i).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (hg i))
  have good := mul_ne_zero prod_ne (Matrix.det_vandermonde_ne_zero_iff.mpr vi)
  intro h
  change M.det = 0 at h
  rw [h, coeff_zero] at hc
  exact good hc.symm

private noncomputable def layer (F G : Index R S → ℕ) (r : Fin R) : ℤ[X] :=
  ∑ s : Fin S, C ((F (r,s) : ℤ) - G (r,s)) * X^s.val

private lemma layer_coeff (F G : Index R S → ℕ) (r : Fin R) (s : Fin S) :
    (layer F G r).coeff s.val = (F (r,s) : ℤ) - G (r,s) := by
  simp only [layer, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  simp

private lemma layer_bound (F G : Index R S → ℕ) (r : Fin R) :
    (layer F G r).natDegree ≤ S := by
  apply natDegree_sum_le_of_forall_le
  intro s _
  exact (natDegree_C_mul_X_pow_le _ _).trans s.isLt.le

private lemma layer_eval (F G : Index R S → ℕ) (x y : ℕ) :
    (value F x y : ℤ) - value G x y =
      ∑ r : Fin R, (layer F G r).eval (y : ℤ) * (x : ℤ)^r.val := by
  simp only [value, Index, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Fintype.sum_prod_type,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  simp only [layer, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
  exact sum_congr rfl (fun s _ => by ring)

private noncomputable def pad (f : ℤ[X]) : ℤ[X] := if f = 0 then 1 else f

private lemma pad_ne (f : ℤ[X]) : pad f ≠ 0 := by
  by_cases h : f = 0 <;> simp [pad, h]

/-- A complete run of R geometric shifts through a common zero forces
a zero of a polynomial in the second coordinate only. -/
private lemma shifts_vanish (F G : Index R S → ℕ) (hne : F ≠ G) (x y q a : ℕ)
    (hx : 0 < x)
    (hz : ∀ k : Fin R, value F (x*q^k.val) (y+a*k.val) = value G (x*q^k.val) (y+a*k.val)) :
    (shifts (fun r => pad (layer F G r)) q a).det.eval (y : ℤ) = 0 := by
  let M := shifts (fun r => pad (layer F G r)) (q : ℤ) (a : ℤ)
  let w := fun r : Fin R => if layer F G r = 0 then (0 : ℤ) else (x : ℤ)^r.val
  have wn : w ≠ 0 := by
    intro e
    apply hne
    funext z
    rcases z with ⟨r,s⟩
    have hr : layer F G r = 0 := by
      by_contra hh
      have bad := congrFun e r
      simp only [w, ite_eq_right hh, Pi.zero_apply] at bad
      exact (pow_ne_zero _ (by omega : (x : ℤ) ≠ 0)) bad
    have eq := layer_coeff F G r s
    rw [hr, coeff_zero] at eq
    omega
  let E := evalRingHom (y : ℤ)
  have null : E.mapMatrix M *ᵥ w = 0 := by
    funext k
    change (∑ r, (M k r).eval (y : ℤ) * w r) = 0
    have row := layer_eval F G (x*q^k.val) (y+a*k.val)
    rw [hz k, sub_self] at row
    refine Eq.trans ?_ row.symm
    apply sum_congr rfl
    intro r _
    by_cases hr : layer F G r = 0
    · simp [w, hr]
    · simp only [w, ite_eq_right hr, M, shifts, of_apply, pad, eval_mul, eval_C,
        eval_comp, eval_add, eval_X, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r.val k.val]
      ring
  change E M.det = 0
  rw [RingHom.map_det]
  by_contra h
  exact wn (Matrix.eq_zero_of_mulVec_eq_zero h null)

/-- A rectangular grid of shifted zeros is too big for a nonzero relation. -/
private lemma grid_limit {I : Type} [Fintype I] (F G : Index R S → ℕ) (hne : F ≠ G)
    (x y : I → ℕ) (q a : ℕ) (hq : 1 < q) (hx : ∀ i, 0 < x i)
    (hy : Function.Injective y)
    (hz : ∀ i (k : Fin R), value F (x i*q^k.val) (y i+a*k.val) =
      value G (x i*q^k.val) (y i+a*k.val)) :
    Fintype.card I ≤ R*S := by
  let g := fun r => pad (layer F G r)
  let h := (shifts g q a).det
  obtain ⟨hn,hd⟩ := shifts_regular g (fun _ => pad_ne _) q a (by omega)
  have hr : ∀ i : I, (y i : ℤ) ∈ h.roots := fun i =>
    (Polynomial.mem_roots hn).mpr (shifts_vanish F G hne (x i) (y i) q a (hx i) (hz i))
  let tag := fun i => (y i : ℤ)
  have ht : Function.Injective tag := fun i j e => hy (Int.ofNat_injective e)
  calc
    Fintype.card I = #(univ.image tag) := by rw [card_image_of_injective _ ht, card_univ]
    _ ≤ h.roots.toFinset.card := by
      apply card_le_card
      intro z he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact Multiset.mem_toFinset.mpr (hr i)
    _ ≤ h.roots.card := Multiset.toFinset_card_le _
    _ ≤ h.natDegree := Polynomial.card_roots' _
    _ ≤ ∑ r, (g r).natDegree := hd
    _ ≤ ∑ _r : Fin R, S := by
      apply sum_le_sum
      intro r _
      by_cases eq : layer F G r = 0
      · simp [g, pad, eq]
      · simpa [g, pad, eq] using layer_bound F G r
    _ = R*S := by simp

end Interpolation

section Grid

private lemma value_congr {R S x x' M : ℕ} (F : Index R S → ℕ) (y : ℕ)
    (hx : x ≡ x' [MOD M]) : value F x y ≡ value F x' y [MOD M] := by
  unfold value
  generalize (Finset.univ : Finset (Index R S)) = t
  induction t using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert z t hz ih =>
    rw [sum_insert hz, sum_insert hz]
    exact (((hx.pow z.1.val).mul_left (F z)).mul_right _).add ih

private lemma value_lt {R S X Y B w D x y : ℕ} (F : Index R S → ℕ)
    (hc : ∀ z, F z < 2^B) (hx : x ≤ 2^X) (hy : y ≤ 2^Y) (hm : R*S ≤ 2^w)
    (hbound : w+B+X*R+Y*S < D) : value F x y < 2^D := by
  calc
    value F x y ≤ ∑ _z : Index R S, (2^B * 2^(X*R) * 2^(Y*S) : ℕ) := by
      apply sum_le_sum
      intro z _
      rw [pow_mul, pow_mul]
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul (hc z).le
          ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (by positivity) z.1.isLt.le))
      · exact (Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right (by positivity) z.2.isLt.le)
    _ = (R*S) * (2^B * 2^(X*R) * 2^(Y*S)) := by simp [Index]
    _ ≤ 2^w * (2^B * 2^(X*R) * 2^(Y*S)) := Nat.mul_le_mul_right _ hm
    _ = 2^(w+B+X*R+Y*S) := by rw [pow_add, pow_add, pow_add]; ring
    _ < 2^D := Nat.pow_lt_pow_right (by decide) hbound

private lemma value_eq {R S X Y B w D x y C T : ℕ} (F G : Index R S → ℕ)
    (hf : ∀ z, F z < 2^B) (hg : ∀ z, G z < 2^B)
    (hx : x ≤ 2^X) (hy : y ≤ 2^Y) (hm : R*S ≤ 2^w) (hbound : w+B+X*R+Y*S < D)
    (h : x ≡ C*T^y [MOD 2^D])
    (he : value F (C*T^y) y ≡ value G (C*T^y) y [MOD 2^D]) :
    value F x y = value G x y :=
  ((value_congr F y h).trans (he.trans (value_congr G y h).symm)).eq_of_lt_of_lt
    (value_lt F hf hx hy hm hbound) (value_lt G hg hx hy hm hbound)

private lemma distinct {p q i j r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (he : (p^2)^i * (q^2)^j = (p^2)^r * (q^2)^s) : i = r ∧ j = s := by
  have exp (a b : ℕ) : ((p^2)^a * (q^2)^b).factorization =
      Finsupp.single p (2*a) + Finsupp.single q (2*b) := by
    rw [Nat.factorization_mul (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ hq.ne_zero)), ← pow_mul, ← pow_mul,
      hp.factorization_pow, hq.factorization_pow]
  have h := congrArg Nat.factorization he
  rw [exp, exp] at h
  have e₁ := DFunLike.congr_fun h p
  have e₂ := DFunLike.congr_fun h q
  simp [hd, hd.symm] at e₁ e₂
  omega

private lemma match_grid {P Q L A E T M i j : ℕ}
    (hp : P * T^E ≡ 1 [MOD M]) (hq : T^A ≡ Q [MOD M]) (hi : i ≤ L) :
    P^(L-i)*Q^j ≡ P^L*T^(E*i+A*j) [MOD M] := by
  have e := (hp.pow i).symm.mul (hq.pow j).symm
  rw [one_pow, one_mul, mul_pow] at e
  have f := e.mul_left (P^(L-i))
  rwa [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi,
    mul_assoc, ← pow_mul, ← pow_mul, ← pow_add] at f

/-- The grid identity and two size bounds are incompatible with a long progression.
The variable j is allowed an extra R steps to accommodate all rows of the determinant. -/
private lemma grid_impossible {p q L R S A E B D X Y w T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (ht : (2 : ℤ) ∣ (T : ℤ) - 1)
    (h₁ : p^2 * T^E ≡ 1 [MOD 2^D]) (h₂ : T^A ≡ q^2 [MOD 2^D])
    (hsize : D*(D+S) < B*(R*S)) (hgrid : R*S < L*L) (hr : 0 < R)
    (hm : R*S ≤ 2^w) (hbound : w+B+X*R+Y*S < D)
    (hx : ∀ i j : ℕ, i ≤ L → j ≤ L+R → (p^2)^i*(q^2)^j ≤ 2^X)
    (hy : ∀ i j : ℕ, i ≤ L → j ≤ L+R → E*i+A*j ≤ 2^Y) : False := by
  obtain ⟨F,G,hne,hf,hg,he⟩ := small_relation R S B D ((p^2)^L) T hsize ht
  let x : Index L L → ℕ := fun z => (p^2)^(L-z.1.val)*(q^2)^z.2.val
  let y : Index L L → ℕ := fun z => E*z.1.val + A*z.2.val
  have matchxy (z : Index L L) : x z ≡ (p^2)^L*T^(y z) [MOD 2^D] :=
    match_grid h₁ h₂ z.1.isLt.le
  have small (z : Index L L) : x z < 2^D := by
    have : X ≤ X*R := Nat.le_mul_of_pos_right X hr
    exact (hx _ _ (Nat.sub_le _ _) (z.2.isLt.le.trans (Nat.le_add_right _ _))).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have inj : Function.Injective y := by
    intro z z' eq
    have e := matchxy z
    rw [eq] at e
    have same := (e.trans (matchxy z').symm).eq_of_lt_of_lt (small z) (small z')
    obtain ⟨e₁,e₂⟩ := distinct hp hq hd same
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext e₂)
  have pos (z : Index L L) : 0 < x z := by
    have := hp.pos
    have := hq.pos
    unfold x
    positivity
  have nz : 1 < q^2 := Nat.one_lt_pow (by decide) hq.one_lt
  have zeros (z : Index L L) (k : Fin R) :
      value F (x z*(q^2)^k.val) (y z+A*k.val) =
      value G (x z*(q^2)^k.val) (y z+A*k.val) := by
    simp only [x, y, mul_assoc, ← pow_add, add_assoc, ← mul_add]
    have lt : z.2.val+k.val ≤ L+R := Nat.add_le_add z.2.isLt.le k.isLt.le
    exact value_eq F G hf hg (hx _ _ (Nat.sub_le _ _) lt) (hy _ _ z.1.isLt.le lt)
      hm hbound (match_grid h₁ h₂ z.1.isLt.le) (he _)
  have bad := grid_limit F G hne x y (q^2) A nz pos inj zeros
  simp only [Index, Fintype.card_prod, Fintype.card_fin] at bad
  exact hgrid.not_ge bad

end Grid

section Precision

private lemma square_one {z : ℕ} (hz : Odd z) : z^2 ≡ 1 [MOD 4] := by
  obtain ⟨j,rfl⟩ := hz.exists_bit1
  rw [show (2*j+1)^2 = 4*(j*j+j)+1 by ring]
  exact Nat.ModEq.modulus_mul_add

/-- Squaring gains one factor of two in the difference from 1. -/
private lemma square_gain {z m : ℕ} (hz : Odd z) (h : z ≡ 1 [MOD m]) :
    z^2 ≡ 1 [MOD m*2] := by
  obtain ⟨j, hj⟩ := hz.exists_bit1
  have he : z+1 = (j+1)*2 := by omega
  have e := (h.mul_right (j+1)).mul_right' 2
  rw [mul_assoc, mul_assoc 1, ← he, mul_add, mul_one, one_mul, add_comm z 1,
    ← sq] at e
  exact Nat.ModEq.add_right_cancel' z e

private lemma period {z : ℕ} (hz : Odd z) (d : ℕ) :
    z^(2^d) ≡ 1 [MOD 2^d] := by
  induction d with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ d ih =>
    rw [pow_succ, pow_mul]
    exact square_gain hz.pow ih

private lemma remove_square {z d : ℕ} (hz : z ≡ 1 [MOD 4])
    (h : z^2 ≡ 1 [MOD 2^(d+1)]) : z ≡ 1 [MOD 2^d] := by
  change z % 4 = 1 % 4 at hz
  let j := (z+1)/2
  have hj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have he : z+1 = j*2 := by dsimp [j]; omega
  have e : z*(j*2) ≡ 1*(j*2) [MOD 2^(d+1)] := by
    rw [← he, one_mul, mul_add, mul_one, ← sq, add_comm z 1]
    exact h.add_right z
  rw [← mul_assoc, ← mul_assoc, pow_succ] at e
  exact Nat.ModEq.cancel_right_of_coprime (hj.coprime_two_left.pow_left d)
    (Nat.ModEq.mul_right_cancel' (by decide : 2 ≠ 0) e)

/-- Precision lost through a common power of two in the exponents is bounded
by the bit length of either nonzero exponent. -/
private lemma reduce_exponents {P Q D k a b : ℕ}
    (hp : P ≡ 1 [MOD 4]) (hq : Q ≡ 1 [MOD 4])
    (ha : a ≤ 2^k) (hb : b ≤ 2^k) (hne : 0 < a+b)
    (h : P^a * Q^b ≡ 1 [MOD 2^(D+k)]) :
    ∃ A E : ℕ, A ≤ a ∧ E ≤ b ∧ (Odd A ∨ Odd E) ∧ P^A * Q^E ≡ 1 [MOD 2^D] := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    exact ⟨a,b,le_rfl,le_rfl,by simp only [Nat.odd_iff]; omega,h⟩
  | succ k ih =>
    by_cases odd : Odd a ∨ Odd b
    · exact ⟨a,b,le_rfl,le_rfl,odd,h.of_dvd (pow_dvd_pow 2 (Nat.le_add_right _ _))⟩
    simp only [Nat.odd_iff] at odd
    rw [pow_succ] at ha hb
    have ae : a = a/2*2 := by omega
    have be : b = b/2*2 := by omega
    have one : P^(a/2) * Q^(b/2) ≡ 1 [MOD 4] := by
      simpa only [one_pow, mul_one] using (hp.pow (a/2)).mul (hq.pow (b/2))
    have e : (P^(a/2)*Q^(b/2))^2 ≡ 1 [MOD 2^(D+k+1)] := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← ae, ← be]
      exact h
    obtain ⟨A,E,l,r,o,s⟩ := ih (a := a/2) (b := b/2) (by omega) (by omega) (by omega)
      (remove_square one e)
    exact ⟨A,E,by omega,by omega,o,s⟩

private lemma power_inverse {A z d D : ℕ} (hz : Odd z) (h : A*d ≡ 1 [MOD 2^D]) :
    z^(A*d) ≡ z [MOD 2^D] := by
  by_cases hD : D = 0
  · subst D
    exact Nat.modEq_one
  have big := Nat.one_lt_pow hD (by decide : 1 < 2)
  have hpos : 1 ≤ A*d := by
    by_contra! bad
    have hz' : A*d = 0 := by omega
    rw [hz'] at h
    exact Nat.zero_ne_one (h.eq_of_lt_of_lt (by omega) big)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hpos).mp h.symm
  rw [show A*d = 2^D*j + 1 by omega, pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using ((period hz D).pow j).mul_right z

private lemma parameter {P Q A E D : ℕ} (hp : Odd P) (hq : Odd Q) (ha : Odd A)
    (h : P^A*Q^E ≡ 1 [MOD 2^D]) :
    ∃ T : ℕ, (2 : ℤ) ∣ (T : ℤ) - 1 ∧ P*T^E ≡ 1 [MOD 2^D] ∧ T^A ≡ Q [MOD 2^D] := by
  obtain ⟨d,_,hd⟩ := Nat.exists_mul_mod_eq_of_coprime 1 (ha.coprime_two_right.pow_right D)
    (by positivity)
  have ep := power_inverse hp (show A*d ≡ 1 [MOD 2^D] from hd)
  have eq := power_inverse hq (show A*d ≡ 1 [MOD 2^D] from hd)
  refine ⟨Q^d, ?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := (show Odd (Q^d) from hq.pow).exists_bit1
    rw [hj]
    push_cast
    exact ⟨(j : ℤ), by ring⟩
  · have he := h.pow d
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm E d, pow_mul Q d, one_pow] at he
    exact (ep.symm.mul_right _).trans he
  · rwa [← pow_mul, mul_comm d A]

end Precision

section Sizes

/-- Exponential growth eventually pays for all the bits of precision and all
the coefficients. The round cutoff keeps the remaining estimates integral. -/
private lemma plenty {w : ℕ} (hw : 100 ≤ w) :
    8*(1024*w)^4 + 4*w ≤ 2^(w-1) := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ w hw ih =>
    rw [show w+1-1 = w-1+1 by omega, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hw
    linarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4)]

private lemma budget {w : ℕ} (hw : 100 ≤ w) :
    w + (1024*w)^4 + 64*w*(1024*w)^2*(8*(1024*w)) + 4*w*(1024*w)^3 <
      2*(1024*w)^4 := by
  have h₁ : w ≤ w^4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 1 ≤ 4)
  linarith only [hw, h₁]

private lemma no_progression {p q w A E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) (hw : 100 ≤ w)
    (hp' : p ≤ 2^(2*w)) (hq' : q ≤ 2^(2*w))
    (ha : A ≤ 2^(2*w)) (he : E ≤ 2^(2*w)) (ho : Odd A)
    (h : (p^2)^A * (q^2)^E ≡ 1 [MOD 2^(2*(1024*w)^4)]) : False := by
  let u := 1024*w
  have hu : 0 < u := by unfold u; omega
  have hu₂ : u ≤ u^2 := by simpa using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  have hu₄ : u^2 ≤ u^4 := Nat.pow_le_pow_right hu (by decide)
  have hu₈ : u^7 ≤ u^8 := Nat.pow_le_pow_right hu (by decide)
  have fit : 8*u^4 ≤ 2^w :=
    ((Nat.le_add_right _ _).trans (plenty hw)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨T,ht,h₁,h₂⟩ := parameter (show Odd (p^2) from hpo.pow) (show Odd (q^2) from hqo.pow) ho h
  have small {i j : ℕ} (hi : i ≤ 4*u^2) (hj : j ≤ 4*u^2+8*u) :
      i+j ≤ 16*u^2 := by omega
  apply grid_impossible (L := 4*u^2) (R := 8*u) (S := u^3) (B := u^4)
    (X := 64*w*u^2) (Y := 4*w) (w := w) hp hq hd ht h₁ h₂
  · change 2*u^4 * (2*u^4+u^3) < u^4 * (8*u*u^3)
    linarith only [hu₈, show 0 < u^8 by positivity]
  · linarith only [show 0 < u^4 by positivity]
  · positivity
  · convert fit using 1
    ring
  · exact budget hw
  · intro i j hi hj
    calc
      _ ≤ ((2^(2*w))^2)^i*((2^(2*w))^2)^j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp' 2) _)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' 2) _)
      _ = 2^((2*w*2)*(i+j)) := by rw [← pow_add, ← pow_mul, ← pow_mul, mul_assoc (2*w)]
      _ ≤ 2^((2*w*2)*(16*u^2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (small hi hj))
      _ = _ := by ring
  · intro i j hi hj
    have h₂w : 2^w*2 ≤ 2^(2*w) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      E*i+A*j ≤ 2^(2*w)*i + 2^(2*w)*j :=
        Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ ha)
      _ = 2^(2*w)*(i+j) := (mul_add _ _ _).symm
      _ ≤ 2^(2*w)*2^(2*w) := Nat.mul_le_mul_left _ ((small hi hj).trans (by omega))
      _ = 2^(4*w) := by rw [← pow_add]; ring

end Sizes

section Factorials

open Nat

private lemma two_dvd_factorial (k : ℕ) : 2^k ∣ (2*k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, factorial_succ, pow_succ']
    exact mul_dvd_mul (by omega : 2 ∣ 2*k+1+1)
      (ih.trans (factorial_dvd_factorial (Nat.le_succ _)))

private lemma factor_pair {p q m : ℕ} (hm : 0 < m)
    (hs : ∀ r : ℕ, r.Prime → r ∣ m → r = p ∨ r = q) :
    ∃ a b : ℕ, m = p^a*q^b := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 1
    · exact ⟨0,0,by simp [he]⟩
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd he
    have which := hs r hr hd
    obtain ⟨t,rfl⟩ := hd
    have ht : 0 < t := Nat.pos_of_mul_pos_left hm
    have lt : t < r*t := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt ht
    obtain ⟨a,b,eq⟩ := ih t lt ht (fun s h₁ h₂ => hs s h₁ (h₂.trans (dvd_mul_left t r)))
    rcases which with rfl|rfl
    · exact ⟨a+1,b,by rw [eq, pow_succ]; ring⟩
    · exact ⟨a,b+1,by rw [eq, pow_succ]; ring⟩

private lemma exponent_bound {p a n w : ℕ} (hp : 2 ≤ p)
    (hn : 0 < n) (hn' : n < 2^w) (h : p^a ≤ n ! + 1) : a ≤ 2^(2*w) := by
  have e : n ! < 2^(n*n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow n).trans_lt (Nat.pow_lt_pow_left Nat.lt_two_pow_self hn.ne')
  have low : 2^a ≤ 2^(n*n) := (Nat.pow_le_pow_left hp _).trans (h.trans e)
  have high : n*n ≤ 2^(2*w) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hn'.le hn'.le
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low).trans high

/-- No pair of primes in (n,4n] can support n ! + 1 once n is large enough. -/
theorem no_two_primes {n p q : ℕ} (hn : 2^100 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (hpn : n < p) (hqn : n < q) (hp4 : p ≤ 4*n) (hq4 : q ≤ 4*n)
    (hs : ∀ r : ℕ, r.Prime → r ∣ n ! + 1 → r = p ∨ r = q) : False := by
  let w := Nat.log 2 n + 1
  let D := 2*(1024*w)^4
  have hn0 : 0 < n := by omega
  have hw : 100 ≤ w := Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) hn)
  have nlow : 2^(w-1) ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have nhigh : n < 2^w := Nat.lt_pow_succ_log_self (by decide) n
  have bound : 4*n ≤ 2^(2*w) := by
    calc
      _ ≤ 2^2*2^w := Nat.mul_le_mul_left _ nhigh.le
      _ = 2^(2+w) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : 2*(D+2*w) ≤ n := by
    have e := (plenty hw).trans nlow
    unfold D
    omega
  have hdvd : 2^(D+2*w) ∣ n ! := (two_dvd_factorial _).trans (factorial_dvd_factorial bits)
  obtain ⟨a,b,eq⟩ := factor_pair (m := n ! + 1) (by positivity) hs
  have ha : a ≤ 2^(2*w) := exponent_bound hp.two_le hn0 nhigh
    (by rw [eq]; exact Nat.le_mul_of_pos_right _ (pow_pos hq.pos b))
  have hb : b ≤ 2^(2*w) := exponent_bound hq.two_le hn0 nhigh
    (by rw [eq]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos a))
  have hne : 0 < a+b := by
    by_contra! hz
    have := factorial_pos n
    rw [show a = 0 by omega, show b = 0 by omega, pow_zero, pow_zero, one_mul] at eq
    omega
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have h : (p^2)^a*(q^2)^b ≡ 1 [MOD 2^(D+2*w)] := by
    have e : n ! + 1 ≡ 1 [MOD 2^(D+2*w)] := by simpa using hdvd.modEq_zero_nat.add_right 1
    rw [eq] at e
    rw [← pow_mul, ← pow_mul, mul_comm 2 a, mul_comm 2 b, pow_mul, pow_mul q, ← mul_pow]
    simpa using e.pow 2
  obtain ⟨A,E,la,le,ho,rel⟩ := reduce_exponents (square_one hpo) (square_one hqo) ha hb hne h
  rcases ho with o|o
  · exact no_progression hp hq hd hpo hqo hw (hp4.trans bound) (hq4.trans bound)
      (la.trans ha) (le.trans hb) o rel
  · rw [mul_comm] at rel
    exact no_progression hq hp hd.symm hqo hpo hw (hq4.trans bound) (hp4.trans bound)
      (le.trans hb) (la.trans ha) o rel

end Factorials
end FactorialPrimes

namespace Erdos1058
open Nat

/-- Only the first two primes above n may divide n ! + 1. -/
def IsSolution (n : ℕ) : Prop :=
  0 < n ∧ ∃ k : ℕ, (if k = 0 then 1 else nth Nat.Prime (k - 1)) ≤ n ∧
    n < nth Nat.Prime k ∧
      ∀ r : ℕ, r.Prime → r ∣ n ! + 1 → r = nth Nat.Prime k ∨ r = nth Nat.Prime (k+1)

private lemma next_bound {n k : ℕ} (hn : 0 < n)
    (h : (if k = 0 then 1 else nth Nat.Prime (k-1)) ≤ n) : nth Nat.Prime k ≤ 2*n := by
  cases k with
  | zero => simp; omega
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    by_contra! bad
    have hp' : p ≤ nth Nat.Prime k := Nat.le_nth_of_lt_nth_succ (h₂.trans_lt bad) hp
    omega

/-- Erdős problem 1058, finiteness version. -/
theorem erdos_1058 : {n | IsSolution n}.Finite := by
  apply (Set.finite_Iio (2^100 : ℕ)).subset
  rintro n ⟨hn,k,low,high,hs⟩
  change n < 2^100
  by_contra! large
  have h₁ := next_bound hn low
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp := Nat.nth_mem_of_infinite inf k
  have hq := Nat.nth_mem_of_infinite inf (k+1)
  have lt := (Nat.nth_lt_nth inf).mpr (Nat.lt_succ_self k)
  have h₂ := next_bound (k := k+1) hp.pos (by simp)
  exact FactorialPrimes.no_two_primes large hp hq lt.ne high (high.trans lt)
    (by omega) (by omega) hs

end Erdos1058

#print axioms Erdos1058.erdos_1058
