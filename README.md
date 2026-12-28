# Two primes above a factorial

Only finitely many positive integers n have the following property. Every prime factor of n! + 1 is one of the first two primes greater than n.

[Factorial.lean](Factorial.lean) gives an elementary Lean proof of this statement, [Erdős problem 1058](https://www.erdosproblems.com/1058). Its main estimate is a little more general. For n at least 2¹⁰⁰, **no two distinct primes between n and 4n can account for every factor of n! + 1**. Either prime is allowed to occur with exponent zero.

Florian Luca proved the stronger result that the complete list is 1, 2, 3, 4 and 5 in [*On a conjecture of Erdős and Stewart*](https://doi.org/10.1090/S0025-5718-00-01178-9), Math. Comp. 70 (2001), 893–896. This file addresses finiteness. It does not check the integers below the cutoff.

## Verify

Install [Elan](https://github.com/leanprover/elan), then run these commands at the repository root.

```sh
lake exe cache get
lake build Factorial
lake env lean Factorial.lean
```

The last command reports the axioms used by `Erdos1058.erdos_1058`. The toolchain is Lean 4.36.0. The manifest pins Mathlib and its dependencies.

## Why a polynomial appears

Suppose n! + 1 = pᵃqᵇ and choose w so that 2ʷ⁻¹ ≤ n < 2ʷ. Bertrand's postulate bounds both primes by 4n. The exponents are at most 2²ʷ. Write P = p² and Q = q². The factorial has many factors of two, so PᵃQᵇ is congruent to 1 to high precision.

Divide both exponents by two while they are even. Each division costs only one factor of two in the modulus, because the square root is 1 modulo 4. Swap the primes if necessary to obtain PᴬQᴱ ≡ 1 with A odd. Inverting A modulo a power of two gives an odd integer T with PTᴱ ≡ 1 and Tᴬ ≡ Q.

The next step puts many points on the same progression. For indices i and j set

```text
x = P^(L−i) Q^j      y = Ei + Aj      C = P^L.
```

Then x ≡ CTʸ modulo 2ᴰ. Unique factorization distinguishes the x coordinates. They are all below 2ᴰ, so the y coordinates are distinct too.

## Fitting a relation

1. Consider polynomials F(X,Y) with nonnegative integer coefficients below 2ᴮ and degrees less than R and S respectively. The number of coefficient arrays exceeds the number of possible residue lists on the first D + S points (CTʸ,y) modulo 2ᴰ. Hence two different arrays F and G give the same list.
2. They agree modulo 2ᴰ at **every** point of the progression. Each monomial on it is a constant times vʸ yˢ, with v odd and s < S. A forward difference either introduces a factor v − 1 or lowers the power of y. After D + S differences each term is divisible by 2ᴰ. Vanishing on the initial segment now propagates by induction.
3. At the grid points both polynomial values are below 2ᴰ. They must therefore agree as integers. This includes the next R − 1 shifts in j needed in the determinant.

## Too many roots

Write F − G as a polynomial in X with coefficients fᵣ(Y). Replace each zero coefficient polynomial by 1 to get gᵣ. Form the R by R matrix with entries

```text
M[k,r](Y) = (Q^r)^k gᵣ(Y + Ak),        0 ≤ k,r < R.
```

The coefficient of degree Σ deg gᵣ in its determinant is the product of the leading coefficients times a Vandermonde determinant on the distinct numbers Qʳ. This makes the determinant a nonzero polynomial of degree at most RS.

At every grid point with i,j < L, evaluate the matrix at y. Its right kernel contains the vector with entries xʳ for fᵣ nonzero and 0 elsewhere. Row k of the matrix equation is precisely the equality F = G at indices i,j+k. The vector is nonzero, so the determinant vanishes at L² distinct values of y.

The choices below give L² > RS. They also leave enough bits for the pigeonhole argument and for the upper bounds on the values.

```text
u = 1024w      R = 8u       S = u³
L = 4u²        B = u⁴       D = 2u⁴
```

## Provenance

The definition `IsSolution` and the finiteness statement are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1058.lean) under the [Apache License 2.0](LICENSE). That collection links to [an earlier Lean treatment](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1058.lean#L47). The proof here was developed independently.
