import Canon.NumberTheory.ModularForms.ThetaSeries.Representation
import Mathlib.NumberTheory.ModularForms.QExpansion

open Complex Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

open Classical in
/-- A CM modular form (modular form of CM type): a modular form `f` of weight `k = d + 1`,
`d ≥ 0`, which is a binary theta series `Σ P(a, b) q^{Q(a, b)}` for positive definite binary
quadratic forms `Q` and polynomials `P` spherical of degree `d` with respect to `Q`, with
congruence conditions on `(a, b)`:
`f(z) = Σ_j Σ_{x ∈ ℤ², x mod N ∈ C_j} P_j(x) e^{2πi Q_j(x) z / t}`
for finitely many `(Q_j, P_j, C_j)`, a modulus `N ≥ 1`, residue sets `C_j ⊆ (ℤ/N)²` and a
scaling `t ≥ 1` (so that, e.g., `η⁶ = θ_{ψ₂}(z/4)` is included). The source's family
`θ_{ψ_d} = Σ_{a ≡ 1 (4), b ≡ 0 (2)} (a + ib)^d q^{a² + b²}` of (107) is the case `Q = a² + b²`,
`P = (a + ib)^d`, `N = 4`. Finite sums are allowed (the class is the `ℂ`-span of these theta
series), as needed to accommodate the congruence conditions and the source's examples.
A form of weight `k ≤ 0` is never CM (there is no spherical polynomial of degree `k − 1 < 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 93, prose.
Catalogue: nt-def-cm-modular-form. -/
def IsCM (f : ModularForm Γ k) : Prop :=
  ∃ (d m N t : ℕ) (Q : Fin m → BinaryQuadraticForm ℤ) (P : Fin m → MvPolynomial (Fin 2) ℂ)
    (C : Fin m → Set (Fin 2 → ZMod N)),
    k = d + 1 ∧ 0 < N ∧ 0 < t ∧ (∀ j, QuadraticMap.PosDef (Q j)) ∧
    (∀ j, Matrix.IsSpherical
      !![2 * (Q j).coeffA, (Q j).coeffB; (Q j).coeffB, 2 * (Q j).coeffC] d (P j)) ∧
    ∀ z : ℍ, f z = ∑ j, ∑' x : Fin 2 → ℤ,
      (if (fun i => (x i : ZMod N)) ∈ C j then MvPolynomial.eval (fun i => (x i : ℂ)) (P j)
        else 0) * cexp (2 * π * I * (Q j x : ℂ) * z / t)

open Classical in
/-- A lacunary modular form: almost all Fourier coefficients of `f = Σ aₙ qⁿ` vanish, i.e. the
set `{n ∈ ℕ | aₙ ≠ 0}` has natural density zero,
`#{n < x | aₙ ≠ 0} / x → 0` as `x → ∞`.
The coefficients are those of the `q`-expansion at `∞` in the parameter `q_h = e^{2πiz/h}`,
`h = Γ.strictWidthInfty`; density zero does not depend on the choice of period `h`.
Junk case: if `Γ.strictWidthInfty = 0` (e.g. `Γ = ⊥`, or any `Γ` whose strict periods at `∞`
are trivial), Mathlib's `qExpansion 0 f` has `aₘ = 0` for every `m ≥ 1`, so every form is
lacunary; statements about lacunarity must assume `0 < Γ.strictWidthInfty`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 94, prose (⸢Finally, … 'lacunarity'⸣).
Catalogue: nt-def-lacunary-modular-form. -/
def IsLacunary (f : ModularForm Γ k) : Prop :=
  Tendsto (fun n : ℕ => ((((Finset.range n).filter fun m =>
      (UpperHalfPlane.qExpansion Γ.strictWidthInfty f).coeff m ≠ 0).card : ℕ) : ℝ) / n)
    atTop (𝓝 0)

end ModularForm

namespace Nat

/-- The signed prime `p* = (−1)^{(p−1)/2} p` of an odd prime `p`; `p* ≡ 1 (mod 4)`, and `p*` is
the discriminant of the quadratic subfield of `ℚ(ζ_p)`. The formula is applied to every natural
number (`(p − 1)/2` is natural division); outside odd primes the value is not the standard one
(`2* = 2`).
Original citation: Milne, Class Field Theory, p. 3.
See more: Sharifi, Algebraic Number Theory, Definition 3.2.1, Lemma 3.2.2.
See more: Stein, *Elementary Number Theory*, p. 85, unnumbered, prose.
Catalogue: nt-not-p-1-p-1-2-p. -/
def signedPrime (p : ℕ) : ℤ :=
  (-1) ^ ((p - 1) / 2) * p

end Nat

namespace ZMod

/-- The set of primes `p(H) = {p prime | p ∉ S, p mod m ∈ H}` cut out by a subgroup `H` of
`(ℤ/mℤ)ˣ` outside a finite set `S` of primes. A standard treatment takes `m` divisible only by primes in
`S`, `m` odd or `4 ∣ m`, and `H` of index `2`; those hypotheses are not needed to form the set
and belong to the statements about it. Here `p mod m ∈ H` means that the residue of `p` is the
image of a unit in `H` (so a prime dividing `m` is never in `p(H)`).
Original citation: Milne, Class Field Theory, p. 3.
See more: Sharifi, Algebraic Number Theory, Definition 3.2.1, Lemma 3.2.2.
Catalogue: nt-con-the-set-of-primes-p-h-determined-by-a-congruence-subgroup. -/
def primesIn {m : ℕ} (S : Finset ℕ) (H : Subgroup (ZMod m)ˣ) : Set ℕ :=
  {p | p.Prime ∧ p ∉ S ∧ ∃ u ∈ H, (u : ZMod m) = p}

end ZMod

namespace BinaryQuadraticForm

open Classical in
/-- The invariant `aₚ` of a prime `p` for the discriminant `−23` (Zagier's (47)):
`aₚ = 1` if `p = 23`; `0` if `(p/23) = −1`; `2` if `(p/23) = 1` and `p` is represented by
`x² + xy + 6y²`; `−1` if `(p/23) = 1` and `p` is represented by `2x² + xy + 3y²`. For a prime
`p ≠ 23` with `(p/23) = 1` exactly one of the two forms represents `p`, so the cases exhaust the
primes; the final `0` is never reached at a prime. The source defines `aₚ` only at primes;
here `aₙ = 0` for every `n` that is not prime (the multiplicative extension, the `qⁿ`-coefficient
of `η(z)η(23z)`, is Proposition 14, not this definition).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
§4.3, equation (47), p. 43.
Catalogue: nt-def-the-splitting-invariant-a-p-for-discriminant-23. -/
def splittingInvariantNeg23 (p : ℕ) : ℤ :=
  if ¬ p.Prime then 0
  else if p = 23 then 1
  else if jacobiSym p 23 = -1 then 0
  else if ∃ v, mk (1 : ℤ) 1 6 v = p then 2
  else if ∃ v, mk (2 : ℤ) 1 3 v = p then -1
  else 0

end BinaryQuadraticForm
