import Canon.NumberTheory.DirichletCharacter.GaloisOrbit
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section

open Filter Topology Polynomial

namespace Complex

/-- The coefficient `λ₋₁` (the residue) of `f(z₀ + s) = λ₋₁/s + λ₀ + ⋯` at `s = 0`, as the limit of
`s f(z₀ + s)` along real `s → 0⁺`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def rightLaurentCoeffNegOne (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => (t : ℂ) * f (z₀ + t)

/-- The constant term `λ₀` of `f(z₀ + s) = λ₋₁/s + λ₀ + ⋯` at `s = 0`, as the limit of
`f(z₀ + s) - λ₋₁/s` along real `s → 0⁺`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def rightLaurentCoeffZero (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => f (z₀ + t) - rightLaurentCoeffNegOne f z₀ / t

end Complex

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The L-function `L(s, 1_K) = ∏_v L(s, 1_v) = Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` of the trivial
character of a number field `K`, over all places (for `Re s > 1`).
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLFunction (s : ℂ) : ℂ :=
  Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
    Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s

/-- The residue `λ₋₁` of `L(1+s, 1_K)` at `s = 0`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLaurentCoeffNegOne : ℂ :=
  Complex.rightLaurentCoeffNegOne (trivialCharLFunction K) 1

/-- The constant term `λ₀` of `L(1+s, 1_K)` at `s = 0`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLaurentCoeffZero : ℂ :=
  Complex.rightLaurentCoeffZero (trivialCharLFunction K) 1

end NumberField

namespace FunctionField

/-- The L-function `L(s, 1_F) = ∏_v (1 - q_v^{-s})⁻¹` of the trivial character of a global
function field `F/𝔽_q`, over its places `v` (valuation subrings `𝒪_v ≠ F`), `q_v = |𝒪_v/𝔪_v|`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLFunction (Fq F : Type*) [Field Fq] [Fintype Fq] [Field F]
    [Algebra (RatFunc Fq) F] [FunctionField Fq F] (s : ℂ) : ℂ :=
  ∏' v : {A : ValuationSubring F // A ≠ ⊤},
    (1 - (Nat.card (IsLocalRing.ResidueField v.1) : ℂ) ^ (-s))⁻¹

/-- The residue `λ₋₁` of `L(1+s, 1_F)` at `s = 0`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLaurentCoeffNegOne (Fq F : Type*) [Field Fq] [Fintype Fq] [Field F]
    [Algebra (RatFunc Fq) F] [FunctionField Fq F] : ℂ :=
  Complex.rightLaurentCoeffNegOne (trivialCharLFunction Fq F) 1

/-- The constant term `λ₀` of `L(1+s, 1_F)` at `s = 0`.
See more: jacquet-langlands-gl2, p. 275, prose.
Catalogue: nt-def-laurent-coefficients-of-l-1-s-1-f-at-s-0. -/
def trivialCharLaurentCoeffZero (Fq F : Type*) [Field Fq] [Fintype Fq] [Field F]
    [Algebra (RatFunc Fq) F] [FunctionField Fq F] : ℂ :=
  Complex.rightLaurentCoeffZero (trivialCharLFunction Fq F) 1

end FunctionField

namespace Polynomial

/-- Recognise the coefficients of a numerically computed `P ∈ ℂ[X]` as rational integers: round
the real part of each coefficient to the nearest integer.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def roundCoeffs (P : ℂ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (round (P.coeff i).re)

/-- A complex root of `Q ∈ ℤ[X]` nearest to `a` (`a` itself if `Q` has no complex root).
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def nearestComplexRoot (Q : ℤ[X]) (a : ℂ) : ℂ :=
  if h : (Q.map (Int.castRingHom ℂ)).roots.toFinset.Nonempty then
    (Finset.exists_min_image _ (fun r => ‖r - a‖) h).choose
  else a

end Polynomial

namespace DirichletCharacter

variable {N : ℕ}

/-- `K_{n,χ} = (-1)^{n-1} · 2 · n! · (f/(2i))^n`, `f` the conductor of `χ`; (5.2.3) reads
`B_{n,χ̄} = K_{n,χ} L(n,χ)/(π^n τ(χ))` for `χ` primitive with `χ(-1) = (-1)^n`.
See more: stein-modular-forms-computational, equation (5.2.3), p. 87.
Catalogue: nt-def-the-algebraic-quantity-k-n-used-to-compute-b-n-exactly. -/
def bernoulliLValueFactor (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  (-1) ^ ((n : ℤ) - 1) * (2 * n.factorial) * (χ.conductor / (2 * Complex.I)) ^ n

/-- The truncated Euler product `∏_{p ≤ P} (1 - χ(p) p^{-s})⁻¹` approximating `L(s, χ)`.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def eulerProductUpTo (χ : DirichletCharacter ℂ N) (s : ℂ) (P : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹

/-- Carlitz's `d`, for which `d n⁻¹ B_{n,χ}` is an algebraic integer. For `χ` of conductor `f` it
is `1` if two primes divide `f`, `2` if `f = 4`, `1` if `f = 2^µ`, `µ > 2`, `n p` if `f = p` is an
odd prime, `1 - χ(1+p)` if `f = p^µ`, `p` odd, `µ > 1` (`χ(1+p)` of the primitive character); and
`1` for `f ∈ {1, 2}`, where the source leaves it undefined.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def carlitzDenominator (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  if 2 ≤ χ.conductor.primeFactors.card then 1
  else if χ.conductor = 4 then 2
  else if χ.conductor.minFac = 2 ∨ χ.conductor = 1 then 1
  else if χ.conductor.Prime then n * χ.conductor
  else 1 - χ.primitiveCharacter (1 + χ.conductor.minFac)

open Classical in
/-- The Galois conjugates `χ^a`, `a ∈ (ℤ/ord(χ))^×`, of `χ`.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def galoisConjugates (χ : DirichletCharacter ℂ N) : Finset (DirichletCharacter ℂ N) :=
  ((Finset.range (orderOf χ)).filter (·.Coprime (orderOf χ))).image (χ ^ ·)

end DirichletCharacter

namespace ComplementaryLemmas

/-- `χ^a` has the conductor of `χ` for every `a` prime to the order of `χ`. -/
lemma conductor_pow_of_coprime {N a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (ha : a.Coprime (orderOf χ)) : (χ ^ a).conductor = χ.conductor := by
  have hle (ψ : DirichletCharacter ℂ N) (k : ℕ) : (ψ ^ k).conductor ≤ ψ.conductor := by
    obtain ⟨hd, ψ₀, hψ⟩ := ψ.factorsThrough_conductor
    exact Nat.sInf_le ⟨hd, ψ₀ ^ k, by rw [map_pow, ← hψ]⟩
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime ha
  exact (hle χ a).antisymm (by simpa only [hb] using hle (χ ^ a) b)

/-- The setting of (5.2.3) and of Theorem 5.7: `χ` is a primitive non-principal character, `n ≥ 1`
and `χ(-1) = (-1)^n`.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
structure IsPrimitiveOfParity {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : Prop where
  isPrimitive : χ.IsPrimitive
  ne_one : χ ≠ 1
  pos : 0 < n
  map_neg_one : χ (-1) = (-1) ^ n

namespace IsPrimitiveOfParity

variable {N n : ℕ} [NeZero N] {χ ψ : DirichletCharacter ℂ N}

/-- The setting passes from `χ` to `χ^a` for every `a` prime to the order of `χ`. -/
lemma pow (h : IsPrimitiveOfParity χ n) {a : ℕ} (ha : a.Coprime (orderOf χ)) :
    IsPrimitiveOfParity (χ ^ a) n := by
  have hpow (k : ℕ) : (χ ^ k) (-1) = χ (-1) ^ k := by
    simpa using MulChar.pow_apply_coe χ k (-1)
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime ha
  refine ⟨?_, fun h1 ↦ h.ne_one (by rw [← hb, h1, one_pow]), h.pos, ?_⟩
  · simpa only [DirichletCharacter.IsPrimitive, conductor_pow_of_coprime ha] using h.isPrimitive
  · rw [hpow, h.map_neg_one]
    rcases n.even_or_odd with hn | hn
    · rw [hn.neg_one_pow, one_pow]
    · have h2 : Even (orderOf χ) := by
        have h1 := hpow (orderOf χ)
        rw [pow_orderOf_eq_one, MulChar.one_apply isUnit_one.neg, h.map_neg_one, hn.neg_one_pow]
          at h1
        exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1.symm
      have ha' : Odd a := by
        rw [← Nat.not_even_iff_odd]
        exact fun h' ↦ Nat.not_coprime_of_dvd_of_dvd one_lt_two h'.two_dvd h2.two_dvd ha
      rw [hn.neg_one_pow, ha'.neg_one_pow]

lemma of_mem_galoisConjugates (h : IsPrimitiveOfParity χ n) (hψ : ψ ∈ χ.galoisConjugates) :
    IsPrimitiveOfParity ψ n := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hψ
  exact h.pow (Finset.mem_filter.mp ha).2

end IsPrimitiveOfParity

end ComplementaryLemmas

namespace DirichletCharacter

open ComplementaryLemmas

variable {N : ℕ} [NeZero N]

/-- The approximation `d n⁻¹ K_{n,χ̄} L/(π^n τ(χ̄))` to the algebraic integer `d n⁻¹ B_{n,χ}`
obtained by (5.2.3) from an approximation `L` to `L(n, χ̄)`. Stein p. 87 prints (5.2.3) with
`B_{n,χ}` on the left; we read that as a likely misprint, and the Lean reads it as
`B_{n,χ̄} = K_{n,χ} L(n,χ)/(π^n τ(χ))`, used here at `χ̄`.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
@[nolint unusedArguments]
def approxBernoulli (χ : DirichletCharacter ℂ N) (n : ℕ) (_h : IsPrimitiveOfParity χ n) (L : ℂ) :
    ℂ :=
  χ.carlitzDenominator n / n *
    (χ⁻¹.bernoulliLValueFactor n * L / ((Real.pi : ℂ) ^ n * χ⁻¹.stdGaussSum))

/-- Stein's procedure for the algebraic integer `d n⁻¹ B_{n,χ}`: approximate `L(n, ψ̄)` by the Euler
product over `p ≤ P` for every conjugate `ψ` of `χ`, hence `d n⁻¹ B_{n,ψ}` by (5.2.3); round the
coefficients of `∏_ψ (X - d n⁻¹ B_{n,ψ})` to integers; return its root nearest to the approximation
of `d n⁻¹ B_{n,χ}`.
See more: stein-modular-forms-computational, p. 87, unnumbered, paragraph following the proof of
Theorem 5.7.
Catalogue: nt-con-procedure-to-compute-the-algebraic-integer-d-n-1-b-n-exactly. -/
def scaledBernoulliViaEulerProduct (χ : DirichletCharacter ℂ N) (n : ℕ)
    (h : IsPrimitiveOfParity χ n) (P : ℕ) : ℂ :=
  let v (ψ : DirichletCharacter ℂ N) (hψ : IsPrimitiveOfParity ψ n) : ℂ :=
    ψ.approxBernoulli n hψ (ψ⁻¹.eulerProductUpTo n P)
  (∏ ψ ∈ χ.galoisConjugates.attach,
    (X - C (v ψ (h.of_mem_galoisConjugates ψ.2)))).roundCoeffs.nearestComplexRoot (v χ h)

end DirichletCharacter

end
