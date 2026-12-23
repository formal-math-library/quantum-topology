import Canon.QHolonomic.TorusAction
import Canon.QHolonomic.LocalizedTorus
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Localization.Integer
import Canon.Lemmas.QHolonomic.SkewLaurent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Polynomial.GaussLemma
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Rat

/-!
# Generators of extended recurrence ideals

Support for the recurrence notions of `Canon/QHolonomic`.

* The quantum torus inside its localisation: the rank two quantum torus embeds in the localised
  torus `R(M)[L^±1]`, polynomial operators `∑ α_j(M) L^j` and their action on discrete functions,
  and clearing of denominators: the left ideal generated in the localised torus by a left ideal
  `I` consists of the elements that a nonzero polynomial in `M` carries into the image of `I`.
* Generators: coefficients and degrees of a polynomial `α = ∑ α_j(M) L^j` in `L` over `R[M]` read
  in the localised torus (`LocalizedTorus.ofPolynomial t α`), a criterion for `α` to generate the
  extension of a left ideal of the quantum torus, and the comparison of two generators.
* The unknot: the quantum integers `[n] = (t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)`, the
  coloured Jones function of the unknot in Le's normalisation, satisfy the first-order recurrence
  `t² (t ^ (4 * n) - 1) [n + 1] = (t ^ (4 * n + 4) - 1) [n]`. When `t` has infinite order, the
  operator `t² (M² - 1) L - (t⁴ M² - 1)` generates the extension of the recurrence ideal of this
  sequence to the localised quantum torus, is primitive, and no operator of order `0` annihilates
  the sequence.
* The trefoil: the sequence `trefoilSeq t`, the coloured Jones function of the right-handed
  trefoil in Le's normalisation up to the sign `(-1) ^ (n - 1)`, satisfies the second-order
  recurrence given by the operator
  `(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)`. Over the Laurent
  polynomials `K[t, t⁻¹]` no operator of order at most one annihilates it, since its degree in
  `t⁻¹` grows quadratically, so this operator generates the extended recurrence ideal; its
  coefficients have no common divisor when `t⁸ ≠ 1`.
* Change of the ground ring: polynomials over `ℤ[t, t⁻¹][M]` without a common divisor have no
  common divisor over `K[t, t⁻¹][M]` for a field `K` of characteristic zero, and polynomials
  without a common divisor are Laurent polynomials without a common divisor, not all divisible
  by the variable. The units of the Laurent polynomials over a domain are the monomials with a
  unit coefficient, so those of `ℤ[t, t⁻¹]` are the `±t^a`.
* Integer coefficients: a nonzero operator over `K[t, t⁻¹][M]`, for a field `K` of characteristic
  zero, that annihilates a function with values in `ℤ[t, t⁻¹]` gives one over `ℤ[t, t⁻¹][M]` of at
  most the same degree in `L`, by a `ℚ`-linear form on `K` applied to the coefficients.
-/

namespace QHolonomic

/-! ### The quantum torus inside its localisation -/

section Embedding

open Polynomial Multiplicative SkewMonoidAlgebra

section Action

variable {R : Type*} [CommRing R]

/-- The generator `e (a, b)` acts on `f` by `n ↦ t ^ (2 * b * n + a * b) * f (n + a)`. -/
theorem torusAction_e (t : Rˣ) (p : ℤ × ℤ) (f : ℤ → R) (n : ℤ) :
    torusAction t (Skein.QuantumTorus.e t Skein.detForm p) f n =
      ((t ^ (2 * p.2 * n + p.1 * p.2) : Rˣ) : R) * f (n + p.1) := by
  rw [torusAction, Skein.QuantumTorus.lift_e]
  rfl

/-- The shift `L = e (1, 0)` acts by `(L f)(n) = f (n + 1)`. -/
theorem torusAction_L (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (Skein.QuantumTorus.e t Skein.detForm (1, 0)) f n = f (n + 1) := by
  rw [torusAction_e]
  simp

/-- The generator `M = e (0, 1)` acts by `(M f)(n) = t ^ (2 * n) * f n`. -/
theorem torusAction_M (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (Skein.QuantumTorus.e t Skein.detForm (0, 1)) f n =
      ((t ^ (2 * n) : Rˣ) : R) * f n := by
  rw [torusAction_e]
  simp

end Action

section Localized

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The image of the generator `e (a, b)` in the localised torus is `t ^ (a * b) M ^ b L ^ a`. -/
theorem ofTorus_e (t : Rˣ) (p : ℤ × ℤ) :
    LocalizedTorus.ofTorus t (Skein.QuantumTorus.e t Skein.detForm p) =
      single (ofAdd p.1) (((t ^ (p.1 * p.2) : Rˣ) : R) • varM t ^ p.2) := by
  rw [LocalizedTorus.ofTorus, Skein.QuantumTorus.lift_e]

/-- The integer powers of the variable `M` are linearly independent over `R` in `R(M)`. -/
theorem linearIndependent_varM_zpow (t : Rˣ) :
    LinearIndependent R (fun b : ℤ => varM t ^ b) := by
  rw [linearIndependent_iff']
  intro s c hc b hb
  classical
  -- a lower bound for the exponents
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i ∈ s, 0 ≤ i + N := by
    by_cases hs : s.Nonempty
    · exact ⟨-s.min' hs, fun i hi => by linarith [s.min'_le i hi]⟩
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hs⟩
  have h1 : algebraMap R[X] (ScaledField R t) (∑ i ∈ s, C (c i) * X ^ (i + N).toNat) = 0 := by
    rw [_root_.map_sum]
    have h2 : ∑ i ∈ s, c i • varM t ^ i * varM t ^ N = 0 := by
      rw [← Finset.sum_mul, hc, zero_mul]
    rw [← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, smul_mul_assoc, ← zpow_add₀ (varM_ne_zero t), Algebra.smul_def,
      ← zpow_natCast, Int.toNat_of_nonneg (hN i hi), IsScalarTower.algebraMap_apply R R[X],
      Polynomial.algebraMap_eq]
    rfl
  have h3 := (IsFractionRing.injective R[X] (ScaledField R t)) (h1.trans (map_zero _).symm)
  have h4 := congrArg (fun p => p.coeff (b + N).toNat) h3
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at h4
  rw [Finset.sum_eq_single b] at h4
  · simpa using h4
  · intro i hi hne
    rw [if_neg, mul_zero]
    intro h
    apply hne
    have := hN i hi
    have := hN b hb
    omega
  · intro h
    exact absurd hb h

/-- The images `t ^ (a * b) M ^ b L ^ a` of the generators of the quantum torus are linearly
independent over `R` in the localised torus. -/
theorem linearIndependent_ofTorus_e (t : Rˣ) :
    LinearIndependent R (fun p : ℤ × ℤ =>
      LocalizedTorus.ofTorus t (Skein.QuantumTorus.e t Skein.detForm p)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p₀ hp₀
  have h1 := congrArg (fun Y : LocalizedTorus R t => Y.coeff (ofAdd p₀.1)) hc
  simp only [ofTorus_e, SkewMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [← SkewMonoidAlgebra.coeffAddEquiv_apply, _root_.map_sum, Finset.sum_apply'] at h1
  have h2 : ∑ b ∈ (s.filter (fun k => k.1 = p₀.1)).image Prod.snd,
      (c (p₀.1, b) * ((t ^ (p₀.1 * b) : Rˣ) : R)) • varM t ^ b = 0 := by
    rw [Finset.sum_image]
    · rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
      rw [SkewMonoidAlgebra.coeffAddEquiv_apply, SkewMonoidAlgebra.smul_single,
        SkewMonoidAlgebra.coeff_single_apply]
      by_cases hk : k.1 = p₀.1
      · rw [if_pos hk, if_pos (congrArg ofAdd hk), smul_smul, ← hk]
      · rw [if_neg hk, if_neg (fun h => hk (ofAdd.injective h))]
    · intro x hx y hy hxy
      rw [Finset.coe_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have h3 := linearIndependent_iff'.mp (linearIndependent_varM_zpow t) _ _ h2 p₀.2
    (Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩, rfl⟩)
  exact (Units.mul_left_eq_zero _).mp h3

/-- The quantum torus embeds in its localisation. -/
theorem ofTorus_injective (t : Rˣ) : Function.Injective (LocalizedTorus.ofTorus t) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hmem : P ∈ Submodule.span R (Set.range (Skein.QuantumTorus.e (R := R) t Skein.detForm)) := by
    rw [Skein.QuantumTorus.span_e]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  rw [Finsupp.sum, _root_.map_sum] at hP
  simp only [map_smul] at hP
  have h := linearIndependent_iff'.mp (linearIndependent_ofTorus_e t) c.support c hP
  have hc : c = 0 := by
    ext p
    by_cases hp : p ∈ c.support
    · exact h p hp
    · simpa using hp
  rw [hc]
  simp

end Localized

section Operators

variable {R : Type*} [CommRing R]

/-- A polynomial in `M` as an element of the quantum torus. -/
noncomputable def opM (t : Rˣ) : R[X] →ₐ[R] Skein.QuantumTorus R t Skein.detForm :=
  Polynomial.aeval (Skein.QuantumTorus.e t Skein.detForm (0, 1))

/-- A polynomial `∑ α_j(M) L^j` in `L` with coefficients polynomial in `M` as an element of the
quantum torus, the coefficients standing on the left. -/
noncomputable def polyOp (t : Rˣ) (α : R[X][X]) : Skein.QuantumTorus R t Skein.detForm :=
  α.sum fun j a => opM t a * Skein.QuantumTorus.e t Skein.detForm ((j : ℤ), 0)

/-- A polynomial `s` in `M` acts on `f` by `n ↦ s(t ^ (2 * n)) * f n`. -/
theorem torusAction_opM (t : Rˣ) (s : R[X]) (f : ℤ → R) (n : ℤ) :
    torusAction t (opM t s) f n = s.eval ((t ^ (2 * n) : Rˣ) : R) * f n := by
  have h : (torusAction t).comp (opM t) =
      (Algebra.lmul R (ℤ → R)).comp (Polynomial.aeval (fun n : ℤ => ((t ^ (2 * n) : Rˣ) : R))) := by
    apply Polynomial.algHom_ext
    apply LinearMap.ext
    intro g
    funext m
    rw [AlgHom.comp_apply, AlgHom.comp_apply, opM, aeval_X, aeval_X, torusAction_M,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
    rfl
  have h2 := congrArg (fun φ => (φ s) f n) h
  simp only [AlgHom.comp_apply] at h2
  rw [h2, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Pi.mul_apply,
    Polynomial.aeval_fn_apply]
  rfl

/-- Left multiples of a power of the shift: `(Q L^j) f = Q (f (· + j))`. -/
theorem torusAction_mul_shift (t : Rˣ) (Q : Skein.QuantumTorus R t Skein.detForm) (j : ℤ)
    (f : ℤ → R) :
    torusAction t (Q * Skein.QuantumTorus.e t Skein.detForm (j, 0)) f =
      torusAction t Q (fun n => f (n + j)) := by
  rw [map_mul, Module.End.mul_apply]
  congr 1
  funext n
  rw [torusAction_e]
  simp

/-- The operator `∑ α_j(M) L^j` sends `f` to `n ↦ ∑ α_j(t ^ (2 * n)) * f (n + j)`. -/
theorem torusAction_polyOp (t : Rˣ) (α : R[X][X]) (f : ℤ → R) (n : ℤ) :
    torusAction t (polyOp t α) f n =
      α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j) := by
  rw [polyOp, Polynomial.sum, Polynomial.sum, _root_.map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [torusAction_mul_shift, torusAction_opM]

end Operators

section OperatorsLocalized

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A polynomial `α = ∑ α_j(M) L^j` in `L` whose coefficients are polynomials in `M` (the inner
variable is `M`, the outer one `L`), read as the element `∑ α_j(M) L^j` of the localised quantum
torus `R(M)[L^±1]`. -/
noncomputable def LocalizedTorus.ofPolynomial (t : Rˣ) (α : R[X][X]) : LocalizedTorus R t :=
  α.sum fun j a =>
    SkewMonoidAlgebra.single (Multiplicative.ofAdd (j : ℤ)) (algebraMap R[X] (ScaledField R t) a)

/-- The image of a polynomial in `M` in the localised torus is that polynomial, in degree `0`. -/
theorem ofTorus_opM (t : Rˣ) (s : R[X]) :
    LocalizedTorus.ofTorus t (opM t s) = single 1 (algebraMap R[X] (ScaledField R t) s) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, SkewMonoidAlgebra.single_add]
  | monomial k r =>
    have h1 : LocalizedTorus.ofTorus t (Skein.QuantumTorus.e t Skein.detForm (0, 1)) =
        single 1 (varM t) := by
      rw [ofTorus_e]
      simp
    have h2 : ∀ k : ℕ, (single 1 (varM t) : LocalizedTorus R t) ^ k = single 1 (varM t ^ k) := by
      intro k
      exact (map_pow (SkewMonoidAlgebra.singleOneRingHom (k := ScaledField R t)
        (G := Multiplicative ℤ)) (varM t) k).symm
    rw [← Polynomial.C_mul_X_pow_eq_monomial, opM, map_mul, map_pow, aeval_X, aeval_C, map_mul,
      map_pow, h1, h2, AlgHom.commutes, SkewMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, map_mul, map_pow,
      IsScalarTower.algebraMap_apply R R[X] (ScaledField R t), Polynomial.algebraMap_eq]
    rfl

/-- The image in the localised torus of `∑ α_j(M) L^j`, read in the quantum torus, is the same
expression read in the localised torus. -/
theorem ofTorus_polyOp (t : Rˣ) (α : R[X][X]) :
    LocalizedTorus.ofTorus t (polyOp t α) = LocalizedTorus.ofPolynomial t α := by
  rw [polyOp, LocalizedTorus.ofPolynomial, Polynomial.sum, Polynomial.sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ofTorus_opM, ofTorus_e, SkewMonoidAlgebra.single_mul_single]
  simp

/-- Products of polynomials in `M`, in degree `0` of the localised torus. -/
theorem single_one_algebraMap_mul (t : Rˣ) (a b : R[X]) :
    (single 1 (algebraMap R[X] (ScaledField R t) (a * b)) : LocalizedTorus R t) =
      single 1 (algebraMap R[X] (ScaledField R t) a) *
        single 1 (algebraMap R[X] (ScaledField R t) b) := by
  rw [SkewMonoidAlgebra.single_mul_single, one_smul, map_mul, one_mul]

/-- Two cleared denominators combine under addition. -/
theorem clear_denominators_add (t : Rˣ) {Y₁ Y₂ : LocalizedTorus R t} {s₁ s₂ : R[X]}
    {P₁ P₂ : Skein.QuantumTorus R t Skein.detForm}
    (h₁ : single 1 (algebraMap R[X] (ScaledField R t) s₁) * Y₁ = LocalizedTorus.ofTorus t P₁)
    (h₂ : single 1 (algebraMap R[X] (ScaledField R t) s₂) * Y₂ = LocalizedTorus.ofTorus t P₂) :
    single 1 (algebraMap R[X] (ScaledField R t) (s₁ * s₂)) * (Y₁ + Y₂) =
      LocalizedTorus.ofTorus t (opM t s₂ * P₁ + opM t s₁ * P₂) := by
  calc single 1 (algebraMap R[X] (ScaledField R t) (s₁ * s₂)) * (Y₁ + Y₂)
      = single 1 (algebraMap R[X] (ScaledField R t) s₂) *
          (single 1 (algebraMap R[X] (ScaledField R t) s₁) * Y₁) +
        single 1 (algebraMap R[X] (ScaledField R t) s₁) *
          (single 1 (algebraMap R[X] (ScaledField R t) s₂) * Y₂) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← single_one_algebraMap_mul,
          ← single_one_algebraMap_mul, mul_comm s₂ s₁]
    _ = LocalizedTorus.ofTorus t (opM t s₂ * P₁ + opM t s₁ * P₂) := by
        rw [h₁, h₂, map_add, map_mul, map_mul, ofTorus_opM, ofTorus_opM]

/-- Denominators can be cleared: every element of the localised torus becomes, after left
multiplication by a nonzero polynomial in `M`, the image of an element of the quantum torus. -/
theorem exists_clear_denominators (t : Rˣ) (Y : LocalizedTorus R t) :
    ∃ s : R[X], s ≠ 0 ∧ ∃ P : Skein.QuantumTorus R t Skein.detForm,
      single 1 (algebraMap R[X] (ScaledField R t) s) * Y = LocalizedTorus.ofTorus t P := by
  induction Y using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [mul_zero, map_zero]⟩
  | single g a =>
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R[X]) a
    have hy0 : algebraMap R[X] (ScaledField R t) y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    refine ⟨y, nonZeroDivisors.ne_zero hy,
      opM t x * Skein.QuantumTorus.e t Skein.detForm (toAdd g, 0), ?_⟩
    rw [map_mul, ofTorus_opM, ofTorus_e, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, one_smul, one_smul, mul_div_cancel₀ _ hy0]
    simp
  | add f g hf hg =>
    obtain ⟨s₁, hs₁, P₁, h₁⟩ := hf
    obtain ⟨s₂, hs₂, P₂, h₂⟩ := hg
    exact ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, opM t s₂ * P₁ + opM t s₁ * P₂,
      clear_denominators_add t h₁ h₂⟩

/-- The elements of the left ideal generated by the image of a left ideal `I` of the quantum
torus are, up to a nonzero polynomial factor in `M` on the left, images of elements of `I`. -/
theorem exists_mem_of_mem_map (t : Rˣ) (I : Ideal (Skein.QuantumTorus R t Skein.detForm))
    {Y : LocalizedTorus R t} (hY : Y ∈ Ideal.map (LocalizedTorus.ofTorus t) I) :
    ∃ s : R[X], s ≠ 0 ∧ ∃ P ∈ I,
      single 1 (algebraMap R[X] (ScaledField R t) s) * Y = LocalizedTorus.ofTorus t P := by
  refine Submodule.span_induction (p := fun Y _ => ∃ s : R[X], s ≠ 0 ∧ ∃ P ∈ I,
      single 1 (algebraMap R[X] (ScaledField R t) s) * Y = LocalizedTorus.ofTorus t P)
    ?_ ?_ ?_ ?_ hY
  · rintro _ ⟨P, hP, rfl⟩
    exact ⟨1, one_ne_zero, P, hP, by rw [map_one]; exact one_mul _⟩
  · exact ⟨1, one_ne_zero, 0, I.zero_mem, by rw [mul_zero, map_zero]⟩
  · rintro Y₁ Y₂ - - ⟨s₁, hs₁, P₁, hP₁, h₁⟩ ⟨s₂, hs₂, P₂, hP₂, h₂⟩
    exact ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, opM t s₂ * P₁ + opM t s₁ * P₂,
      I.add_mem (I.mul_mem_left _ hP₁) (I.mul_mem_left _ hP₂), clear_denominators_add t h₁ h₂⟩
  · rintro X Y - ⟨s, hs, P, hP, h⟩
    have hs0 : algebraMap R[X] (ScaledField R t) s ≠ 0 := by
      intro h0
      exact hs ((IsFractionRing.injective R[X] (ScaledField R t)) (h0.trans (map_zero _).symm))
    obtain ⟨s', hs', Q, hQ⟩ := exists_clear_denominators t
      (X * single 1 (algebraMap R[X] (ScaledField R t) s)⁻¹)
    refine ⟨s', hs', Q * P, I.mul_mem_left _ hP, ?_⟩
    have h1 : (single 1 (algebraMap R[X] (ScaledField R t) s)⁻¹ : LocalizedTorus R t) *
        single 1 (algebraMap R[X] (ScaledField R t) s) = 1 := by
      rw [SkewMonoidAlgebra.single_mul_single, one_smul, inv_mul_cancel₀ hs0, one_mul]
      rfl
    calc single 1 (algebraMap R[X] (ScaledField R t) s') * X • Y
        = single 1 (algebraMap R[X] (ScaledField R t) s') *
            (X * ((single 1 (algebraMap R[X] (ScaledField R t) s)⁻¹ *
              single 1 (algebraMap R[X] (ScaledField R t) s)) * Y)) := by
          rw [h1, one_mul, smul_eq_mul]
      _ = (single 1 (algebraMap R[X] (ScaledField R t) s') *
            (X * single 1 (algebraMap R[X] (ScaledField R t) s)⁻¹)) *
              (single 1 (algebraMap R[X] (ScaledField R t) s) * Y) := by
          simp only [mul_assoc]
      _ = LocalizedTorus.ofTorus t Q * LocalizedTorus.ofTorus t P := by rw [hQ, h]
      _ = LocalizedTorus.ofTorus t (Q * P) := (map_mul _ _ _).symm

end OperatorsLocalized

end Embedding

/-! ### Generators of the extension of a left ideal -/

section Generators

open Polynomial Multiplicative SkewMonoidAlgebra SkewLaurent

section Ring

variable {R : Type*} [CommRing R]

/-- Membership in the recurrence ideal. -/
theorem mem_recurrenceIdeal (t : Rˣ) (f : ℤ → R) (P : Skein.QuantumTorus R t Skein.detForm) :
    P ∈ recurrenceIdeal t f ↔ torusAction t P f = 0 :=
  Iff.rfl

/-- The operator `∑ α_j(M) L^j` on `f`, with the sum over `j < d` for any bound `d` above the
degree of `α`. -/
theorem torusAction_polyOp_range (t : Rˣ) (α : R[X][X]) (f : ℤ → R) (n : ℤ) (d : ℕ)
    (hd : α.natDegree < d) :
    torusAction t (polyOp t α) f n =
      ∑ j ∈ Finset.range d, (α.coeff j).eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j) := by
  rw [torusAction_polyOp, Polynomial.sum_over_range' _ (fun j => by rw [eval_zero, zero_mul]) d hd]

/-- The operator `∑ α_j(M) L^j` lies in the recurrence ideal of `f` exactly when
`∑ α_j(t ^ (2 * n)) f (n + j) = 0` for all `n`. -/
theorem polyOp_mem_recurrenceIdeal_iff (t : Rˣ) (α : R[X][X]) (f : ℤ → R) :
    polyOp t α ∈ recurrenceIdeal t f ↔
      ∀ n : ℤ, (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) = 0 := by
  rw [mem_recurrenceIdeal]
  constructor
  · intro h n
    rw [← torusAction_polyOp, h]
    rfl
  · intro h
    funext n
    rw [torusAction_polyOp, h]
    rfl

end Ring

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The coefficient of `L ^ j` in `ofPolynomial t α` is the coefficient `α_j`. -/
theorem coeffZ_ofPolynomial_natCast (t : Rˣ) (α : R[X][X]) (j : ℕ) :
    coeffZ (LocalizedTorus.ofPolynomial t α) (j : ℤ) =
      algebraMap R[X] (ScaledField R t) (α.coeff j) := by
  classical
  rw [LocalizedTorus.ofPolynomial, Polynomial.sum, coeffZ_finset_sum]
  have h : ∀ i ∈ α.support, coeffZ (single (ofAdd (i : ℤ))
      (algebraMap R[X] (ScaledField R t) (α.coeff i)) : LocalizedTorus R t) (j : ℤ) =
      if i = j then algebraMap R[X] (ScaledField R t) (α.coeff j) else 0 := by
    intro i _
    have h1 := coeffZ_monomial (K := ScaledField R t) (i : ℤ)
      (algebraMap R[X] (ScaledField R t) (α.coeff i)) (j : ℤ)
    rw [SkewLaurent.monomial] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg (by exact_mod_cast hij)]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' α.support j]
  split_ifs with hj
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hj, map_zero]

/-- The coefficients of `ofPolynomial t α` in negative degrees vanish. -/
theorem coeffZ_ofPolynomial_of_neg (t : Rˣ) (α : R[X][X]) {n : ℤ} (hn : n < 0) :
    coeffZ (LocalizedTorus.ofPolynomial t α) n = 0 := by
  classical
  rw [LocalizedTorus.ofPolynomial, Polynomial.sum, coeffZ_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h1 := coeffZ_monomial (K := ScaledField R t) (i : ℤ)
    (algebraMap R[X] (ScaledField R t) (α.coeff i)) n
  rw [SkewLaurent.monomial] at h1
  rw [h1, if_neg (by omega)]

/-- The coefficients of `ofPolynomial t α` above the degree of `α` vanish. -/
theorem coeffZ_ofPolynomial_of_natDegree_lt (t : Rˣ) (α : R[X][X]) {n : ℤ}
    (hn : (α.natDegree : ℤ) < n) : coeffZ (LocalizedTorus.ofPolynomial t α) n = 0 := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hn.le)
  rw [coeffZ_ofPolynomial_natCast, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn),
    map_zero]

/-- `ofPolynomial t` is additive. -/
theorem ofPolynomial_add (t : Rˣ) (α β : R[X][X]) :
    LocalizedTorus.ofPolynomial t (α + β) =
      LocalizedTorus.ofPolynomial t α + LocalizedTorus.ofPolynomial t β := by
  apply ext_coeffZ
  intro n
  rw [coeffZ_add]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeffZ_ofPolynomial_of_neg t _ hn, coeffZ_ofPolynomial_of_neg t _ hn,
      coeffZ_ofPolynomial_of_neg t _ hn, add_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [coeffZ_ofPolynomial_natCast, coeffZ_ofPolynomial_natCast, coeffZ_ofPolynomial_natCast,
      Polynomial.coeff_add, map_add]

/-- `ofPolynomial t` sends `0` to `0`. -/
theorem ofPolynomial_zero (t : Rˣ) : LocalizedTorus.ofPolynomial t (0 : R[X][X]) = 0 := by
  rw [LocalizedTorus.ofPolynomial, Polynomial.sum_zero_index]

/-- `ofPolynomial t` is injective. -/
theorem ofPolynomial_injective (t : Rˣ) :
    Function.Injective (LocalizedTorus.ofPolynomial t (R := R)) := by
  intro α β h
  ext1 j
  have h1 := congrArg (fun Y => coeffZ Y (j : ℤ)) h
  simp only [coeffZ_ofPolynomial_natCast] at h1
  exact IsFractionRing.injective R[X] (ScaledField R t) h1

/-- `ofPolynomial t α` vanishes only for `α = 0`. -/
theorem ofPolynomial_eq_zero_iff (t : Rˣ) (α : R[X][X]) :
    LocalizedTorus.ofPolynomial t α = 0 ↔ α = 0 := by
  rw [← ofPolynomial_zero t]
  exact (ofPolynomial_injective t).eq_iff

/-- The top degree of `ofPolynomial t α` is the degree of `α` in `L`. -/
theorem isTop_ofPolynomial (t : Rˣ) {α : R[X][X]} (hα : α ≠ 0) :
    IsTop (LocalizedTorus.ofPolynomial t α) (α.natDegree : ℤ) := by
  refine ⟨?_, fun n hn => coeffZ_ofPolynomial_of_natDegree_lt t α hn⟩
  rw [coeffZ_ofPolynomial_natCast]
  intro h
  have h1 := (IsFractionRing.injective R[X] (ScaledField R t)) (h.trans (map_zero _).symm)
  exact hα (Polynomial.leadingCoeff_eq_zero.mp h1)

/-- If the constant coefficient of `α` is not zero, the bottom degree of `ofPolynomial t α` is
`0`. -/
theorem isBot_ofPolynomial (t : Rˣ) {α : R[X][X]} (h0 : α.coeff 0 ≠ 0) :
    IsBot (LocalizedTorus.ofPolynomial t α) 0 := by
  refine ⟨?_, fun n hn => coeffZ_ofPolynomial_of_neg t α hn⟩
  have h1 := coeffZ_ofPolynomial_natCast t α 0
  rw [Nat.cast_zero] at h1
  rw [h1]
  intro h
  exact h0 ((IsFractionRing.injective R[X] (ScaledField R t)) (h.trans (map_zero _).symm))

/-- The bottom degree of `ofPolynomial t α` is not negative. -/
theorem IsBot.nonneg_of_ofPolynomial (t : Rˣ) {α : R[X][X]} {l : ℤ}
    (hl : IsBot (LocalizedTorus.ofPolynomial t α) l) : 0 ≤ l := by
  by_contra h
  exact hl.1 (coeffZ_ofPolynomial_of_neg t α (not_le.mp h))

/-- Multiplying all coefficients by a polynomial `s` in `M` is left multiplication by `s` in the
localised torus. -/
theorem ofPolynomial_C_mul (t : Rˣ) (s : R[X]) (α : R[X][X]) :
    LocalizedTorus.ofPolynomial t (C s * α) =
      single 1 (algebraMap R[X] (ScaledField R t) s) * LocalizedTorus.ofPolynomial t α := by
  apply ext_coeffZ
  intro n
  have hm := coeffZ_monomial_mul (K := ScaledField R t) 0 (algebraMap R[X] (ScaledField R t) s)
    (LocalizedTorus.ofPolynomial t α) n
  rw [SkewLaurent.monomial, ofAdd_zero, one_smul, sub_zero] at hm
  rw [hm]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeffZ_ofPolynomial_of_neg t _ hn, coeffZ_ofPolynomial_of_neg t _ hn, mul_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [coeffZ_ofPolynomial_natCast, coeffZ_ofPolynomial_natCast, Polynomial.coeff_C_mul, map_mul]

/-- The coefficients of the left multiple of `Y` by a polynomial `s` in `M`. -/
theorem coeffZ_single_one_mul (t : Rˣ) (s : R[X]) (Y : LocalizedTorus R t) (n : ℤ) :
    coeffZ (single 1 (algebraMap R[X] (ScaledField R t) s) * Y) n =
      algebraMap R[X] (ScaledField R t) s * coeffZ Y n := by
  have hm := coeffZ_monomial_mul (K := ScaledField R t) 0 (algebraMap R[X] (ScaledField R t) s) Y n
  rwa [SkewLaurent.monomial, ofAdd_zero, one_smul, sub_zero] at hm

/-- Clearing denominators: an element of the localised torus with coefficients only in degrees
`0, …, d - 1` becomes, after left multiplication by a nonzero polynomial in `M`, a polynomial in
`L` of degree less than `d` with coefficients polynomial in `M`. -/
theorem exists_ofPolynomial_of_coeffZ (t : Rˣ) (d : ℕ) (Y : LocalizedTorus R t)
    (hY : ∀ n, coeffZ Y n ≠ 0 → 0 ≤ n ∧ n < d) :
    ∃ s : R[X], s ≠ 0 ∧ ∃ γ : R[X][X], γ.degree < d ∧
      single 1 (algebraMap R[X] (ScaledField R t) s) * Y = LocalizedTorus.ofPolynomial t γ := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R[X])
    (Finset.range d) (fun j : ℕ => coeffZ Y (j : ℤ))
  choose! p hp using hb
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ∑ j ∈ Finset.range d, Polynomial.monomial j (p j),
    ?_, ?_⟩
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_monomial, if_neg]
    have := Finset.mem_range.mp hj
    omega
  · apply ext_coeffZ
    intro n
    rw [coeffZ_single_one_mul]
    rcases lt_or_ge n 0 with hn | hn
    · have h1 : coeffZ Y n = 0 := by
        by_contra h1
        exact absurd (hY n h1).1 (not_le.mpr hn)
      rw [coeffZ_ofPolynomial_of_neg t _ hn, h1, mul_zero]
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeffZ_ofPolynomial_natCast, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (Finset.range d) j]
      split_ifs with hj
      · rw [hp j hj, Algebra.smul_def]
      · have h1 : coeffZ Y (j : ℤ) = 0 := by
          by_contra h1
          have := (hY _ h1).2
          rw [Finset.mem_range] at hj
          omega
        rw [h1, mul_zero, map_zero]

/-- Multiplying all coefficients by a polynomial `s` in `M` is left multiplication by `s` in the
quantum torus. -/
theorem polyOp_C_mul (t : Rˣ) (s : R[X]) (α : R[X][X]) :
    polyOp t (C s * α) = opM t s * polyOp t α := by
  apply ofTorus_injective t
  rw [map_mul, ofTorus_polyOp, ofTorus_polyOp, ofTorus_opM, ofPolynomial_C_mul]

/-- If the image of `P` lies in the extension of a left ideal `I` to the localised torus, then a
left multiple of `P` by a nonzero polynomial in `M` lies in `I`. -/
theorem exists_mul_mem_of_ofTorus_mem (t : Rˣ) (I : Ideal (Skein.QuantumTorus R t Skein.detForm))
    {P : Skein.QuantumTorus R t Skein.detForm}
    (hP : LocalizedTorus.ofTorus t P ∈ Ideal.map (LocalizedTorus.ofTorus t) I) :
    ∃ s : R[X], s ≠ 0 ∧ opM t s * P ∈ I := by
  obtain ⟨s, hs, P', hP', h⟩ := exists_mem_of_mem_map t I hP
  refine ⟨s, hs, ?_⟩
  have h1 : opM t s * P = P' := by
    apply ofTorus_injective t
    rw [map_mul, ofTorus_opM, h]
  rwa [h1]

/-- A criterion for a generator of the extension of a left ideal `I` of the quantum torus to the
localised torus: `α = ∑ α_j(M) L^j` lies in `I`, has a nonzero constant coefficient, and no
nonzero polynomial in `L` of smaller degree lies in `I`. -/
theorem span_ofPolynomial_eq_map (t : Rˣ) (I : Ideal (Skein.QuantumTorus R t Skein.detForm))
    {α : R[X][X]} (hmem : polyOp t α ∈ I) (h0 : α.coeff 0 ≠ 0)
    (hmin : ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < α.natDegree → polyOp t γ ∉ I) :
    Ideal.span {LocalizedTorus.ofPolynomial t α} = Ideal.map (LocalizedTorus.ofTorus t) I := by
  have hα : α ≠ 0 := fun h => h0 (by rw [h, Polynomial.coeff_zero])
  have hbot := isBot_ofPolynomial t h0
  have htop := isTop_ofPolynomial t hα
  have hα_mem : LocalizedTorus.ofPolynomial t α ∈ Ideal.map (LocalizedTorus.ofTorus t) I := by
    rw [← ofTorus_polyOp]
    exact Ideal.mem_map_of_mem _ hmem
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hα_mem
  · rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, Rem, hQ, hRem⟩ := exists_div_rem hbot htop (LocalizedTorus.ofTorus t P)
    have hRem_mem : Rem ∈ Ideal.map (LocalizedTorus.ofTorus t) I := by
      have h1 : Rem = LocalizedTorus.ofTorus t P - Q * LocalizedTorus.ofPolynomial t α := by
        rw [hQ]
        abel
      rw [h1]
      exact Ideal.sub_mem _ (Ideal.mem_map_of_mem _ hP) (Ideal.mul_mem_left _ _ hα_mem)
    obtain ⟨s, hs, γ, hγ, hsγ⟩ := exists_ofPolynomial_of_coeffZ t α.natDegree Rem hRem
    have hγ_mem : LocalizedTorus.ofTorus t (polyOp t γ) ∈
        Ideal.map (LocalizedTorus.ofTorus t) I := by
      rw [ofTorus_polyOp, ← hsγ]
      exact Ideal.mul_mem_left _ _ hRem_mem
    obtain ⟨s', hs', hmem'⟩ := exists_mul_mem_of_ofTorus_mem t I hγ_mem
    rw [← polyOp_C_mul] at hmem'
    have hγ0 : γ = 0 := by
      by_contra hγ0
      have hne : C s' * γ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs') hγ0
      refine hmin _ hne ?_ hmem'
      have h1 : (C s' * γ).natDegree ≤ γ.natDegree := natDegree_C_mul_le _ _
      have h2 : γ.natDegree < α.natDegree := by
        rwa [Polynomial.natDegree_lt_iff_degree_lt hγ0]
      omega
    rw [hγ0, ofPolynomial_zero] at hsγ
    have hRem0 : Rem = 0 := by
      rcases mul_eq_zero.mp hsγ with h | h
      · exfalso
        have h1 := congrArg (fun Y => coeffZ Y 0) h
        have h2 := coeffZ_monomial (K := ScaledField R t) 0
          (algebraMap R[X] (ScaledField R t) s) 0
        rw [SkewLaurent.monomial, if_pos rfl, ofAdd_zero] at h2
        simp only [coeffZ_zero] at h1
        rw [h2] at h1
        exact hs ((IsFractionRing.injective R[X] (ScaledField R t)) (h1.trans (map_zero _).symm))
      · exact h
    rw [SetLike.mem_coe, hQ, hRem0, add_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- Among the polynomials generating the same left ideal of the localised torus, one with a
nonzero constant coefficient has the least degree in `L`. -/
theorem natDegree_le_of_span_eq (t : Rˣ) {α β : R[X][X]} (h0 : α.coeff 0 ≠ 0)
    (h : Ideal.span {LocalizedTorus.ofPolynomial t α} =
      Ideal.span {LocalizedTorus.ofPolynomial t β}) : α.natDegree ≤ β.natDegree := by
  have hα : α ≠ 0 := fun h => h0 (by rw [h, Polynomial.coeff_zero])
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [ofPolynomial_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.span_singleton_eq_bot,
      ofPolynomial_eq_zero_iff] at h
    exact hα h
  obtain ⟨l, hl⟩ := exists_isBot ((ofPolynomial_eq_zero_iff t β).not.mpr hβ)
  have hw := width_eq_of_span_eq h (isBot_ofPolynomial t h0) (isTop_ofPolynomial t hα) hl
    (isTop_ofPolynomial t hβ)
  have hl0 := IsBot.nonneg_of_ofPolynomial t hl
  omega

/-- Multiplying a polynomial in `L` on the left by `L` raises the degrees by one and twists the
coefficients by `M ↦ t² M`. -/
theorem monomial_one_mul_ofPolynomial (t : Rˣ) (β : R[X][X]) :
    SkewLaurent.monomial 1 1 * LocalizedTorus.ofPolynomial t β =
      LocalizedTorus.ofPolynomial t (X * β.map (scalePoly t : R[X] →+* R[X])) := by
  apply ext_coeffZ
  intro n
  rw [coeffZ_monomial_mul, one_mul]
  rcases lt_or_ge n 1 with hn | hn
  · rw [coeffZ_ofPolynomial_of_neg t _ (by omega), smul_zero]
    rcases lt_or_ge n 0 with hn0 | hn0
    · rw [coeffZ_ofPolynomial_of_neg t _ hn0]
    · obtain rfl : n = ((0 : ℕ) : ℤ) := by omega
      rw [coeffZ_ofPolynomial_natCast, Polynomial.coeff_X_mul_zero, map_zero]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((j + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have h1 : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
    rw [h1, coeffZ_ofPolynomial_natCast, coeffZ_ofPolynomial_natCast, Polynomial.coeff_X_mul,
      Polynomial.coeff_map, ofAdd_smul, zpow_one]
    exact scaleAut_algebraMap t _

/-- A nonzero polynomial `α` in `L` with vanishing constant coefficient is `L` times a nonzero
polynomial of smaller degree. -/
theorem exists_monomial_one_mul_eq (t : Rˣ) {α : R[X][X]} (hα : α ≠ 0) (h0 : α.coeff 0 = 0) :
    ∃ β : R[X][X], β ≠ 0 ∧ β.natDegree < α.natDegree ∧
      SkewLaurent.monomial 1 1 * LocalizedTorus.ofPolynomial t β =
        LocalizedTorus.ofPolynomial t α := by
  have h1 : X * (α.divX.map ((scalePoly t).symm : R[X] →+* R[X])).map
      (scalePoly t : R[X] →+* R[X]) = α := by
    rw [Polynomial.map_map]
    have h2 : ((scalePoly t : R[X] →+* R[X]).comp ((scalePoly t).symm : R[X] →+* R[X])) =
        RingHom.id R[X] := by
      refine RingHom.ext fun x => ?_
      exact (scalePoly t).apply_symm_apply x
    rw [h2, Polynomial.map_id]
    have h3 := Polynomial.divX_mul_X_add α
    rw [h0, C_0, add_zero, mul_comm] at h3
    exact h3
  refine ⟨α.divX.map ((scalePoly t).symm : R[X] →+* R[X]), ?_, ?_, ?_⟩
  · intro h
    rw [h, Polynomial.map_zero, mul_zero] at h1
    exact hα h1.symm
  · have h4 : 0 < α.natDegree := by
      by_contra h4
      have h5 : α = C (α.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [h0, C_0] at h5
      exact hα h5
    have h2 := Polynomial.natDegree_map_le (f := ((scalePoly t).symm : R[X] →+* R[X])) (p := α.divX)
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one] at h2
    omega
  · rw [monomial_one_mul_ofPolynomial, h1]

/-- A nonzero polynomial in `L` with vanishing constant coefficient generates the same left ideal
of the localised torus as a polynomial of smaller degree. -/
theorem exists_natDegree_lt_span_eq (t : Rˣ) {α : R[X][X]} (hα : α ≠ 0) (h0 : α.coeff 0 = 0) :
    ∃ β : R[X][X], β.natDegree < α.natDegree ∧
      Ideal.span {LocalizedTorus.ofPolynomial t β} =
        Ideal.span {LocalizedTorus.ofPolynomial t α} := by
  obtain ⟨β, -, hdeg, hβ⟩ := exists_monomial_one_mul_eq t hα h0
  refine ⟨β, hdeg, ?_⟩
  rw [← hβ]
  exact (span_singleton_monomial_mul 1 one_ne_zero _).symm

/-- The image of the inverse shift `e (-1, 0)` in the localised torus is `L⁻¹`. -/
theorem ofTorus_shift_inv (t : Rˣ) :
    LocalizedTorus.ofTorus t (Skein.QuantumTorus.e t Skein.detForm (-1, 0)) =
      SkewLaurent.monomial (-1) 1 := by
  rw [ofTorus_e]
  simp [SkewLaurent.monomial]

/-- In the quantum torus, a nonzero polynomial `α` in `L` with vanishing constant coefficient is
`L` times a nonzero polynomial of smaller degree. -/
theorem exists_polyOp_eq_shift_inv_mul (t : Rˣ) {α : R[X][X]} (hα : α ≠ 0) (h0 : α.coeff 0 = 0) :
    ∃ β : R[X][X], β ≠ 0 ∧ β.natDegree < α.natDegree ∧
      polyOp t β = Skein.QuantumTorus.e t Skein.detForm (-1, 0) * polyOp t α := by
  obtain ⟨β, hβ0, hdeg, hβ⟩ := exists_monomial_one_mul_eq t hα h0
  refine ⟨β, hβ0, hdeg, ?_⟩
  apply ofTorus_injective t
  rw [map_mul, ofTorus_polyOp, ofTorus_polyOp, ofTorus_shift_inv, ← hβ, ← mul_assoc,
    SkewLaurent.monomial, SkewLaurent.monomial, single_mul_single, smul_one, mul_one,
    ← ofAdd_add, neg_add_cancel]
  exact (one_mul _).symm

/-- A nonzero polynomial in `L` whose image lies in the left ideal generated by `α`, where `α`
has a nonzero constant coefficient, has at least the degree of `α`. -/
theorem natDegree_le_of_mem_span (t : Rˣ) {α γ : R[X][X]} (h0 : α.coeff 0 ≠ 0) (hγ : γ ≠ 0)
    (hmem : LocalizedTorus.ofPolynomial t γ ∈ Ideal.span {LocalizedTorus.ofPolynomial t α}) :
    α.natDegree ≤ γ.natDegree := by
  have hα : α ≠ 0 := fun h => h0 (by rw [h, Polynomial.coeff_zero])
  obtain ⟨X, hX⟩ := Ideal.mem_span_singleton'.mp hmem
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hX
    exact hγ ((ofPolynomial_eq_zero_iff t γ).mp hX.symm)
  obtain ⟨l, hl⟩ := exists_isBot hX0
  obtain ⟨m, hm⟩ := exists_isTop hX0
  have hb := hl.mul (isBot_ofPolynomial t h0)
  have ht := hm.mul (isTop_ofPolynomial t hα)
  rw [hX] at hb ht
  have h1 := IsBot.nonneg_of_ofPolynomial t hb
  have h2 := ht.unique (isTop_ofPolynomial t hγ)
  have h3 := hl.le_of_isTop hm
  omega

/-- If `α` generates the extension of the left ideal `I` to the localised torus, a left multiple
of `α` by a nonzero polynomial in `M` lies in `I`. -/
theorem exists_polyOp_C_mul_mem (t : Rˣ) (I : Ideal (Skein.QuantumTorus R t Skein.detForm))
    {α : R[X][X]}
    (h : Ideal.span {LocalizedTorus.ofPolynomial t α} = Ideal.map (LocalizedTorus.ofTorus t) I) :
    ∃ s : R[X], s ≠ 0 ∧ polyOp t (C s * α) ∈ I := by
  have h1 : LocalizedTorus.ofTorus t (polyOp t α) ∈ Ideal.map (LocalizedTorus.ofTorus t) I := by
    rw [ofTorus_polyOp, ← h]
    exact Ideal.subset_span rfl
  obtain ⟨s, hs, hmem⟩ := exists_mul_mem_of_ofTorus_mem t I h1
  exact ⟨s, hs, by rwa [polyOp_C_mul]⟩

/-- A polynomial in `L` and its multiple by a nonzero polynomial in `M` generate the same left
ideal of the localised torus. -/
theorem span_ofPolynomial_C_mul (t : Rˣ) {s : R[X]} (hs : s ≠ 0) (α : R[X][X]) :
    Ideal.span {LocalizedTorus.ofPolynomial t (C s * α)} =
      Ideal.span {LocalizedTorus.ofPolynomial t α} := by
  rw [ofPolynomial_C_mul]
  have h1 : algebraMap R[X] (ScaledField R t) s ≠ 0 := fun h =>
    hs ((IsFractionRing.injective R[X] (ScaledField R t)) (h.trans (map_zero _).symm))
  exact span_singleton_monomial_mul 0 h1 _

/-- A nonzero polynomial `α = ∑ α_j(M) L^j` with a multiple `s(M) α`, `s ≠ 0`, in the left ideal
`I`, such that no nonzero polynomial in `L` of smaller degree lies in `I`, generates the extension
of `I` to the localised torus, with the least degree in `L` among the generators. -/
theorem span_eq_map_of_polyOp_C_mul_mem (t : Rˣ)
    (I : Ideal (Skein.QuantumTorus R t Skein.detForm)) {α : R[X][X]} (hα : α ≠ 0) {s : R[X]}
    (hs : s ≠ 0) (hmem : polyOp t (C s * α) ∈ I)
    (hmin : ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < α.natDegree → polyOp t γ ∉ I) :
    Ideal.span {LocalizedTorus.ofPolynomial t α} = Ideal.map (LocalizedTorus.ofTorus t) I ∧
      ∀ β : R[X][X], Ideal.span {LocalizedTorus.ofPolynomial t β} =
        Ideal.map (LocalizedTorus.ofTorus t) I → α.natDegree ≤ β.natDegree := by
  have hdeg : (C s * α).natDegree = α.natDegree := Polynomial.natDegree_C_mul hs
  have hsα : C s * α ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs) hα
  have hmin' : ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < (C s * α).natDegree → polyOp t γ ∉ I := by
    rw [hdeg]
    exact hmin
  have h0' : (C s * α).coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨β, hβ0, hβdeg, hβ⟩ := exists_polyOp_eq_shift_inv_mul t hsα h0
    exact hmin' β hβ0 hβdeg (hβ ▸ Ideal.mul_mem_left _ _ hmem)
  have h0 : α.coeff 0 ≠ 0 := by
    intro h0
    rw [Polynomial.coeff_C_mul, h0, mul_zero] at h0'
    exact h0' rfl
  have hgen : Ideal.span {LocalizedTorus.ofPolynomial t α} =
      Ideal.map (LocalizedTorus.ofTorus t) I := by
    rw [← span_ofPolynomial_C_mul t hs α]
    exact span_ofPolynomial_eq_map t I hmem h0' hmin'
  exact ⟨hgen, fun β hβ => natDegree_le_of_span_eq t h0 (hgen.trans hβ.symm)⟩

/-- A description of the generators of least degree with coprime coefficients in terms of the
left ideal `I` alone: the polynomial `α = ∑ α_j(M) L^j` generates the extension of `I` to the
localised torus, is primitive and has the least degree among such generators, if and only if it
is primitive, some multiple `s(M) α` with `s ≠ 0` lies in `I`, and no nonzero polynomial in `L`
of smaller degree lies in `I`. -/
theorem isLeastGenerator_iff (t : Rˣ) (I : Ideal (Skein.QuantumTorus R t Skein.detForm))
    (α : R[X][X]) :
    (Ideal.span {LocalizedTorus.ofPolynomial t α} = Ideal.map (LocalizedTorus.ofTorus t) I ∧
      α.IsPrimitive ∧ ∀ β : R[X][X], Ideal.span {LocalizedTorus.ofPolynomial t β} =
        Ideal.map (LocalizedTorus.ofTorus t) I → α.natDegree ≤ β.natDegree) ↔
    (α.IsPrimitive ∧ (∃ s : R[X], s ≠ 0 ∧ polyOp t (C s * α) ∈ I) ∧
      ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < α.natDegree → polyOp t γ ∉ I) := by
  constructor
  · rintro ⟨hgen, hprim, hmin⟩
    have hα : α ≠ 0 := hprim.ne_zero
    have h0 : α.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨β, hdeg, hβ⟩ := exists_natDegree_lt_span_eq t hα h0
      have := hmin β (hβ.trans hgen)
      omega
    refine ⟨hprim, exists_polyOp_C_mul_mem t I hgen, fun γ hγ hdeg hmem => ?_⟩
    have h1 : LocalizedTorus.ofPolynomial t γ ∈ Ideal.span {LocalizedTorus.ofPolynomial t α} := by
      rw [hgen, ← ofTorus_polyOp]
      exact Ideal.mem_map_of_mem _ hmem
    have := natDegree_le_of_mem_span t h0 hγ h1
    omega
  · rintro ⟨hprim, ⟨s, hs, hmem⟩, hmin⟩
    have key := span_eq_map_of_polyOp_C_mul_mem t I hprim.ne_zero hs hmem hmin
    exact ⟨key.1, hprim, key.2⟩

/-- Two polynomials in `L` with nonzero constant coefficients that generate the same left ideal
of the localised torus differ by a factor in `R(M)`: coefficient by coefficient,
`β_j = c α_j` for a nonzero rational function `c`. -/
theorem exists_coeff_eq_mul_of_span_eq (t : Rˣ) {α β : R[X][X]} (hα0 : α.coeff 0 ≠ 0)
    (hβ0 : β.coeff 0 ≠ 0)
    (h : Ideal.span {LocalizedTorus.ofPolynomial t α} =
      Ideal.span {LocalizedTorus.ofPolynomial t β}) :
    ∃ c : ScaledField R t, c ≠ 0 ∧ ∀ j : ℕ, algebraMap R[X] (ScaledField R t) (β.coeff j) =
      c * algebraMap R[X] (ScaledField R t) (α.coeff j) := by
  have hα : α ≠ 0 := fun h => hα0 (by rw [h, Polynomial.coeff_zero])
  have hβ : β ≠ 0 := fun h => hβ0 (by rw [h, Polynomial.coeff_zero])
  have hmem : LocalizedTorus.ofPolynomial t β ∈ Ideal.span {LocalizedTorus.ofPolynomial t α} :=
    h ▸ Ideal.subset_span rfl
  obtain ⟨X, hX⟩ := Ideal.mem_span_singleton'.mp hmem
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hX
    exact hβ ((ofPolynomial_eq_zero_iff t β).mp hX.symm)
  obtain ⟨l, hl⟩ := exists_isBot hX0
  obtain ⟨m, hm⟩ := exists_isTop hX0
  have hb := hl.mul (isBot_ofPolynomial t hα0)
  have ht := hm.mul (isTop_ofPolynomial t hα)
  rw [hX] at hb ht
  have hl0 : l = 0 := by
    have := hb.unique (isBot_ofPolynomial t hβ0)
    omega
  have hw := width_eq_of_span_eq h (isBot_ofPolynomial t hα0) (isTop_ofPolynomial t hα)
    (isBot_ofPolynomial t hβ0) (isTop_ofPolynomial t hβ)
  have hm0 : m = 0 := by
    have := ht.unique (isTop_ofPolynomial t hβ)
    omega
  subst hl0 hm0
  refine ⟨coeffZ X 0, hl.1, fun j => ?_⟩
  rw [← coeffZ_ofPolynomial_natCast, ← hX, eq_monomial_of_isBot_of_isTop hl hm,
    coeffZ_monomial_mul, coeffZ_monomial, if_pos rfl, sub_zero, ofAdd_zero, one_smul,
    coeffZ_ofPolynomial_natCast]

/-- Associated polynomials in `L` over `R[M]` differ by a unit of `R`. -/
theorem exists_unit_of_associated {α β : R[X][X]} (h : Associated α β) :
    ∃ u : Rˣ, β = C (C (u : R)) * α := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨p, hp, hpv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hp
  exact ⟨hr.unit, by rw [IsUnit.unit_spec, hpv, mul_comm]⟩

/-- Over a domain with greatest common divisors, the extension of a nonzero left ideal of the
quantum torus to the localised torus is generated by a primitive polynomial in `L` with nonzero
constant coefficient. -/
theorem exists_primitive_generator [IsGCDMonoid R] (t : Rˣ)
    (I : Ideal (Skein.QuantumTorus R t Skein.detForm)) (hI : I ≠ ⊥) :
    ∃ α : R[X][X], α.IsPrimitive ∧ α.coeff 0 ≠ 0 ∧
      Ideal.span {LocalizedTorus.ofPolynomial t α} =
        Ideal.map (LocalizedTorus.ofTorus t) I := by
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hPJ : LocalizedTorus.ofTorus t P ∈ Ideal.map (LocalizedTorus.ofTorus t) I :=
    Ideal.mem_map_of_mem _ hP
  have hne : LocalizedTorus.ofTorus t P ≠ 0 := fun h =>
    hP0 (ofTorus_injective t (h.trans (map_zero _).symm))
  obtain ⟨g, hg⟩ := (isPrincipal (Ideal.map (LocalizedTorus.ofTorus t) I)).principal
  have hg' : Ideal.map (LocalizedTorus.ofTorus t) I = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg', Ideal.span_singleton_eq_bot.mpr rfl] at hPJ
    exact hne hPJ
  obtain ⟨l, hl⟩ := exists_isBot hg0
  obtain ⟨m, hm⟩ := exists_isTop hg0
  have hb := hl.monomial_mul (-l) (one_ne_zero (α := ScaledField R t))
  have ht := hm.monomial_mul (-l) (one_ne_zero (α := ScaledField R t))
  rw [neg_add_cancel] at hb
  obtain ⟨s, hs, γ, -, hsγ⟩ := exists_ofPolynomial_of_coeffZ t ((m - l).toNat + 1)
    (SkewLaurent.monomial (-l) 1 * g) (fun n hn => by
      refine ⟨?_, ?_⟩
      · by_contra h
        exact hn (hb.2 n (not_le.mp h))
      · by_contra h
        apply hn
        apply ht.2
        have := Int.self_le_toNat (m - l)
        push_cast at h
        omega)
  have hs' : algebraMap R[X] (ScaledField R t) s ≠ 0 := fun h =>
    hs ((IsFractionRing.injective R[X] (ScaledField R t)) (h.trans (map_zero _).symm))
  have hγspan : Ideal.span {LocalizedTorus.ofPolynomial t γ} =
      Ideal.map (LocalizedTorus.ofTorus t) I := by
    rw [← hsγ, hg']
    exact (span_singleton_monomial_mul 0 hs' _).trans
      (span_singleton_monomial_mul (-l) one_ne_zero g)
  have hγ0 : γ.coeff 0 ≠ 0 := by
    intro h
    have h1 := coeffZ_ofPolynomial_natCast t γ 0
    rw [h, map_zero, ← hsγ, Nat.cast_zero, coeffZ_single_one_mul] at h1
    exact (mul_ne_zero hs' hb.1) h1
  have hγ : γ ≠ 0 := fun h => hγ0 (by rw [h, Polynomial.coeff_zero])
  let _ := Classical.arbitrary (NormalizedGCDMonoid R[X])
  have hc : γ.content ≠ 0 := fun h => hγ (Polynomial.content_eq_zero_iff.mp h)
  have hγeq := γ.eq_C_content_mul_primPart
  refine ⟨γ.primPart, γ.isPrimitive_primPart, ?_, ?_⟩
  · intro h
    rw [hγeq, Polynomial.coeff_C_mul, h, mul_zero] at hγ0
    exact hγ0 rfl
  · rw [← span_ofPolynomial_C_mul t hc, ← hγeq]
    exact hγspan

/-- The action of a multiple `s(M) α` on `f` is `s(t ^ (2 * n))` times that of `α`. -/
theorem torusAction_polyOp_C_mul (t : Rˣ) (s : R[X]) (α : R[X][X]) (f : ℤ → R) (n : ℤ) :
    torusAction t (polyOp t (C s * α)) f n =
      s.eval ((t ^ (2 * n) : Rˣ) : R) * torusAction t (polyOp t α) f n := by
  rw [polyOp_C_mul, map_mul, Module.End.mul_apply, torusAction_opM]

/-- Every nonzero polynomial in `L` generates the same left ideal of the localised torus as a
polynomial of larger degree. -/
theorem exists_natDegree_gt_span_eq (t : Rˣ) {α : R[X][X]} (hα : α ≠ 0) :
    ∃ β : R[X][X], α.natDegree < β.natDegree ∧
      Ideal.span {LocalizedTorus.ofPolynomial t β} =
        Ideal.span {LocalizedTorus.ofPolynomial t α} := by
  refine ⟨X * α.map (scalePoly t : R[X] →+* R[X]), ?_, ?_⟩
  · have hinj : Function.Injective (scalePoly t : R[X] →+* R[X]) := (scalePoly t).injective
    have h1 : α.map (scalePoly t : R[X] →+* R[X]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr hα
    rw [Polynomial.natDegree_X_mul h1, Polynomial.natDegree_map_eq_of_injective hinj]
    exact Nat.lt_succ_self _
  · rw [← monomial_one_mul_ofPolynomial]
    exact span_singleton_monomial_mul 1 one_ne_zero _

/-- The image of the constant polynomial `1` in the localised torus is `1`. -/
theorem ofPolynomial_one (t : Rˣ) : LocalizedTorus.ofPolynomial t (1 : R[X][X]) = 1 := by
  apply ext_coeffZ
  intro n
  have h : (1 : LocalizedTorus R t) = SkewLaurent.monomial 0 1 := rfl
  rw [h, coeffZ_monomial]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeffZ_ofPolynomial_of_neg t _ hn, if_neg (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [coeffZ_ofPolynomial_natCast, Polynomial.coeff_one]
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [if_neg hj, if_neg (by omega), map_zero]

omit [IsDomain R] in
/-- Every operator annihilates the zero function. -/
theorem recurrenceIdeal_zero (t : Rˣ) : recurrenceIdeal t (0 : ℤ → R) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [mem_recurrenceIdeal, map_zero]

/-- The extension of the recurrence ideal of the zero function is the whole localised torus. -/
theorem map_recurrenceIdeal_zero (t : Rˣ) :
    Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t (0 : ℤ → R)) = ⊤ := by
  rw [recurrenceIdeal_zero, Ideal.map_top]

/-- The variable `M`, as the constant polynomial `C X` in `L`, generates the whole localised
torus. -/
theorem span_ofPolynomial_C_X (t : Rˣ) :
    Ideal.span {LocalizedTorus.ofPolynomial t (C X : R[X][X])} = ⊤ := by
  have h1 := span_ofPolynomial_C_mul t (X_ne_zero (R := R)) 1
  rw [mul_one, ofPolynomial_one, Ideal.span_singleton_one] at h1
  exact h1

/-- The integer `k` acts on a polynomial `p` in `M` by substituting `t ^ (2 * k) M` for `M`. -/
theorem ofAdd_smul_algebraMap (t : Rˣ) (k : ℤ) (p : R[X]) :
    ofAdd k • algebraMap R[X] (ScaledField R t) p =
      algebraMap R[X] (ScaledField R t) (p.comp (C ((t ^ (2 * k) : Rˣ) : R) * X)) := by
  have h : ((MulSemiringAction.toRingHom (Multiplicative ℤ) (ScaledField R t) (ofAdd k)).comp
      (algebraMap R[X] (ScaledField R t))) =
      (algebraMap R[X] (ScaledField R t)).comp
        (Polynomial.compRingHom (C ((t ^ (2 * k) : Rˣ) : R) * X)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, Polynomial.coe_compRingHom,
        C_comp]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X] (ScaledField R t),
        Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    · simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, Polynomial.coe_compRingHom,
        X_comp]
      rw [map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply R R[X] (ScaledField R t), ← Algebra.smul_def]
      exact ofAdd_smul_varM t k
  exact RingHom.congr_fun h p

/-- In the localised torus, a power of `L` followed by a polynomial `a` in `M` is the monomial
with the coefficient `a(t ^ (2 * j) M)`: `L ^ j * a(M) = a(t ^ (2 * j) M) L ^ j`. -/
theorem ofTorus_shift_mul_opM (t : Rˣ) (j : ℤ) (a : R[X]) :
    LocalizedTorus.ofTorus t (Skein.QuantumTorus.e t Skein.detForm (j, 0) * opM t a) =
      single (ofAdd j)
        (algebraMap R[X] (ScaledField R t) (a.comp (C ((t ^ (2 * j) : Rˣ) : R) * X))) := by
  rw [map_mul, ofTorus_e, ofTorus_opM, SkewMonoidAlgebra.single_mul_single, mul_one,
    ofAdd_smul_algebraMap]
  simp

/-- `ofPolynomial t` sends the monomial `a(M) L^j` to the element with the single coefficient `a`
in degree `j`. -/
theorem ofPolynomial_C_mul_X_pow (t : Rˣ) (a : R[X]) (j : ℕ) :
    LocalizedTorus.ofPolynomial t (C a * X ^ j) =
      single (ofAdd (j : ℤ)) (algebraMap R[X] (ScaledField R t) a) := by
  rw [LocalizedTorus.ofPolynomial, C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index _ _ (by rw [map_zero, SkewMonoidAlgebra.single_zero])]

end Generators

/-! ### The recurrence of the unknot sequence -/

section Unknot

open Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- The sequence of the unknot in Le's normalisation: `n ↦ [n]`, the quantum integer in the
variable `t²`, so that `(t² - t⁻²) [n] = t ^ (2 * n) - t ^ (-(2 * n))`. -/
def unknotSeq (t : Rˣ) (n : ℤ) : R :=
  QuantumGroup.qInt (t ^ 2) n

/-- The first-order operator `t² (M² - 1) L - (t⁴ M² - 1)`, as a polynomial in `L` over
`R[M]`. -/
noncomputable def unknotPoly (t : Rˣ) : R[X][X] :=
  C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)

/-- The constant coefficient of `unknotPoly t` is `-(t⁴ M² - 1)`. -/
theorem unknotPoly_coeff_zero (t : Rˣ) :
    (unknotPoly t).coeff 0 = -(C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1) := by
  rw [unknotPoly, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub]

/-- The coefficient of `L` in `unknotPoly t` is `t² (M² - 1)`. -/
theorem unknotPoly_coeff_one (t : Rˣ) :
    (unknotPoly t).coeff 1 = C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1) := by
  rw [unknotPoly, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero,
    sub_zero]

/-- `unknotPoly t` has degree at most `1` in `L`. -/
theorem natDegree_unknotPoly_le (t : Rˣ) : (unknotPoly t).natDegree ≤ 1 := by
  rw [unknotPoly]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · rw [natDegree_C]
    exact Nat.zero_le 1

/-- The unknot sequence satisfies the first-order recurrence
`t² (t ^ (4 * n) - 1) [n + 1] = (t ^ (4 * n + 4) - 1) [n]`. -/
theorem polyOp_unknotPoly_mem (t : Rˣ) :
    polyOp t (unknotPoly t) ∈ recurrenceIdeal t (unknotSeq t) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_polyOp_range t _ _ n 2 (lt_of_le_of_lt (natDegree_unknotPoly_le t) (by norm_num)),
    Finset.sum_range_succ, Finset.sum_range_one, unknotPoly_coeff_zero, unknotPoly_coeff_one]
  have h1 := QuantumGroup.qInt_add_one (t ^ 2) n
  have h2 := QuantumGroup.qInt_add_one' (t ^ 2) n
  have hvv : (((t ^ 2 : Rˣ) : R)) * (((t ^ 2)⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmm : (((t ^ 2) ^ n : Rˣ) : R) * (((t ^ 2) ^ (-n) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have e1 : ((t ^ (2 * n) : Rˣ) : R) = (((t ^ 2) ^ n : Rˣ) : R) := by
    rw [zpow_mul, zpow_ofNat]
  have e4 : ((t ^ 4 : Rˣ) : R) = ((t ^ 2 : Rˣ) : R) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  simp only [unknotSeq, eval_neg, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    Nat.cast_zero, add_zero, Nat.cast_one, Pi.zero_apply, e1, e4]
  linear_combination (((t ^ 2 : Rˣ) : R) * (((t ^ 2) ^ n : Rˣ) : R) ^ 2) * h1
    - ((t ^ 2 : Rˣ) : R) * h2 - QuantumGroup.qInt (t ^ 2) n * hvv
    + (((t ^ 2 : Rˣ) : R) * (((t ^ 2) ^ n : Rˣ) : R)) * hmm

/-- If `t` has infinite order, the quantum integers `[n]` in the variable `t²` with `n ≠ 0` do
not vanish. -/
theorem unknotSeq_ne_zero (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {n : ℤ} (hn : n ≠ 0) :
    unknotSeq t n ≠ 0 := by
  intro h
  have h1 := QuantumGroup.sub_inv_mul_qInt (t ^ 2) n
  rw [unknotSeq] at h
  rw [h, mul_zero] at h1
  have h2 : (t ^ 2) ^ n = (t ^ 2) ^ (-n) := Units.ext (sub_eq_zero.mp h1.symm)
  have h3 : t ^ (4 * n) = 1 := by
    have h4 : (t ^ 2) ^ n * ((t ^ 2) ^ (-n))⁻¹ = 1 := by rw [h2, mul_inv_cancel]
    rw [← zpow_neg, neg_neg, ← zpow_add, ← zpow_natCast, ← zpow_mul] at h4
    rw [← h4]
    congr 1
    push_cast
    ring
  have := ht _ h3
  omega

/-- The second-order operator `L² - (t² + t⁻²) L + 1` with constant coefficients. -/
noncomputable def unknotSecondOrder (t : Rˣ) : R[X][X] :=
  X ^ 2 - C (C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R))) * X + 1

/-- The coefficient of `L²` in `unknotSecondOrder t` is `1`. -/
theorem unknotSecondOrder_coeff_two (t : Rˣ) : (unknotSecondOrder t).coeff 2 = 1 := by
  rw [unknotSecondOrder, coeff_add, coeff_sub, coeff_X_pow, if_pos rfl, coeff_C_mul, coeff_X,
    if_neg (by norm_num), mul_zero, sub_zero, coeff_one, if_neg (by norm_num), add_zero]

/-- The coefficient of `L` in `unknotSecondOrder t` is `-(t² + t⁻²)`. -/
theorem unknotSecondOrder_coeff_one (t : Rˣ) :
    (unknotSecondOrder t).coeff 1 = -C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R)) := by
  rw [unknotSecondOrder, coeff_add, coeff_sub, coeff_X_pow, if_neg (by norm_num), coeff_C_mul,
    coeff_X, if_pos rfl, mul_one, zero_sub, coeff_one, if_neg (by norm_num), add_zero]

/-- The constant coefficient of `unknotSecondOrder t` is `1`. -/
theorem unknotSecondOrder_coeff_zero (t : Rˣ) : (unknotSecondOrder t).coeff 0 = 1 := by
  rw [unknotSecondOrder, coeff_add, coeff_sub, coeff_X_pow, if_neg (by norm_num), coeff_C_mul,
    coeff_X, if_neg (by norm_num), mul_zero, sub_zero, coeff_one, if_pos rfl, zero_add]

/-- `unknotSecondOrder t` has degree at most `2` in `L`. -/
theorem natDegree_unknotSecondOrder_le (t : Rˣ) : (unknotSecondOrder t).natDegree ≤ 2 := by
  rw [unknotSecondOrder]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_X_pow_le 2
  · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by norm_num)
  · rw [natDegree_one]
    exact Nat.zero_le 2

/-- `unknotSecondOrder t` has degree `2` in `L`. -/
theorem natDegree_unknotSecondOrder [Nontrivial R] (t : Rˣ) :
    (unknotSecondOrder t).natDegree = 2 :=
  le_antisymm (natDegree_unknotSecondOrder_le t)
    (le_natDegree_of_ne_zero (by rw [unknotSecondOrder_coeff_two]; exact one_ne_zero))

/-- The unknot sequence satisfies the three-term recurrence
`[n + 2] - (t² + t⁻²) [n + 1] + [n] = 0`. -/
theorem polyOp_unknotSecondOrder_mem (t : Rˣ) :
    polyOp t (unknotSecondOrder t) ∈ recurrenceIdeal t (unknotSeq t) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_polyOp_range t _ _ n 3
      (lt_of_le_of_lt (natDegree_unknotSecondOrder_le t) (by norm_num)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    unknotSecondOrder_coeff_zero, unknotSecondOrder_coeff_one, unknotSecondOrder_coeff_two]
  have h1 := QuantumGroup.qInt_two_mul (t ^ 2) (n + 1)
  have h2 := QuantumGroup.qInt_two (t ^ 2)
  have e1 : n + 1 + 1 = n + 2 := by ring
  have e2 : n + 1 - 1 = n := by ring
  rw [h2, e1, e2] at h1
  simp only [unknotSeq, eval_neg, eval_C, eval_one, Nat.cast_zero, add_zero, Nat.cast_one,
    Nat.cast_ofNat, Pi.zero_apply]
  linear_combination -h1

end Ring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The coefficient `t² (M² - 1)` of `L` in `unknotPoly t` is not zero. -/
theorem unknotPoly_coeff_one_ne_zero (t : Rˣ) : (unknotPoly t).coeff 1 ≠ 0 := by
  rw [unknotPoly_coeff_one]
  intro h
  have h1 := congrArg (fun p : R[X] => p.coeff 2) h
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at h1
  norm_num at h1

/-- `unknotPoly t` has degree `1` in `L`. -/
theorem natDegree_unknotPoly (t : Rˣ) : (unknotPoly t).natDegree = 1 :=
  le_antisymm (natDegree_unknotPoly_le t)
    (le_natDegree_of_ne_zero (unknotPoly_coeff_one_ne_zero t))

/-- The constant coefficient `-(t⁴ M² - 1)` of `unknotPoly t` is not zero. -/
theorem unknotPoly_coeff_zero_ne_zero (t : Rˣ) : (unknotPoly t).coeff 0 ≠ 0 := by
  rw [unknotPoly_coeff_zero]
  intro h
  have h1 := congrArg (fun p : R[X] => p.coeff 0) h
  simp only [coeff_neg, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at h1
  norm_num at h1

/-- If `t⁴ ≠ 1`, the coefficients `t² (M² - 1)` and `-(t⁴ M² - 1)` of `unknotPoly t` have no
common divisor in `R[M]` other than units. -/
theorem unknotPoly_isPrimitive (t : Rˣ) (ht : t ^ 4 ≠ 1) : (unknotPoly t).IsPrimitive := by
  intro r hr
  have h0 : r ∣ (unknotPoly t).coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
  have h1 : r ∣ (unknotPoly t).coeff 1 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1
  rw [unknotPoly_coeff_zero] at h0
  rw [unknotPoly_coeff_one] at h1
  -- `r` divides the nonzero constant `t⁴ - 1`
  have h2 : r ∣ C (((t ^ 4 : Rˣ) : R) - 1) := by
    have h3 : C (((t ^ 4 : Rˣ) : R) - 1) =
        -(-(C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) -
          C ((t ^ 2 : Rˣ) : R) * (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) := by
      have e4 : ((t ^ 4 : Rˣ) : R) = ((t ^ 2 : Rˣ) : R) * ((t ^ 2 : Rˣ) : R) := by
        rw [← Units.val_mul, ← pow_add]
      rw [e4, C_sub, C_mul, C_1]
      ring
    rw [h3]
    exact dvd_sub (dvd_neg.mpr h0) (Dvd.dvd.mul_left h1 _)
  have hne : ((t ^ 4 : Rˣ) : R) - 1 ≠ 0 := by
    intro h
    apply ht
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp h
  have hdeg : r.natDegree = 0 := by
    have := Polynomial.natDegree_le_of_dvd h2 (C_ne_zero.mpr hne)
    rw [natDegree_C] at this
    omega
  obtain ⟨a, rfl⟩ : ∃ a : R, r = C a := ⟨r.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  -- the constant `a` divides the unit `t²`, the leading coefficient of `t² (M² - 1)`
  obtain ⟨s, hs⟩ := h1
  have h4 := congrArg (fun p : R[X] => p.coeff 2) hs
  simp only [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one] at h4
  norm_num at h4
  exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one (s.coeff 2 * ((t ^ 2)⁻¹ : Rˣ))
    (by rw [← mul_assoc, ← h4, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]))

/-- If `t` has infinite order, no nonzero polynomial in `M` alone annihilates the unknot
sequence. -/
theorem polyOp_notMem_of_natDegree_lt (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0)
    (γ : R[X][X]) (hγ : γ ≠ 0) (hdeg : γ.natDegree < (unknotPoly t).natDegree) :
    polyOp t γ ∉ recurrenceIdeal t (unknotSeq t) := by
  rw [natDegree_unknotPoly] at hdeg
  intro hmem
  rw [mem_recurrenceIdeal] at hmem
  apply hγ
  have hγC : γ = C (γ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  rw [hγC, C_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ((t ^ (2 * ((k : ℤ) + 1)) : Rˣ) : R)) ?_ ?_
  · intro a b hab
    have h1 : t ^ (2 * ((a : ℤ) + 1)) = t ^ (2 * ((b : ℤ) + 1)) := Units.ext hab
    have h2 : t ^ (2 * ((a : ℤ) + 1) - 2 * ((b : ℤ) + 1)) = 1 := by
      rw [zpow_sub, h1, mul_inv_cancel]
    have := ht _ h2
    omega
  · intro k
    have h1 := congrFun hmem ((k : ℤ) + 1)
    rw [torusAction_polyOp_range t γ _ _ 1 hdeg, Finset.sum_range_one] at h1
    simp only [Nat.cast_zero, add_zero, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (unknotSeq_ne_zero t ht (by omega))

/-- If `t` has infinite order, `unknotPoly t` generates the extension of the recurrence ideal of
the unknot sequence to the localised torus. -/
theorem span_unknotPoly (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    Ideal.span {LocalizedTorus.ofPolynomial t (unknotPoly t)} =
      Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t (unknotSeq t)) :=
  span_ofPolynomial_eq_map t _ (polyOp_unknotPoly_mem t) (unknotPoly_coeff_zero_ne_zero t)
    (polyOp_notMem_of_natDegree_lt t ht)

/-- In a domain with `t⁴ ≠ 1`, a function `f` with
`(t² - t⁻²) f n = t ^ (2 * n) - t ^ (-(2 * n))` for every integer `n` is the unknot sequence. -/
theorem eq_unknotSeq_of_sub_mul_eq (t : Rˣ) (ht : t ^ 4 ≠ 1) {f : ℤ → R}
    (hf : ∀ n : ℤ, (((t ^ 2 : Rˣ) : R) - ((t ^ (-2 : ℤ) : Rˣ) : R)) * f n =
      ((t ^ (2 * n) : Rˣ) : R) - ((t ^ (-(2 * n)) : Rˣ) : R)) :
    f = unknotSeq t := by
  have h0 : ((t ^ 2 : Rˣ) : R) - ((t ^ (-2 : ℤ) : Rˣ) : R) ≠ 0 := by
    intro h
    apply ht
    have h' : t ^ 2 = t ^ (-2 : ℤ) := Units.ext (sub_eq_zero.mp h)
    have h4 : t ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = 2 - (-2) by norm_num, zpow_sub, ← h', zpow_ofNat, mul_inv_cancel]
    exact_mod_cast h4
  funext n
  apply mul_left_cancel₀ h0
  rw [hf n, unknotSeq]
  have h := QuantumGroup.sub_inv_mul_qInt (t ^ 2) n
  rw [show ((t ^ (-2 : ℤ) : Rˣ) : R) = (((t ^ 2)⁻¹ : Rˣ) : R) by rw [zpow_neg, zpow_ofNat], h,
    ← zpow_natCast t 2, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat, mul_neg]

end Domain

section Instances

/-- The rational number `2`, as a unit, has infinite order. -/
theorem rat_two_zpow_eq_one {k : ℤ} (h : (Units.mk0 (2 : ℚ) two_ne_zero) ^ k = 1) : k = 0 := by
  have h1 : (2 : ℚ) ^ k = 1 := by
    have := congrArg Units.val h
    rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h1

/-- The unknot sequence over `ℚ` at `t = 2` is `n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`. -/
theorem unknotSeq_two :
    unknotSeq (Units.mk0 (2 : ℚ) two_ne_zero) =
      fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4) := by
  funext n
  rw [unknotSeq, QuantumGroup.qInt_eq_div _ (by norm_num)]
  norm_num

/-- The polynomial of the unknot over `ℚ` at `t = 2` is `4 (M² - 1) L - (16 M² - 1)`. -/
theorem unknotPoly_two :
    unknotPoly (Units.mk0 (2 : ℚ) two_ne_zero) =
      C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) := by
  rw [unknotPoly]
  norm_num

open LaurentPolynomial in
/-- Powers of a unit of a Laurent polynomial ring equal to the variable `T`. -/
theorem laurent_val_zpow {A : Type*} [CommRing A] (t : A[T;T⁻¹]ˣ) (ht : (t : A[T;T⁻¹]) = T 1)
    (k : ℤ) : ((t ^ k : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T k := by
  have hinv : ((t⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [ht, ← T_add]
    simp
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, ht, ← T_add]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

open LaurentPolynomial in
/-- The variable `T` of a Laurent polynomial ring over a nontrivial ring has infinite order. -/
theorem laurent_zpow_eq_one {A : Type*} [CommRing A] [Nontrivial A] (t : A[T;T⁻¹]ˣ)
    (ht : (t : A[T;T⁻¹]) = T 1) {k : ℤ} (h : t ^ k = 1) : k = 0 := by
  have h1 : (T k : A[T;T⁻¹]) = T 0 := by
    rw [← laurent_val_zpow t ht k, h, Units.val_one, T_zero]
  have h2 := congrArg (fun p : A[T;T⁻¹] => p.coeff k) h1
  simp only [T_apply, if_true] at h2
  by_contra hk
  rw [if_neg (fun h0 : (0 : ℤ) = k => hk h0.symm)] at h2
  exact one_ne_zero h2

open LaurentPolynomial in
/-- The units of the Laurent polynomials over a domain are the monomials with a unit
coefficient. -/
theorem laurent_unit_eq {A : Type*} [CommRing A] [IsDomain A] (u : A[T;T⁻¹]ˣ) :
    ∃ (a : Aˣ) (n : ℤ), (u : A[T;T⁻¹]) = LaurentPolynomial.C (a : A) * T n := by
  obtain ⟨n, p, hp⟩ := (u : A[T;T⁻¹]).exists_T_pow
  obtain ⟨m, q, hq⟩ := ((u⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]).exists_T_pow
  have hpq : p * q = X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, map_pow, Polynomial.toLaurent_X, T_pow, mul_one, Nat.cast_add, T_add]
    calc (u : A[T;T⁻¹]) * T n * (((u⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) * T m)
        = ((u : A[T;T⁻¹]) * ((u⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) * (T n * T m) := by ring
      _ = T n * T m := by rw [Units.mul_inv, one_mul]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp (Dvd.intro _ hpq)
  obtain ⟨w, hw⟩ := hi.symm
  obtain ⟨a, ha, haw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨ha.unit, (i : ℤ) - n, ?_⟩
  have h1 : (u : A[T;T⁻¹]) * T n = LaurentPolynomial.C a * T i := by
    rw [← hp, ← hw, ← haw, map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one,
      Polynomial.toLaurent_C, mul_comm]
  rw [IsUnit.unit_spec, T_sub, ← mul_assoc, ← h1, mul_assoc, ← T_add, add_neg_cancel, T_zero,
    mul_one]

open LaurentPolynomial in
/-- The units of `ℤ[t, t⁻¹]` are the powers of `t` and their negatives. -/
theorem int_laurent_unit_eq (u : ℤ[T;T⁻¹]ˣ) :
    ∃ n : ℤ, (u : ℤ[T;T⁻¹]) = T n ∨ (u : ℤ[T;T⁻¹]) = -T n := by
  obtain ⟨a, n, h⟩ := laurent_unit_eq u
  refine ⟨n, ?_⟩
  rcases Int.units_eq_one_or a with rfl | rfl
  · left
    rw [h, Units.val_one, map_one, one_mul]
  · right
    rw [h, Units.val_neg, Units.val_one, map_neg, map_one, neg_one_mul]

end Instances

end Unknot

/-! ### The recurrence of the trefoil sequence -/

section Trefoil

open Finset Skein

variable {R : Type*} [CommRing R]

/-- The summand `x ^ (n * k) * ∏_{i < k} (1 - x ^ (n - 1 - i))` of the trefoil sum. -/
def trefoilTerm (x : R) (n k : ℕ) : R :=
  x ^ (n * k) * ∏ i ∈ range k, (1 - x ^ (n - 1 - i))

/-- The sum `∑_{k < n} x ^ (n * k) * ∏_{i < k} (1 - x ^ (n - 1 - i))`. -/
def trefoilSum (x : R) (n : ℕ) : R :=
  ∑ k ∈ range n, trefoilTerm x n k

/-- The product of the trefoil sum with the geometric sum `1 + x + ⋯ + x ^ (n - 1)`. -/
def trefoilCore (x : R) (n : ℕ) : R :=
  (∑ j ∈ range n, x ^ j) * trefoilSum x n

/-- The summand of index `0` is `1`. -/
theorem trefoilTerm_zero (x : R) (n : ℕ) : trefoilTerm x n 0 = 1 := by
  simp [trefoilTerm]

/-- The summand of index `n` vanishes: its product contains the factor `1 - x ^ 0`. -/
theorem trefoilTerm_self (x : R) {n : ℕ} (hn : 0 < n) : trefoilTerm x n n = 0 := by
  rw [trefoilTerm, Finset.prod_eq_zero (i := n - 1) (mem_range.mpr (by omega)) (by simp),
    mul_zero]

/-- The summands for `n + 1` in terms of the summands for `n`. -/
theorem trefoilTerm_succ_succ (x : R) (n k : ℕ) :
    trefoilTerm x (n + 1) (k + 1) = x ^ (n + 1) * (1 - x ^ n) * (x ^ k * trefoilTerm x n k) := by
  rw [trefoilTerm, trefoilTerm, Finset.prod_range_succ']
  have h : ∀ i ∈ range k, (1 - x ^ (n + 1 - 1 - (i + 1))) = 1 - x ^ (n - 1 - i) := by
    intro i _
    congr 2
    omega
  rw [Finset.prod_congr rfl h]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  ring

/-- The recurrence of the summands in the summation index. -/
theorem trefoilTerm_succ (x : R) {n k : ℕ} (hk : k < n) :
    x ^ (k + 1) * trefoilTerm x n (k + 1) =
      x ^ (n + 1) * (x ^ k * trefoilTerm x n k) - x ^ (2 * n) * trefoilTerm x n k := by
  rw [trefoilTerm, trefoilTerm, Finset.prod_range_succ]
  have h : x ^ (k + 1) * x ^ (n - 1 - k) = x ^ n := by
    rw [← pow_add]
    congr 1
    omega
  linear_combination (-(x ^ (n * k) * x ^ n * ∏ i ∈ range k, (1 - x ^ (n - 1 - i)))) * h

/-- The weighted sum `∑_{k < n} x ^ k * trefoilTerm x n k`. -/
def trefoilWeighted (x : R) (n : ℕ) : R :=
  ∑ k ∈ range n, x ^ k * trefoilTerm x n k

/-- The sum for `n + 1` in terms of the weighted sum for `n`. -/
theorem trefoilSum_succ (x : R) (n : ℕ) :
    trefoilSum x (n + 1) = 1 + x ^ (n + 1) * (1 - x ^ n) * trefoilWeighted x n := by
  rw [trefoilSum, Finset.sum_range_succ', trefoilTerm_zero, trefoilWeighted, Finset.mul_sum,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => trefoilTerm_succ_succ x n k

/-- The weighted sum in terms of the sum, by telescoping. -/
theorem trefoilWeighted_mul (x : R) {n : ℕ} (hn : 0 < n) :
    (1 - x ^ (n + 1)) * trefoilWeighted x n = 1 - x ^ (2 * n) * trefoilSum x n := by
  have h1 : ∑ k ∈ range n, x ^ (k + 1) * trefoilTerm x n (k + 1) =
      trefoilWeighted x n - 1 := by
    have h2 := Finset.sum_range_succ' (fun k => x ^ k * trefoilTerm x n k) n
    have h3 := Finset.sum_range_succ (fun k => x ^ k * trefoilTerm x n k) n
    rw [h3, trefoilTerm_self x hn, mul_zero, add_zero, pow_zero, one_mul, trefoilTerm_zero] at h2
    rw [trefoilWeighted, h2, add_sub_cancel_right]
  have h4 : ∑ k ∈ range n, x ^ (k + 1) * trefoilTerm x n (k + 1) =
      x ^ (n + 1) * trefoilWeighted x n - x ^ (2 * n) * trefoilSum x n := by
    rw [trefoilWeighted, trefoilSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => trefoilTerm_succ x (mem_range.mp hk)
  linear_combination h4 - h1

/-- The first-order inhomogeneous recurrence of the trefoil sums. -/
theorem trefoilCore_succ (x : R) (n : ℕ) :
    trefoilCore x (n + 1) + x ^ (3 * n + 1) * trefoilCore x n = ∑ j ∈ range (2 * n + 1), x ^ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trefoilCore, trefoilSum, trefoilTerm]
  have hg : ∀ m : ℕ, (1 - x) * ∑ j ∈ range m, x ^ j = 1 - x ^ m := fun m => mul_neg_geom_sum x m
  have hsum : ∑ j ∈ range (2 * n + 1), x ^ j =
      ∑ j ∈ range (n + 1), x ^ j + x ^ (n + 1) * ∑ j ∈ range n, x ^ j := by
    rw [show 2 * n + 1 = (n + 1) + n by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => pow_add x (n + 1) j
  have h1 := trefoilSum_succ x n
  have h2 := trefoilWeighted_mul x hn
  have h3 := hg n
  have h4 := hg (n + 1)
  rw [trefoilCore, trefoilCore, hsum, h1]
  set G := ∑ j ∈ range n, x ^ j
  set G' := ∑ j ∈ range (n + 1), x ^ j
  set V := trefoilWeighted x n
  set S := trefoilSum x n
  -- G' (1 - x^n) = G (1 - x^(n+1))
  linear_combination (x ^ (n + 1) * G) * h2 - (x ^ (n + 1) * V * G') * h3
    + (x ^ (n + 1) * V * G) * h4

/-- The second-order homogeneous recurrence of the trefoil sums. -/
theorem trefoilCore_succ_succ (x : R) (n : ℕ) :
    (1 - x ^ (2 * n + 1)) * (trefoilCore x (n + 2) + x ^ (3 * n + 4) * trefoilCore x (n + 1)) =
      (1 - x ^ (2 * n + 3)) * (trefoilCore x (n + 1) + x ^ (3 * n + 1) * trefoilCore x n) := by
  have h1 := trefoilCore_succ x n
  have h2 := trefoilCore_succ x (n + 1)
  have e : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
  have e' : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
  rw [e, e'] at h2
  rw [h1, h2]
  have h3 := mul_neg_geom_sum x (2 * n + 1)
  have h4 := mul_neg_geom_sum x (2 * n + 3)
  linear_combination (-(∑ j ∈ range (2 * n + 3), x ^ j)) * h3 +
    (∑ j ∈ range (2 * n + 1), x ^ j) * h4

/-- The elimination step, nonnegative case. -/
theorem trefoil_aux_pos {T w A B E0 E1 E2 : R} (hTw : T * w = 1) (hAB : A * B = 1)
    (hII : (1 - w ^ 4 * B ^ 4) * (E2 + w ^ 16 * B ^ 6 * E1) =
      (1 - w ^ 12 * B ^ 4) * (E1 + w ^ 4 * B ^ 6 * E0)) :
    (T ^ 4 * A ^ 10 - A ^ 6) * (T ^ 2 * (w ^ 4 * B) * E2) -
        (T ^ 2 * A ^ 10 + w ^ 18 - w ^ 10 * A ^ 6 - w ^ 14 * A ^ 4) * (T ^ 2 * (w ^ 2 * B) * E1) +
        (w ^ 16 - w ^ 4 * A ^ 4) * (T ^ 2 * B * E0) = 0 := by
  have h2 : T ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hTw, one_pow]
  have h4 : T ^ 4 * w ^ 4 = 1 := by rw [← mul_pow, hTw, one_pow]
  have h6 : T ^ 6 * w ^ 6 = 1 := by rw [← mul_pow, hTw, one_pow]
  have g4 : A ^ 4 * B ^ 4 = 1 := by rw [← mul_pow, hAB, one_pow]
  have g6 : A ^ 6 * B ^ 6 = 1 := by rw [← mul_pow, hAB, one_pow]
  have g10 : A ^ 10 * B ^ 10 = 1 := by rw [← mul_pow, hAB, one_pow]
  have hu : IsUnit (w ^ 6 * B ^ 10) :=
    ((IsUnit.of_mul_eq_one T (by rw [mul_comm]; exact hTw)).pow 6).mul
      ((IsUnit.of_mul_eq_one A (by rw [mul_comm]; exact hAB)).pow 10)
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination (w ^ 4 * B) * hII
    + (w ^ 4 * B * E2 * (A ^ 10 * B ^ 10)) * h6 + (w ^ 4 * B * E2) * g10
    - (w ^ 8 * B ^ 5 * E2 * (A ^ 6 * B ^ 6)) * h2 - (w ^ 8 * B ^ 5 * E2) * g6
    - (w ^ 4 * B * E1 * (A ^ 10 * B ^ 10)) * h4 - (w ^ 4 * B * E1) * g10
    - (w ^ 24 * B ^ 11 * E1) * h2
    + (w ^ 16 * B ^ 5 * E1 * (A ^ 6 * B ^ 6)) * h2 + (w ^ 16 * B ^ 5 * E1) * g6
    + (w ^ 20 * B ^ 7 * E1 * (A ^ 4 * B ^ 4)) * h2 + (w ^ 20 * B ^ 7 * E1) * g4
    + (w ^ 20 * B ^ 11 * E0) * h2
    - (w ^ 8 * B ^ 7 * E0 * (A ^ 4 * B ^ 4)) * h2 - (w ^ 8 * B ^ 7 * E0) * g4

/-- The elimination step, negative case. -/
theorem trefoil_aux_neg {T w B E0 E1 E2 : R} (hTw : T * w = 1)
    (hII : (1 - w ^ 4 * B ^ 4) * (E2 + w ^ 16 * B ^ 6 * E1) =
      (1 - w ^ 12 * B ^ 4) * (E1 + w ^ 4 * B ^ 6 * E0)) :
    (T ^ 4 * (B * w ^ 4) ^ 10 - (B * w ^ 4) ^ 6) * (-(T ^ 2 * B * E0)) -
        (T ^ 2 * (B * w ^ 4) ^ 10 + w ^ 18 - w ^ 10 * (B * w ^ 4) ^ 6 - w ^ 14 * (B * w ^ 4) ^ 4) *
          (-(T ^ 2 * (w ^ 2 * B) * E1)) +
        (w ^ 16 - w ^ 4 * (B * w ^ 4) ^ 4) * (-(T ^ 2 * (w ^ 4 * B) * E2)) = 0 := by
  have h2 : T ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hTw, one_pow]
  have h4 : T ^ 4 * w ^ 4 = 1 := by rw [← mul_pow, hTw, one_pow]
  have h6 : T ^ 6 * w ^ 6 = 1 := by rw [← mul_pow, hTw, one_pow]
  have hu : IsUnit (w ^ 6) := (IsUnit.of_mul_eq_one T (by rw [mul_comm]; exact hTw)).pow 6
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination (-(w ^ 24 * B)) * hII - (w ^ 40 * B ^ 11 * E0) * h6
    + (w ^ 28 * B ^ 7 * E0) * h2 + (w ^ 44 * B ^ 11 * E1) * h4 + (w ^ 24 * B * E1) * h2
    - (w ^ 40 * B ^ 7 * E1) * h2 - (w ^ 36 * B ^ 5 * E1) * h2 - (w ^ 24 * B * E2) * h2
    + (w ^ 28 * B ^ 5 * E2) * h2

/-- The coloured Jones function of the right-handed trefoil, up to the sign `(-1) ^ (n - 1)`:
for `n ≥ 0`, with `[n]' = 1 + t⁻⁴ + ⋯ + t ^ (-4 * (n - 1)) = (1 - t ^ (-4 * n)) / (1 - t⁻⁴)`,
`J(n) = t ^ (2 - 2 * n) * [n]' *
  ∑_{k < n} t ^ (-4 * n * k) * ∏_{i = 1}^{k} (1 - t ^ (4 * i - 4 * n))`,
and `J(-n) = -J(n)`. -/
def trefoilSeq (t : Rˣ) (n : ℤ) : R :=
  (n.sign : R) * (((t ^ 2 : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) ^ (2 * n.natAbs) *
    trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) n.natAbs)

/-- The value at `0` is the empty sum. -/
theorem trefoilCore_zero (x : R) : trefoilCore x 0 = 0 := by
  simp [trefoilCore]

/-- The trefoil sequence at a natural number. -/
theorem trefoilSeq_natCast (t : Rˣ) (m : ℕ) :
    trefoilSeq t m = ((t ^ 2 : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) ^ (2 * m) *
      trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [trefoilSeq, trefoilCore_zero]
  · rw [trefoilSeq, Int.sign_natCast_of_ne_zero (by omega), Int.cast_one, one_mul,
      Int.natAbs_natCast]

/-- The trefoil sequence is odd. -/
theorem trefoilSeq_neg (t : Rˣ) (n : ℤ) : trefoilSeq t (-n) = -trefoilSeq t n := by
  rw [trefoilSeq, trefoilSeq, Int.sign_neg, Int.natAbs_neg, Int.cast_neg, neg_mul]

/-- A natural power of a unit, as an integer power. -/
theorem val_zpow_natCast_eq (t : Rˣ) (k : ℕ) : ((t ^ (k : ℤ) : Rˣ) : R) = (t : R) ^ k := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- A negative integer power of a unit is a natural power of its inverse. -/
theorem val_zpow_neg_natCast_eq (t : Rˣ) (k : ℕ) :
    ((t ^ (-(k : ℤ)) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

/-- The second-order recurrence of the right-handed trefoil: the operator
`(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` annihilates
`trefoilSeq t`. -/
theorem trefoilSeq_recurrence (t : Rˣ) (n : ℤ) :
    (((t ^ (4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 - ((t ^ (2 * n) : Rˣ) : R) ^ 6) *
          trefoilSeq t (n + 2) -
        (((t ^ (2 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 + ((t ^ (-18 : ℤ) : Rˣ) : R) -
            ((t ^ (-10 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 6 -
            ((t ^ (-14 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) * trefoilSeq t (n + 1) +
        (((t ^ (-16 : ℤ) : Rˣ) : R) - ((t ^ (-4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) *
          trefoilSeq t n = 0 := by
  have hTw : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have e4 : ((t ^ (4 : ℤ) : Rˣ) : R) = (t : R) ^ 4 := val_zpow_natCast_eq t 4
  have e2 : ((t ^ (2 : ℤ) : Rˣ) : R) = (t : R) ^ 2 := val_zpow_natCast_eq t 2
  have e2' : ((t ^ 2 : Rˣ) : R) = (t : R) ^ 2 := Units.val_pow_eq_pow_val t 2
  have e18 : ((t ^ (-18 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 18 := val_zpow_neg_natCast_eq t 18
  have e10 : ((t ^ (-10 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 10 := val_zpow_neg_natCast_eq t 10
  have e14 : ((t ^ (-14 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 14 := val_zpow_neg_natCast_eq t 14
  have e16 : ((t ^ (-16 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 16 := val_zpow_neg_natCast_eq t 16
  have e4' : ((t ^ (-4 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 4 := val_zpow_neg_natCast_eq t 4
  rw [e4, e2, e18, e10, e14, e16, e4']
  have hII : ∀ m : ℕ, (1 - ((t⁻¹ : Rˣ) : R) ^ 4 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 4) *
      (trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) (m + 2) + ((t⁻¹ : Rˣ) : R) ^ 16 *
        (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 6 * trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) (m + 1)) =
      (1 - ((t⁻¹ : Rˣ) : R) ^ 12 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 4) *
      (trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) (m + 1) + ((t⁻¹ : Rˣ) : R) ^ 4 *
        (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 6 * trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) m) := by
    intro m
    have h := trefoilCore_succ_succ (((t⁻¹ : Rˣ) : R) ^ 4) m
    have p1 : (((t⁻¹ : Rˣ) : R) ^ 4) ^ (2 * m + 1) =
        ((t⁻¹ : Rˣ) : R) ^ 4 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 4 := by ring
    have p2 : (((t⁻¹ : Rˣ) : R) ^ 4) ^ (3 * m + 4) =
        ((t⁻¹ : Rˣ) : R) ^ 16 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 6 := by ring
    have p3 : (((t⁻¹ : Rˣ) : R) ^ 4) ^ (2 * m + 3) =
        ((t⁻¹ : Rˣ) : R) ^ 12 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 4 := by ring
    have p4 : (((t⁻¹ : Rˣ) : R) ^ 4) ^ (3 * m + 1) =
        ((t⁻¹ : Rˣ) : R) ^ 4 * (((t⁻¹ : Rˣ) : R) ^ (2 * m)) ^ 6 := by ring
    rw [p1, p2, p3, p4] at h
    exact h
  have hs : ∀ m k : ℕ, trefoilSeq t ((m : ℤ) + (k : ℤ)) = (t : R) ^ 2 *
      (((t⁻¹ : Rˣ) : R) ^ (2 * k) * ((t⁻¹ : Rˣ) : R) ^ (2 * m)) *
        trefoilCore (((t⁻¹ : Rˣ) : R) ^ 4) (m + k) := by
    intro m k
    rw [← Nat.cast_add, trefoilSeq_natCast, e2']
    ring
  have hnat : ∀ m : ℕ,
      ((t : R) ^ 4 * ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 10 - ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 6) *
            trefoilSeq t ((m : ℤ) + 2) -
          ((t : R) ^ 2 * ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 10 + ((t⁻¹ : Rˣ) : R) ^ 18 -
              ((t⁻¹ : Rˣ) : R) ^ 10 * ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 6 -
              ((t⁻¹ : Rˣ) : R) ^ 14 * ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 4) *
            trefoilSeq t ((m : ℤ) + 1) +
          (((t⁻¹ : Rˣ) : R) ^ 16 - ((t⁻¹ : Rˣ) : R) ^ 4 * ((t ^ (2 * (m : ℤ)) : Rˣ) : R) ^ 4) *
            trefoilSeq t (m : ℤ) = 0 := by
    intro m
    have hM : ((t ^ (2 * (m : ℤ)) : Rˣ) : R) = (t : R) ^ (2 * m) := by
      rw [← val_zpow_natCast_eq]
      push_cast
      rfl
    have hAB : (t : R) ^ (2 * m) * ((t⁻¹ : Rˣ) : R) ^ (2 * m) = 1 := by
      rw [← mul_pow, hTw, one_pow]
    have h0 := hs m 0
    have h1 := hs m 1
    have h2 := hs m 2
    rw [Nat.cast_zero, add_zero] at h0
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at h2
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h1
    rw [hM, h0, h1, h2]
    have key := trefoil_aux_pos hTw hAB (hII m)
    linear_combination key
  have hMneg : ∀ k : ℕ, ((t ^ (2 * (-(k : ℤ))) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ (2 * k) := by
    intro k
    rw [← val_zpow_neg_natCast_eq]
    congr 2
    push_cast
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · rcases m with _ | _ | m
    · -- `n = 0`
      simpa using hnat 0
    · -- `n = -1`
      have h4 : (t : R) ^ 4 * ((t⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, hTw, one_pow]
      have hs1 : trefoilSeq t (-((0 + 1 : ℕ) : ℤ) + 2) = trefoilSeq t ((1 : ℕ) : ℤ) := by
        congr 1
      have hs0 : trefoilSeq t (-((0 + 1 : ℕ) : ℤ) + 1) = 0 := by
        rw [show -((0 + 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, trefoilSeq_natCast,
          trefoilCore_zero, mul_zero]
      have hs1' : trefoilSeq t (-((0 + 1 : ℕ) : ℤ)) = -trefoilSeq t ((1 : ℕ) : ℤ) := by
        rw [trefoilSeq_neg]
      rw [hMneg, hs1, hs0, hs1']
      linear_combination (((t⁻¹ : Rˣ) : R) ^ 16 * trefoilSeq t ((1 : ℕ) : ℤ)) * h4
    · -- `n = -(m + 2)`
      have hs2 : trefoilSeq t (-((m + 1 + 1 : ℕ) : ℤ) + 2) = -trefoilSeq t ((m : ℤ) + (0 : ℕ)) := by
        rw [← trefoilSeq_neg]
        exact congrArg _ (by omega)
      have hs1 : trefoilSeq t (-((m + 1 + 1 : ℕ) : ℤ) + 1) = -trefoilSeq t ((m : ℤ) + (1 : ℕ)) := by
        rw [← trefoilSeq_neg]
        exact congrArg _ (by omega)
      have hs0 : trefoilSeq t (-((m + 1 + 1 : ℕ) : ℤ)) = -trefoilSeq t ((m : ℤ) + (2 : ℕ)) := by
        rw [← trefoilSeq_neg]
        exact congrArg _ (by omega)
      rw [hMneg, hs2, hs1, hs0, hs m 0, hs m 1, hs m 2]
      have key := trefoil_aux_neg hTw (hII m)
      linear_combination key

/-- The trefoil sequence written with integer powers of `t`, as in the source. -/
theorem trefoilSeq_eq (t : Rˣ) (n : ℤ) :
    trefoilSeq t n = (n.sign : R) * (((t ^ (2 - 2 * (n.natAbs : ℤ)) : Rˣ) : R) *
      (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : Rˣ) : R)) *
      ∑ k ∈ Finset.range n.natAbs, ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : Rˣ) : R) *
        ∏ i ∈ Finset.range k, (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : Rˣ) : R))) := by
  have hneg : ∀ (a : ℤ) (k : ℕ), a = -(k : ℤ) →
      ((t ^ a : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ k := by
    rintro a k rfl
    exact val_zpow_neg_natCast_eq t k
  rw [trefoilSeq, trefoilCore, trefoilSum]
  congr 1
  have h1 : ((t ^ (2 - 2 * (n.natAbs : ℤ)) : Rˣ) : R) =
      ((t ^ 2 : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) ^ (2 * n.natAbs) := by
    rw [sub_eq_add_neg, zpow_add, Units.val_mul, zpow_ofNat,
      hneg (-(2 * (n.natAbs : ℤ))) (2 * n.natAbs) (by push_cast; ring)]
  have h2 : ∀ j : ℕ, ((t ^ (-4 * (j : ℤ)) : Rˣ) : R) = (((t⁻¹ : Rˣ) : R) ^ 4) ^ j := by
    intro j
    rw [hneg (-4 * (j : ℤ)) (4 * j) (by push_cast; ring), pow_mul]
  have h3 : ∀ k : ℕ, ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : Rˣ) : R) =
      (((t⁻¹ : Rˣ) : R) ^ 4) ^ (n.natAbs * k) := by
    intro k
    rw [hneg (-4 * (n.natAbs : ℤ) * (k : ℤ)) (4 * (n.natAbs * k)) (by push_cast; ring), pow_mul]
  have hG : ∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : Rˣ) : R) =
      ∑ j ∈ Finset.range n.natAbs, (((t⁻¹ : Rˣ) : R) ^ 4) ^ j :=
    Finset.sum_congr rfl fun j _ => h2 j
  have hS : ∑ k ∈ Finset.range n.natAbs, ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : Rˣ) : R) *
        ∏ i ∈ Finset.range k, (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : Rˣ) : R)) =
      ∑ k ∈ Finset.range n.natAbs, trefoilTerm (((t⁻¹ : Rˣ) : R) ^ 4) n.natAbs k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trefoilTerm, h3]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i + 1 ≤ n.natAbs := by
      have := mem_range.mp hi
      have := mem_range.mp hk
      omega
    rw [hneg (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) (4 * (n.natAbs - 1 - i)) (by omega),
      pow_mul]
  rw [h1, hG, hS]
  ring

/-- The action of the second-order operator
`(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` on a function. -/
theorem torusAction_trefoilOp (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t
        ((algebraMap R _ ((t ^ (4 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 10) -
              QuantumTorus.e t detForm (0, 6)) * QuantumTorus.e t detForm (2, 0) -
          (algebraMap R _ ((t ^ (2 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 10) +
              algebraMap R _ ((t ^ (-18 : ℤ) : Rˣ) : R) -
              algebraMap R _ ((t ^ (-10 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 6) -
              algebraMap R _ ((t ^ (-14 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 4)) *
            QuantumTorus.e t detForm (1, 0) +
          (algebraMap R _ ((t ^ (-16 : ℤ) : Rˣ) : R) -
            algebraMap R _ ((t ^ (-4 : ℤ) : Rˣ) : R) * QuantumTorus.e t detForm (0, 4))) f n =
      (((t ^ (4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 - ((t ^ (2 * n) : Rˣ) : R) ^ 6) *
          f (n + 2) -
        (((t ^ (2 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 + ((t ^ (-18 : ℤ) : Rˣ) : R) -
            ((t ^ (-10 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 6 -
            ((t ^ (-14 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) * f (n + 1) +
        (((t ^ (-16 : ℤ) : Rˣ) : R) - ((t ^ (-4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) *
          f n := by
  have e : ∀ (k : ℕ) (a : ℤ), a = 2 * n * (k : ℤ) →
      ((t ^ a : Rˣ) : R) = ((t ^ (2 * n) : Rˣ) : R) ^ k := by
    rintro k a rfl
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  have e10 := e 10 (2 * 10 * n) (by push_cast; ring)
  have e6 := e 6 (2 * 6 * n) (by push_cast; ring)
  have e4 := e 4 (2 * 4 * n) (by push_cast; ring)
  simp only [map_sub, map_add, map_mul, AlgHom.commutes, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, torusAction_e, mul_zero, zero_mul, add_zero, zpow_zero, Units.val_one, one_mul,
    e10, e6, e4]
  ring

/-- The trefoil sequence vanishes at `0`. -/
theorem trefoilSeq_zero (t : Rˣ) : trefoilSeq t 0 = (0 : R) := by
  simp [trefoilSeq]

/-- The trefoil sequence has the value `1` at `1`. -/
theorem trefoilSeq_one (t : Rˣ) : trefoilSeq t 1 = (1 : R) := by
  have h := trefoilSeq_natCast (R := R) t 1
  rw [Nat.cast_one] at h
  rw [h, trefoilCore, trefoilSum, Finset.sum_range_one, Finset.sum_range_one, trefoilTerm_zero,
    pow_zero, mul_one, mul_one, mul_one, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv,
    one_pow]

/-- A second-order recurrence whose extreme coefficients never vanish has no nonzero solution
with two consecutive zeros. -/
theorem eq_zero_of_recurrence [IsDomain R] {a₂ a₁ a₀ d : ℤ → R} (h2 : ∀ n, a₂ n ≠ 0)
    (h0 : ∀ n, a₀ n ≠ 0) (h : ∀ n, a₂ n * d (n + 2) - a₁ n * d (n + 1) + a₀ n * d n = 0)
    (d0 : d 0 = 0) (d1 : d 1 = 0) (n : ℤ) : d n = 0 := by
  have key : ∀ n : ℤ, d n = 0 ∧ d (n + 1) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨d0, by simpa using d1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h3 := h i
      rw [ih.1, ih.2, mul_zero, mul_zero, sub_zero, add_zero] at h3
      have e : (i : ℤ) + 1 + 1 = i + 2 := by ring
      rw [e]
      exact (mul_eq_zero.mp h3).resolve_left (h2 _)
    | pred i ih =>
      have h3 := h (-(i : ℤ) - 1)
      have e1 : -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 := by ring
      have e2 : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by ring
      rw [e1, e2, ih.1, ih.2, mul_zero, mul_zero, sub_zero, zero_add] at h3
      exact ⟨(mul_eq_zero.mp h3).resolve_left (h0 _), by rw [e2]; exact ih.1⟩
  exact (key n).1

/-- The second-order recurrence of the trefoil with the initial values `f 0 = 0` and `f 1 = 1`
determines the trefoil sequence, when `t` is not a root of unity. -/
theorem eq_trefoilSeq_of_recurrence [IsDomain R] (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0)
    {f : ℤ → R}
    (hf : ∀ n : ℤ,
      (((t ^ (4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 - ((t ^ (2 * n) : Rˣ) : R) ^ 6) *
          f (n + 2) -
        (((t ^ (2 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 + ((t ^ (-18 : ℤ) : Rˣ) : R) -
            ((t ^ (-10 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 6 -
            ((t ^ (-14 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) * f (n + 1) +
        (((t ^ (-16 : ℤ) : Rˣ) : R) - ((t ^ (-4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) *
          f n = 0)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : f = trefoilSeq t := by
  funext n
  refine sub_eq_zero.mp (eq_zero_of_recurrence (d := fun n => f n - trefoilSeq t n)
    (a₂ := fun n => ((t ^ (4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 -
      ((t ^ (2 * n) : Rˣ) : R) ^ 6)
    (a₁ := fun n => ((t ^ (2 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 10 +
      ((t ^ (-18 : ℤ) : Rˣ) : R) - ((t ^ (-10 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 6 -
      ((t ^ (-14 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4)
    (a₀ := fun n => ((t ^ (-16 : ℤ) : Rˣ) : R) -
      ((t ^ (-4 : ℤ) : Rˣ) : R) * ((t ^ (2 * n) : Rˣ) : R) ^ 4) ?_ ?_ ?_ ?_ ?_ n)
  · intro m h
    have h3 : t ^ (4 : ℤ) * (t ^ (2 * m)) ^ 10 = (t ^ (2 * m)) ^ 6 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact sub_eq_zero.mp h
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add] at h3
    have h4 := ht _ (by rw [zpow_sub, h3, mul_inv_cancel] :
      t ^ ((4 + 2 * m * ((10 : ℕ) : ℤ)) - 2 * m * ((6 : ℕ) : ℤ)) = 1)
    push_cast at h4
    omega
  · intro m h
    have h3 : t ^ (-16 : ℤ) = t ^ (-4 : ℤ) * (t ^ (2 * m)) ^ 4 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val]
      exact sub_eq_zero.mp h
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add] at h3
    have h4 := ht _ (by rw [zpow_sub, h3, mul_inv_cancel] :
      t ^ ((-16 : ℤ) - (-4 + 2 * m * ((4 : ℕ) : ℤ))) = 1)
    push_cast at h4
    omega
  · intro m
    have h3 := trefoilSeq_recurrence (R := R) t m
    have h4 := hf m
    linear_combination h4 - h3
  · rw [h0, trefoilSeq_zero, sub_zero]
  · rw [h1, trefoilSeq_one, sub_self]

end Trefoil

/-! ### The recurrence polynomial of the trefoil sequence -/

section TrefoilPoly

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- The second-order operator
`(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` of the right-handed
trefoil, as a polynomial in `L` over `R[M]`. -/
noncomputable def trefoilPoly (t : Rˣ) : R[X][X] :=
  C (C ((t ^ (4 : ℤ) : Rˣ) : R) * X ^ 10 - X ^ 6) * X ^ 2 -
    C (C ((t ^ (2 : ℤ) : Rˣ) : R) * X ^ 10 + C ((t ^ (-18 : ℤ) : Rˣ) : R) -
      C ((t ^ (-10 : ℤ) : Rˣ) : R) * X ^ 6 - C ((t ^ (-14 : ℤ) : Rˣ) : R) * X ^ 4) * X +
    C (C ((t ^ (-16 : ℤ) : Rˣ) : R) - C ((t ^ (-4 : ℤ) : Rˣ) : R) * X ^ 4)

/-- The constant coefficient of `trefoilPoly t` is `t⁻¹⁶ - t⁻⁴ M⁴`. -/
theorem trefoilPoly_coeff_zero (t : Rˣ) :
    (trefoilPoly t).coeff 0 =
      C ((t ^ (-16 : ℤ) : Rˣ) : R) - C ((t ^ (-4 : ℤ) : Rˣ) : R) * X ^ 4 := by
  rw [trefoilPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_zero, coeff_C_zero,
    coeff_X_pow, if_neg (by norm_num), mul_zero, mul_zero, sub_zero, zero_add]

/-- The coefficient of `L` in `trefoilPoly t`. -/
theorem trefoilPoly_coeff_one (t : Rˣ) :
    (trefoilPoly t).coeff 1 =
      -(C ((t ^ (2 : ℤ) : Rˣ) : R) * X ^ 10 + C ((t ^ (-18 : ℤ) : Rˣ) : R) -
        C ((t ^ (-10 : ℤ) : Rˣ) : R) * X ^ 6 - C ((t ^ (-14 : ℤ) : Rˣ) : R) * X ^ 4) := by
  rw [trefoilPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_one, coeff_X_pow,
    if_neg (by norm_num), coeff_C_of_ne_zero one_ne_zero, mul_zero, mul_one, zero_sub, add_zero]

/-- The coefficient of `L²` in `trefoilPoly t` is `t⁴ M¹⁰ - M⁶`. -/
theorem trefoilPoly_coeff_two (t : Rˣ) :
    (trefoilPoly t).coeff 2 = C ((t ^ (4 : ℤ) : Rˣ) : R) * X ^ 10 - X ^ 6 := by
  rw [trefoilPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, if_pos rfl,
    coeff_X_of_ne_one (by norm_num), coeff_C_of_ne_zero two_ne_zero, mul_one, mul_zero, sub_zero,
    add_zero]

/-- `trefoilPoly t` has degree at most `2` in `L`. -/
theorem natDegree_trefoilPoly_le (t : Rˣ) : (trefoilPoly t).natDegree ≤ 2 := by
  rw [trefoilPoly]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans one_le_two)
  · rw [natDegree_C]
    exact Nat.zero_le 2

/-- The trefoil sequence satisfies the recurrence given by `trefoilPoly t`. -/
theorem polyOp_trefoilPoly_mem (t : Rˣ) :
    polyOp t (trefoilPoly t) ∈ recurrenceIdeal t (trefoilSeq t) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_polyOp_range t _ _ n 3
      (lt_of_le_of_lt (natDegree_trefoilPoly_le t) (by norm_num)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, trefoilPoly_coeff_zero,
    trefoilPoly_coeff_one, trefoilPoly_coeff_two]
  simp only [eval_neg, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_zero,
    add_zero, Nat.cast_one, Nat.cast_ofNat, Pi.zero_apply]
  linear_combination trefoilSeq_recurrence t n

/-- The constant coefficient of `trefoilPoly t` does not vanish. -/
theorem trefoilPoly_coeff_zero_ne_zero [Nontrivial R] (t : Rˣ) : (trefoilPoly t).coeff 0 ≠ 0 := by
  intro h
  rw [trefoilPoly_coeff_zero] at h
  have h1 := congrArg (fun p : R[X] => p.coeff 0) h
  simp only [coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
  norm_num at h1
  rw [← Units.val_pow_eq_pow_val] at h1
  exact Units.ne_zero _ h1

/-- `trefoilPoly t` has degree `2` in `L`. -/
theorem natDegree_trefoilPoly [Nontrivial R] (t : Rˣ) : (trefoilPoly t).natDegree = 2 := by
  refine le_antisymm (natDegree_trefoilPoly_le t) (le_natDegree_of_ne_zero ?_)
  intro h
  rw [trefoilPoly_coeff_two] at h
  have h1 := congrArg (fun p : R[X] => p.coeff 6) h
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
  norm_num at h1

/-- If `t⁸ ≠ 1` in a domain, the coefficients of `trefoilPoly t` have no common divisor other
than units. -/
theorem trefoilPoly_isPrimitive [IsDomain R] (t : Rˣ) (ht : t ^ 8 ≠ 1) :
    (trefoilPoly t).IsPrimitive := by
  intro r hr
  have h2 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 2
  have h0 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
  have e4 : ((t ^ (4 : ℤ) : Rˣ) : R) = (t : R) ^ 4 := val_zpow_natCast_eq t 4
  have e16 : ((t ^ (-16 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 16 := val_zpow_neg_natCast_eq t 16
  have e4' : ((t ^ (-4 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 4 := val_zpow_neg_natCast_eq t 4
  rw [trefoilPoly_coeff_two, e4] at h2
  rw [trefoilPoly_coeff_zero, e16, e4'] at h0
  have hTw : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have hTw4 : (t : R) ^ 4 * ((t⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, hTw, one_pow]
  have hTw16 : (t : R) ^ 16 * ((t⁻¹ : Rˣ) : R) ^ 16 = 1 := by rw [← mul_pow, hTw, one_pow]
  -- the constant coefficient is `t⁻¹⁶ (1 - t¹² M⁴)`
  have h0' : r ∣ 1 - C ((t : R) ^ 12) * X ^ 4 := by
    have h := h0.mul_left (C ((t : R) ^ 16))
    have e : C ((t : R) ^ 16) * (C (((t⁻¹ : Rˣ) : R) ^ 16) - C (((t⁻¹ : Rˣ) : R) ^ 4) * X ^ 4) =
        1 - C ((t : R) ^ 12) * X ^ 4 := by
      have h16 := congrArg (C : R → R[X]) hTw16
      have h4 := congrArg (C : R → R[X]) hTw4
      simp only [C_mul, C_pow, C_1] at h16 h4 ⊢
      linear_combination h16 - (C (t : R) ^ 12 * X ^ 4) * h4
    rwa [e] at h
  -- a combination of the two coefficients is the nonzero constant `1 - t⁸`
  have hcomb : r ∣ C (1 - (t : R) ^ 8) := by
    have h := dvd_add (h2.mul_left (C ((t : R) ^ 32) * X ^ 2))
      (h0'.mul_left (((C ((t : R) ^ 12) * X ^ 4) ^ 2 + C ((t : R) ^ 12) * X ^ 4 + 1) -
        C ((t : R) ^ 8) * (C ((t : R) ^ 12) * X ^ 4 + 1)))
    have e : C ((t : R) ^ 32) * X ^ 2 * (C ((t : R) ^ 4) * X ^ 10 - X ^ 6) +
        (((C ((t : R) ^ 12) * X ^ 4) ^ 2 + C ((t : R) ^ 12) * X ^ 4 + 1) -
          C ((t : R) ^ 8) * (C ((t : R) ^ 12) * X ^ 4 + 1)) * (1 - C ((t : R) ^ 12) * X ^ 4) =
        C (1 - (t : R) ^ 8) := by
      simp only [C_sub, C_pow, C_1]
      ring
    rwa [e] at h
  have hne : 1 - (t : R) ^ 8 ≠ 0 := by
    intro h
    apply ht
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (sub_eq_zero.mp h).symm
  have hdeg : r.natDegree = 0 := by
    have := Polynomial.natDegree_le_of_dvd hcomb (C_ne_zero.mpr hne)
    rw [natDegree_C] at this
    omega
  obtain ⟨a, rfl⟩ : ∃ a : R, r = C a := ⟨r.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  -- the constant `a` divides the coefficient `-1` of `M⁶` in `t⁴ M¹⁰ - M⁶`
  have h6 := (Polynomial.C_dvd_iff_dvd_coeff a _).mp h2 6
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow] at h6
  norm_num at h6
  exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one h6)

/-- The polynomial of the right-handed trefoil at the classical limit: if `φ t` is a square root
of `1`, for instance `-1`, the coefficients of `trefoilPoly t` specialise to those of
`(M⁴ - 1) (L - 1) (L M⁶ + 1)`. -/
theorem trefoilPoly_map {S : Type*} [CommRing S] (t : Rˣ) (φ : R →+* S)
    (h : φ t * φ t = 1) :
    (trefoilPoly t).map (mapRingHom φ) =
      C (X ^ 4 - 1) * (X - 1) * (C (X ^ 6) * X + 1) := by
  have hu : Units.map (φ : R →* S) t * Units.map (φ : R →* S) t = 1 := Units.ext h
  have hk : ∀ k : ℤ, φ ((t ^ (2 * k) : Rˣ) : R) = 1 := by
    intro k
    have h1 : φ ((t ^ (2 * k) : Rˣ) : R) = ((Units.map (φ : R →* S) t ^ (2 * k) : Sˣ) : S) := by
      rw [← map_zpow]
      rfl
    rw [h1, zpow_mul, zpow_two, hu, one_zpow, Units.val_one]
  have h4 : φ ((t ^ (4 : ℤ) : Rˣ) : R) = 1 := hk 2
  have h2 : φ ((t ^ (2 : ℤ) : Rˣ) : R) = 1 := hk 1
  have h18 : φ ((t ^ (-18 : ℤ) : Rˣ) : R) = 1 := by
    rw [show (-18 : ℤ) = 2 * (-9) by norm_num]
    exact hk (-9)
  have h10 : φ ((t ^ (-10 : ℤ) : Rˣ) : R) = 1 := by
    rw [show (-10 : ℤ) = 2 * (-5) by norm_num]
    exact hk (-5)
  have h14 : φ ((t ^ (-14 : ℤ) : Rˣ) : R) = 1 := by
    rw [show (-14 : ℤ) = 2 * (-7) by norm_num]
    exact hk (-7)
  have h16 : φ ((t ^ (-16 : ℤ) : Rˣ) : R) = 1 := by
    rw [show (-16 : ℤ) = 2 * (-8) by norm_num]
    exact hk (-8)
  have h4' : φ ((t ^ (-4 : ℤ) : Rˣ) : R) = 1 := by
    rw [show (-4 : ℤ) = 2 * (-2) by norm_num]
    exact hk (-2)
  simp only [trefoilPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, h4, h2,
    h18, h10, h14, h16, h4', C_1, one_mul]
  simp only [map_sub, map_add, map_pow, map_one]
  ring

end TrefoilPoly

section TrefoilDegree

open Polynomial Finset LaurentPolynomial

/-- The trefoil sums commute with ring homomorphisms. -/
theorem map_trefoilCore {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (n : ℕ) :
    φ (trefoilCore x n) = trefoilCore (φ x) n := by
  simp only [trefoilCore, trefoilSum, trefoilTerm, map_mul, map_sum, map_prod, map_pow, map_sub,
    map_one]

/-- The trefoil sum at `n = 1` is `1`. -/
theorem trefoilCore_one {R : Type*} [CommRing R] (x : R) : trefoilCore x 1 = 1 := by
  simp [trefoilCore, trefoilSum, trefoilTerm]

variable {K : Type*} [CommRing K]

/-- The degree of the trefoil sums in the variable grows quadratically: the sum of index `n + 1`
at `X ^ 4` is a nonzero polynomial of degree at least `4 n²`. -/
theorem natDegree_trefoilCore_ge [IsDomain K] (n : ℕ) :
    trefoilCore (X ^ 4 : K[X]) (n + 1) ≠ 0 ∧
      4 * n ^ 2 ≤ (trefoilCore (X ^ 4 : K[X]) (n + 1)).natDegree := by
  induction n with
  | zero =>
    rw [trefoilCore_one]
    exact ⟨one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨hne, hdeg⟩ := ih
    have h := trefoilCore_succ (X ^ 4 : K[X]) (n + 1)
    have hG : (∑ j ∈ range (2 * (n + 1) + 1), (X ^ 4 : K[X]) ^ j).natDegree ≤ 8 * n + 8 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      rw [← pow_mul, natDegree_X_pow]
      have := mem_range.mp hj
      omega
    have hX : ((X ^ 4 : K[X]) ^ (3 * (n + 1) + 1) * trefoilCore (X ^ 4 : K[X]) (n + 1)).natDegree =
        (trefoilCore (X ^ 4 : K[X]) (n + 1)).natDegree + 4 * (3 * (n + 1) + 1) := by
      rw [← pow_mul, natDegree_X_pow_mul _ hne]
    have e : trefoilCore (X ^ 4 : K[X]) (n + 1 + 1) =
        ∑ j ∈ range (2 * (n + 1) + 1), (X ^ 4 : K[X]) ^ j -
          (X ^ 4 : K[X]) ^ (3 * (n + 1) + 1) * trefoilCore (X ^ 4 : K[X]) (n + 1) := by
      rw [← h]
      ring
    have hlt : (∑ j ∈ range (2 * (n + 1) + 1), (X ^ 4 : K[X]) ^ j).natDegree <
        ((X ^ 4 : K[X]) ^ (3 * (n + 1) + 1) * trefoilCore (X ^ 4 : K[X]) (n + 1)).natDegree := by
      rw [hX]
      omega
    have hdeg' : (trefoilCore (X ^ 4 : K[X]) (n + 1 + 1)).natDegree =
        (trefoilCore (X ^ 4 : K[X]) (n + 1)).natDegree + 4 * (3 * (n + 1) + 1) := by
      rw [e, natDegree_sub_eq_right_of_natDegree_lt hlt, hX]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, natDegree_zero] at hdeg'
      omega
    · rw [hdeg']
      nlinarith

/-- Polynomials as Laurent polynomials in the inverse variable: `X ↦ T⁻¹`. -/
noncomputable def invLaurent : K[X] →+* K[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := K)).toAlgHom.toRingHom.comp Polynomial.toLaurent

theorem invLaurent_apply (p : K[X]) : invLaurent p = LaurentPolynomial.invert (toLaurent p) :=
  rfl

theorem invLaurent_injective : Function.Injective (invLaurent (K := K)) :=
  (LaurentPolynomial.invert (R := K)).injective.comp Polynomial.toLaurent_injective

theorem invLaurent_X_pow (m : ℕ) : invLaurent (X ^ m : K[X]) = T (-(m : ℤ)) := by
  rw [invLaurent_apply, map_pow, Polynomial.toLaurent_X, T_pow, mul_one, invert_T]

/-- Every Laurent polynomial becomes a polynomial in `T⁻¹` after multiplication by a power of
`T⁻¹`. -/
theorem exists_invLaurent (r : K[T;T⁻¹]) :
    ∃ (N : ℕ) (p : K[X]), invLaurent p = T (-(N : ℤ)) * r := by
  obtain ⟨N, p, hp⟩ := (LaurentPolynomial.invert r).exists_T_pow
  refine ⟨N, p, ?_⟩
  rw [invLaurent_apply, hp, map_mul, invert_T, mul_comm]
  congr 1
  exact involutive_invert r

/-- A polynomial in `M` over the Laurent polynomials has coefficients polynomial in `T⁻¹` after
multiplication by a large power of `T⁻¹`. -/
theorem exists_map_invLaurent (γ : K[T;T⁻¹][X]) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Γ : K[X][X], Γ.map invLaurent = Polynomial.C (T (-(N : ℤ))) * γ := by
  have key : ∃ (N₀ : ℕ) (Γ : K[X][X]),
      Γ.map invLaurent = Polynomial.C (T (-(N₀ : ℤ))) * γ := by
    induction γ using Polynomial.induction_on with
    | C a =>
      obtain ⟨N, p, hp⟩ := exists_invLaurent a
      exact ⟨N, Polynomial.C p, by rw [Polynomial.map_C, hp, Polynomial.C_mul]⟩
    | add p q hp hq =>
      obtain ⟨N₁, Γ₁, h₁⟩ := hp
      obtain ⟨N₂, Γ₂, h₂⟩ := hq
      refine ⟨N₁ + N₂, Polynomial.C (X ^ N₂) * Γ₁ + Polynomial.C (X ^ N₁) * Γ₂, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, h₁, h₂, invLaurent_X_pow, invLaurent_X_pow, Nat.cast_add, neg_add, T_add,
        Polynomial.C_mul]
      ring
    | monomial n a ih =>
      obtain ⟨N, Γ, h⟩ := ih
      refine ⟨N, Γ * X, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_X, h, pow_succ]
      ring
  obtain ⟨N₀, Γ, h⟩ := key
  refine ⟨N₀, fun N hN => ⟨Polynomial.C (X ^ (N - N₀)) * Γ, ?_⟩⟩
  rw [Polynomial.map_mul, Polynomial.map_C, h, invLaurent_X_pow, ← mul_assoc, ← Polynomial.C_mul,
    ← T_add]
  congr 3
  omega

/-- The value at `T ^ (2 * n)` of a polynomial in `M` of degree at most `D` whose coefficients
are polynomials in `T⁻¹`, multiplied by `T ^ (-(2 * n * D))`, as a polynomial in `T⁻¹`. -/
noncomputable def evalInv (Γ : K[X][X]) (D n : ℕ) : K[X] :=
  ∑ k ∈ range (D + 1), Γ.coeff k * X ^ (2 * n * (D - k))

theorem invLaurent_evalInv (Γ : K[X][X]) {D : ℕ} (hD : Γ.natDegree ≤ D) (n : ℕ) :
    invLaurent (evalInv Γ D n) =
      T (-(2 * (n : ℤ) * D)) * (Γ.map invLaurent).eval (T (2 * (n : ℤ))) := by
  have hdeg : (Γ.map invLaurent).natDegree < D + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_of_le hD)
  rw [evalInv, map_sum, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [map_mul, invLaurent_X_pow, Polynomial.coeff_map, T_pow, mul_left_comm, ← T_add]
  congr 2
  push_cast [Nat.cast_sub hk']
  ring

theorem natDegree_evalInv_le (Γ : K[X][X]) (D n : ℕ) :
    (evalInv Γ D n).natDegree ≤
      (∑ k ∈ range (D + 1), (Γ.coeff k).natDegree) + 2 * n * D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := Finset.single_le_sum (f := fun k => (Γ.coeff k).natDegree)
    (fun _ _ => Nat.zero_le _) hk
  have h2 : 2 * n * (D - k) ≤ 2 * n * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact add_le_add h1 ((natDegree_X_pow_le _).trans h2)

/-- The geometric sums in `X ^ 4` do not vanish. -/
theorem geom_sum_X_pow_four_ne_zero [Nontrivial K] (m : ℕ) :
    (∑ j ∈ range (m + 1), (X ^ 4 : K[X]) ^ j) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 0) h
  rw [Finset.sum_range_succ', eval_add, eval_finsetSum] at h1
  simp at h1

/-- No operator of order at most one annihilates the trefoil sequence over the Laurent
polynomials: if `γ₀(t ^ (2 * n)) J(n) + γ₁(t ^ (2 * n)) J(n + 1) = 0` for all natural numbers
`n`, then `γ₀ = γ₁ = 0`. The degree of `J(n)` in `T⁻¹` grows like `6 n²`, while the
inhomogeneous first-order recurrence of the sequence allows only linear growth for a solution of
such an equation. -/
theorem eq_zero_of_trefoil_firstOrder [IsDomain K] (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1)
    (γ₀ γ₁ : K[T;T⁻¹][X])
    (h : ∀ n : ℕ, γ₀.eval ((t ^ (2 * (n : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * trefoilSeq t (n : ℤ) +
      γ₁.eval ((t ^ (2 * (n : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * trefoilSeq t ((n : ℤ) + 1) = 0) :
    γ₀ = 0 ∧ γ₁ = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_map_invLaurent γ₀
  obtain ⟨N₁, hN₁⟩ := exists_map_invLaurent γ₁
  obtain ⟨Γ₀, hΓ₀⟩ := hN₀ (N₀ + N₁) (Nat.le_add_right _ _)
  obtain ⟨Γ₁, hΓ₁⟩ := hN₁ (N₀ + N₁) (Nat.le_add_left _ _)
  have hD₀ : Γ₀.natDegree ≤ max Γ₀.natDegree Γ₁.natDegree := le_max_left _ _
  have hD₁ : Γ₁.natDegree ≤ max Γ₀.natDegree Γ₁.natDegree := le_max_right _ _
  generalize max Γ₀.natDegree Γ₁.natDegree = D at hD₀ hD₁
  generalize hB : (∑ k ∈ range (D + 1), (Γ₁.coeff k).natDegree) = B
  -- the sequence in terms of polynomials in `T⁻¹`
  have hy : ((t⁻¹ : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T (-1) := by
    have := laurent_val_zpow t ht (-1)
    rwa [zpow_neg_one] at this
  have ht2 : ((t ^ 2 : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T 2 := by
    have := laurent_val_zpow t ht 2
    rwa [zpow_ofNat] at this
  have hseq : ∀ k : ℕ, trefoilSeq t (k : ℤ) =
      T 2 * invLaurent (X ^ (2 * k) * trefoilCore (X ^ 4 : K[X]) k) := by
    intro k
    rw [trefoilSeq_natCast, map_mul, map_trefoilCore, invLaurent_X_pow, invLaurent_X_pow, ht2, hy,
      T_pow, T_pow, mul_assoc, mul_neg_one, mul_neg_one]
  -- for large `n` both values vanish
  have key : ∀ m : ℕ, B + 2 * D + 10 ≤ m →
      evalInv Γ₀ D (m + 1) = 0 ∧ evalInv Γ₁ D (m + 1) = 0 := by
    intro m hm
    obtain ⟨hc, hcdeg⟩ := natDegree_trefoilCore_ge (K := K) m
    have hE : evalInv Γ₀ D (m + 1) * (X ^ (2 * (m + 1)) * trefoilCore (X ^ 4 : K[X]) (m + 1)) +
        evalInv Γ₁ D (m + 1) *
          (X ^ (2 * (m + 1 + 1)) * trefoilCore (X ^ 4 : K[X]) (m + 1 + 1)) = 0 := by
      apply invLaurent_injective
      have h' := h (m + 1)
      have e1 : (((m + 1 : ℕ) : ℤ) + 1) = ((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, hseq (m + 1), hseq (m + 1 + 1), laurent_val_zpow t ht] at h'
      rw [map_zero, map_add, map_mul invLaurent (evalInv Γ₀ D (m + 1)),
        map_mul invLaurent (evalInv Γ₁ D (m + 1)), invLaurent_evalInv Γ₀ hD₀,
        invLaurent_evalInv Γ₁ hD₁, hΓ₀, hΓ₁, eval_mul, eval_mul, eval_C]
      have hT2 : (T (-2) : K[T;T⁻¹]) * T 2 = 1 := by
        rw [← T_add]
        exact T_zero
      linear_combination (T (-(2 * ((m + 1 : ℕ) : ℤ) * D)) * T (-((N₀ + N₁ : ℕ) : ℤ)) * T (-2)) * h'
        - (T (-(2 * ((m + 1 : ℕ) : ℤ) * D)) * T (-((N₀ + N₁ : ℕ) : ℤ)) *
          (eval (T (2 * ((m + 1 : ℕ) : ℤ))) γ₀ *
              invLaurent (X ^ (2 * (m + 1)) * trefoilCore (X ^ 4 : K[X]) (m + 1)) +
            eval (T (2 * ((m + 1 : ℕ) : ℤ))) γ₁ *
              invLaurent (X ^ (2 * (m + 1 + 1)) * trefoilCore (X ^ 4 : K[X]) (m + 1 + 1)))) * hT2
    have hsucc := trefoilCore_succ (X ^ 4 : K[X]) (m + 1)
    set E₀ := evalInv Γ₀ D (m + 1)
    set E₁ := evalInv Γ₁ D (m + 1)
    set c := trefoilCore (X ^ 4 : K[X]) (m + 1)
    set G := ∑ j ∈ range (2 * (m + 1) + 1), (X ^ 4 : K[X]) ^ j
    have hG0 : G ≠ 0 := geom_sum_X_pow_four_ne_zero (2 * (m + 1))
    have hGdeg : G.natDegree ≤ 8 * m + 8 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      rw [← pow_mul, natDegree_X_pow]
      have := mem_range.mp hj
      omega
    have hX : (X ^ (2 * (m + 1)) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hQ : (E₀ - X ^ (12 * m + 18) * E₁) * c = -(E₁ * (X ^ 2 * G)) := by
      apply mul_left_cancel₀ hX
      linear_combination hE - (X ^ (2 * (m + 1)) * E₁ * X ^ 2) * hsucc
    have hE₁deg : E₁.natDegree ≤ B + 2 * (m + 1) * D := by
      rw [← hB]
      exact natDegree_evalInv_le Γ₁ D (m + 1)
    by_cases hQ0 : E₀ - X ^ (12 * m + 18) * E₁ = 0
    · rw [hQ0, zero_mul, eq_comm, neg_eq_zero, mul_eq_zero] at hQ
      have hE₁ : E₁ = 0 := hQ.resolve_right (mul_ne_zero (pow_ne_zero _ X_ne_zero) hG0)
      rw [hE₁, mul_zero, sub_zero] at hQ0
      exact ⟨hQ0, hE₁⟩
    · exfalso
      have h1 : ((E₀ - X ^ (12 * m + 18) * E₁) * c).natDegree =
          (E₀ - X ^ (12 * m + 18) * E₁).natDegree + c.natDegree := natDegree_mul hQ0 hc
      have h2 : (-(E₁ * (X ^ 2 * G))).natDegree ≤ B + 2 * (m + 1) * D + (2 + (8 * m + 8)) := by
        rw [natDegree_neg]
        refine natDegree_mul_le.trans (add_le_add hE₁deg ?_)
        exact natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le 2) hGdeg)
      rw [hQ] at h1
      nlinarith
  -- hence the polynomials have infinitely many roots
  have hfin : ∀ (γ : K[T;T⁻¹][X]) (Γ : K[X][X]), Γ.natDegree ≤ D →
      Γ.map invLaurent = Polynomial.C (T (-((N₀ + N₁ : ℕ) : ℤ))) * γ →
      (∀ m : ℕ, B + 2 * D + 10 ≤ m → evalInv Γ D (m + 1) = 0) → γ = 0 := by
    intro γ Γ hΓD hΓ hzero
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (T (2 * ((k + (B + 2 * D + 10) + 1 : ℕ) : ℤ)) : K[T;T⁻¹])) ?_ ?_
    · intro a b hab
      have h1 : t ^ (2 * ((a + (B + 2 * D + 10) + 1 : ℕ) : ℤ)) =
          t ^ (2 * ((b + (B + 2 * D + 10) + 1 : ℕ) : ℤ)) :=
        Units.ext (by rw [laurent_val_zpow t ht, laurent_val_zpow t ht]; exact hab)
      have h2 : t ^ (2 * ((a + (B + 2 * D + 10) + 1 : ℕ) : ℤ) -
          2 * ((b + (B + 2 * D + 10) + 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_sub, h1, mul_inv_cancel]
      have h3 := laurent_zpow_eq_one t ht h2
      push_cast at h3
      omega
    · intro k
      have h0 := hzero (k + (B + 2 * D + 10)) (Nat.le_add_left _ _)
      have h1 := invLaurent_evalInv Γ hΓD (k + (B + 2 * D + 10) + 1)
      rw [h0, map_zero, hΓ, eval_mul, eval_C] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left (isUnit_T _).ne_zero
      exact (mul_eq_zero.mp h2).resolve_left (isUnit_T _).ne_zero
  exact ⟨hfin γ₀ Γ₀ hD₀ hΓ₀ fun m hm => (key m hm).1,
    hfin γ₁ Γ₁ hD₁ hΓ₁ fun m hm => (key m hm).2⟩

/-- Over the Laurent polynomials no nonzero operator of order less than two annihilates the
trefoil sequence. -/
theorem polyOp_notMem_of_natDegree_lt_trefoil [IsDomain K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (γ : K[T;T⁻¹][X][X]) (hγ : γ ≠ 0)
    (hdeg : γ.natDegree < (trefoilPoly t).natDegree) :
    polyOp t γ ∉ recurrenceIdeal t (trefoilSeq t) := by
  rw [natDegree_trefoilPoly] at hdeg
  intro hmem
  rw [mem_recurrenceIdeal] at hmem
  apply hγ
  have h := eq_zero_of_trefoil_firstOrder t ht (γ.coeff 0) (γ.coeff 1) fun n => by
    have h1 := congrFun hmem (n : ℤ)
    rw [torusAction_polyOp_range t γ _ _ 2 hdeg, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa only [Nat.cast_zero, add_zero, Nat.cast_one, Pi.zero_apply] using h1
  ext1 j
  rw [Polynomial.coeff_zero]
  rcases j with _ | _ | j
  · exact h.1
  · exact h.2
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Over the Laurent polynomials `trefoilPoly t` generates the extension of the recurrence ideal
of the trefoil sequence to the localised torus. -/
theorem span_trefoilPoly [IsDomain K] (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    Ideal.span {LocalizedTorus.ofPolynomial t (trefoilPoly t)} =
      Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t (trefoilSeq t)) :=
  span_ofPolynomial_eq_map t _ (polyOp_trefoilPoly_mem t) (trefoilPoly_coeff_zero_ne_zero t)
    (polyOp_notMem_of_natDegree_lt_trefoil t ht)

end TrefoilDegree

/-! ### Common divisors under a change of the ground ring -/

section Coprime

open Polynomial

/-- The elements of `S` have no common divisor other than units. -/
def IsCoprimeSet {A : Type*} [Monoid A] (S : Set A) : Prop :=
  ∀ e : A, (∀ x ∈ S, e ∣ x) → IsUnit e

/-- The map `φ` sends sets without common divisors to sets without common divisors. -/
def PreservesCoprime {A B : Type*} [Monoid A] [Monoid B] (φ : A → B) : Prop :=
  ∀ S : Set A, IsCoprimeSet S → IsCoprimeSet (φ '' S)

/-- A polynomial is primitive exactly when its coefficients have no common divisor other than
units. -/
theorem isPrimitive_iff_isCoprimeSet {A : Type*} [CommSemiring A] (p : A[X]) :
    p.IsPrimitive ↔ IsCoprimeSet (Set.range p.coeff) := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  refine forall_congr' fun e => ?_
  rw [C_dvd_iff_dvd_coeff, Set.forall_mem_range]

/-- A set without common divisors in a nontrivial ring has a nonzero element. -/
theorem IsCoprimeSet.exists_ne_zero {A : Type*} [MonoidWithZero A] [Nontrivial A] {S : Set A}
    (hS : IsCoprimeSet S) : ∃ x ∈ S, x ≠ 0 := by
  by_contra h
  push Not at h
  exact not_isUnit_zero (hS 0 fun x hx => by rw [h x hx])

/-- An injective homomorphism into a field preserves the absence of common divisors. -/
theorem preservesCoprime_of_field {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
    (φ : A →+* K) (hφ : Function.Injective φ) : PreservesCoprime φ := by
  rintro S hS d hd
  obtain ⟨x, hx, hx0⟩ := hS.exists_ne_zero
  have h1 : d ∣ φ x := hd _ ⟨x, hx, rfl⟩
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, zero_dvd_iff] at h1
  exact hx0 (hφ (h1.trans (map_zero φ).symm))

/-- If `a` is not divisible by the prime `p` and divides `b * p ^ n`, then `a` divides `b`. -/
theorem dvd_of_dvd_mul_prime_pow {A : Type*} [CommRing A] [IsDomain A] {p a b : A}
    (hp : Prime p) (ha : ¬ p ∣ a) : ∀ n : ℕ, a ∣ b * p ^ n → a ∣ b
  | 0, h => by simpa using h
  | n + 1, h => by
    obtain ⟨c, hc⟩ := h
    have h1 : p ∣ a * c := ⟨b * p ^ n, by rw [← hc]; ring⟩
    obtain ⟨c', rfl⟩ := (hp.dvd_or_dvd h1).resolve_left ha
    refine dvd_of_dvd_mul_prime_pow hp ha n ⟨c', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination hc

/-- Over a domain with greatest common divisors, polynomials without a common divisor generate
an ideal that contains a nonzero constant. -/
theorem exists_C_mem_span_of_isCoprimeSet {A : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    {S : Set A[X]} (hS : IsCoprimeSet S) : ∃ a : A, a ≠ 0 ∧ C a ∈ Ideal.span S := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid A) := inferInstance
  have hinj : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hι : Function.Injective (mapRingHom (algebraMap A (FractionRing A))) :=
    map_injective _ hinj
  have hnorm : ∀ r : (FractionRing A)[X], ∃ b : A, b ≠ 0 ∧
      (IsLocalization.integerNormalization (nonZeroDivisors A) r).map
        (algebraMap A (FractionRing A)) = C (algebraMap A (FractionRing A) b) * r := by
    intro r
    obtain ⟨b, hbmem, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) r
    exact ⟨b, nonZeroDivisors.ne_zero hbmem, by rw [hb, ← smul_eq_C_mul, algebraMap_smul]⟩
  -- up to a nonzero constant, the span of the image is the image of the span
  have key : ∀ y ∈ Ideal.span (mapRingHom (algebraMap A (FractionRing A)) '' S),
      ∃ a : A, a ≠ 0 ∧ ∃ z ∈ Ideal.span S,
        mapRingHom (algebraMap A (FractionRing A)) z = C (algebraMap A (FractionRing A) a) * y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨1, one_ne_zero, x, Ideal.subset_span hx, by rw [map_one, C_1, one_mul]⟩
    | zero => exact ⟨1, one_ne_zero, 0, Ideal.zero_mem _, by rw [map_zero, mul_zero]⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, ha₁, z₁, hz₁, e₁⟩ := h₁
      obtain ⟨a₂, ha₂, z₂, hz₂, e₂⟩ := h₂
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, C a₂ * z₁ + C a₁ * z₂,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz₁) (Ideal.mul_mem_left _ _ hz₂), ?_⟩
      rw [map_add, map_mul, map_mul, e₁, e₂, coe_mapRingHom, map_C, map_C, map_mul, C_mul]
      ring
    | smul r y _ h =>
      obtain ⟨a, ha, z, hz, e⟩ := h
      obtain ⟨b, hb0, hb⟩ := hnorm r
      refine ⟨b * a, mul_ne_zero hb0 ha,
        IsLocalization.integerNormalization (nonZeroDivisors A) r * z,
        Ideal.mul_mem_left _ _ hz, ?_⟩
      rw [map_mul, e, coe_mapRingHom, hb, map_mul, C_mul, smul_eq_mul]
      ring
  -- the span of the image is the unit ideal
  have htop : (1 : (FractionRing A)[X]) ∈
      Ideal.span (mapRingHom (algebraMap A (FractionRing A)) '' S) := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal
      (Ideal.span (mapRingHom (algebraMap A (FractionRing A)) '' S))).principal
    have hg' : Ideal.span (mapRingHom (algebraMap A (FractionRing A)) '' S) = Ideal.span {g} := hg
    have hg_dvd : ∀ x ∈ S, g ∣ x.map (algebraMap A (FractionRing A)) := fun x hx =>
      Ideal.mem_span_singleton.mp (hg' ▸ Ideal.subset_span ⟨x, hx, rfl⟩)
    obtain ⟨x₀, hx₀, hx₀0⟩ := hS.exists_ne_zero
    have hg0 : g ≠ 0 := fun h0 => by
      have h1 := hg_dvd x₀ hx₀
      rw [h0, zero_dvd_iff] at h1
      exact hx₀0 (hι (h1.trans (Polynomial.map_zero _).symm))
    obtain ⟨b, hb0', hb⟩ := hnorm g
    have hb0 : algebraMap A (FractionRing A) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0'
    have hg₁0 : IsLocalization.integerNormalization (nonZeroDivisors A) g ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero] at hb
      exact hg0 ((mul_eq_zero.mp hb.symm).resolve_left (C_ne_zero.mpr hb0))
    have hc0 : algebraMap A (FractionRing A)
        (IsLocalization.integerNormalization (nonZeroDivisors A) g).content ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (content_eq_zero_iff.not.mpr hg₁0)
    have hprim := isPrimitive_primPart (IsLocalization.integerNormalization (nonZeroDivisors A) g)
    -- the primitive part of the numerator of `g` divides `g`
    have h1 : C (algebraMap A (FractionRing A)
          (IsLocalization.integerNormalization (nonZeroDivisors A) g).content) *
        (IsLocalization.integerNormalization (nonZeroDivisors A) g).primPart.map
          (algebraMap A (FractionRing A)) = C (algebraMap A (FractionRing A) b) * g := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart, hb]
    have hg₀g : (IsLocalization.integerNormalization (nonZeroDivisors A) g).primPart.map
        (algebraMap A (FractionRing A)) ∣ g := by
      have h2 : (IsLocalization.integerNormalization (nonZeroDivisors A) g).primPart.map
          (algebraMap A (FractionRing A)) ∣ C (algebraMap A (FractionRing A) b) * g :=
        Dvd.intro_left _ h1
      exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)).dvd_mul_left).mp h2
    have hdiv : ∀ x ∈ S,
        (IsLocalization.integerNormalization (nonZeroDivisors A) g).primPart ∣ x := by
      intro x hx
      exact hprim.dvd_of_fraction_map_dvd_fraction_map (hg₀g.trans (hg_dvd x hx))
    have hunit : IsUnit ((IsLocalization.integerNormalization (nonZeroDivisors A) g).primPart.map
        (algebraMap A (FractionRing A))) :=
      (hS _ hdiv).map (mapRingHom (algebraMap A (FractionRing A)))
    rw [hg']
    have hCg : IsUnit (C (algebraMap A (FractionRing A) b) * g) :=
      h1 ▸ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)).mul hunit
    exact Ideal.mem_span_singleton.mpr (isUnit_of_mul_isUnit_right hCg).dvd
  obtain ⟨a, ha, z, hz, e⟩ := key 1 htop
  refine ⟨a, ha, ?_⟩
  have hz' : z = C a := hι (by rw [e, mul_one, coe_mapRingHom, map_C])
  rwa [← hz']

/-- If an injective homomorphism `φ : A → B` of domains, `A` with greatest common divisors,
preserves the absence of common divisors, then so does the induced map `A[X] → B[X]`. -/
theorem PreservesCoprime.polynomial {A B : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    [CommRing B] [IsDomain B] {φ : A →+* B} (hφ : Function.Injective φ)
    (h : PreservesCoprime φ) : PreservesCoprime (mapRingHom φ) := by
  intro S hS d hd
  obtain ⟨a, ha, haS⟩ := exists_C_mem_span_of_isCoprimeSet hS
  have hdvd : ∀ x ∈ Ideal.span S, d ∣ mapRingHom φ x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hd _ ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact dvd_zero d
    | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
    | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact hx.mul_left _
  have h1 : d ∣ C (φ a) := by
    have h2 := hdvd _ haS
    rwa [coe_mapRingHom, map_C] at h2
  have hφa : φ a ≠ 0 := (map_ne_zero_iff φ hφ).mpr ha
  have hdeg : d.natDegree = 0 :=
    Nat.le_zero.mp ((natDegree_le_of_dvd h1 (C_ne_zero.mpr hφa)).trans_eq (natDegree_C _))
  rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
  refine isUnit_C.mpr (h {c | ∃ x ∈ S, ∃ n, x.coeff n = c} ?_ _ ?_)
  · intro e he
    exact isUnit_C.mp
      (hS (C e) fun x hx => (C_dvd_iff_dvd_coeff _ _).mpr fun n => he _ ⟨x, hx, n, rfl⟩)
  · rintro _ ⟨_, ⟨x, hx, n, rfl⟩, rfl⟩
    have h2 := (C_dvd_iff_dvd_coeff _ _).mp (hd _ ⟨x, hx, rfl⟩) n
    rwa [coe_mapRingHom, coeff_map] at h2

open LaurentPolynomial in
/-- Polynomials over a domain have no common divisor exactly when one of them is not divisible
by the variable and they have no common divisor as Laurent polynomials. -/
theorem isCoprimeSet_iff_toLaurent {A : Type*} [CommRing A] [IsDomain A] (S : Set A[X]) :
    IsCoprimeSet S ↔ (∃ x ∈ S, ¬ X ∣ x) ∧ IsCoprimeSet (toLaurent '' S) := by
  constructor
  · intro hS
    have hX : ∃ x ∈ S, ¬ X ∣ x := by
      by_contra h
      push Not at h
      exact not_isUnit_X (hS X h)
    refine ⟨hX, ?_⟩
    intro d hd
    obtain ⟨x₀, hx₀, hx₀X⟩ := hX
    have hx₀0 : x₀ ≠ 0 := fun h => hx₀X (h ▸ dvd_zero _)
    have hd0 : d ≠ 0 := by
      rintro rfl
      have h1 := hd _ ⟨x₀, hx₀, rfl⟩
      rw [zero_dvd_iff, toLaurent_eq_zero] at h1
      exact hx₀0 h1
    obtain ⟨m, d₀, hd₀⟩ := exists_T_pow d
    have hd₀0 : d₀ ≠ 0 := by
      intro h
      rw [h, map_zero] at hd₀
      exact hd0 ((isUnit_T (m : ℤ)).mul_left_eq_zero.mp hd₀.symm)
    obtain ⟨d₁, hd₁, hd₁X⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd d₀ hd₀0 0
    rw [C_0, sub_zero] at hd₁ hd₁X
    have hdiv : ∀ x ∈ S, d₁ ∣ x := by
      intro x hx
      obtain ⟨h, hh⟩ := hd _ ⟨x, hx, rfl⟩
      obtain ⟨r, h₀, hh₀⟩ := exists_T_pow h
      refine dvd_of_dvd_mul_prime_pow prime_X hd₁X (m + r)
        ⟨X ^ d₀.rootMultiplicity 0 * h₀, toLaurent_injective ?_⟩
      have e1 : toLaurent (X ^ d₀.rootMultiplicity 0 * d₁) = d * T m := by rw [← hd₁, hd₀]
      rw [map_mul, map_mul, map_mul, hh₀, toLaurent_X_pow, toLaurent_X_pow, hh]
      rw [map_mul, toLaurent_X_pow] at e1
      rw [Nat.cast_add, T_add]
      linear_combination (-(h * T (r : ℤ))) * e1
    have hu : IsUnit d₁ := hS d₁ hdiv
    have e2 : d = toLaurent d₁ * T ((d₀.rootMultiplicity 0 : ℤ) - m) := by
      have e1 : toLaurent (X ^ d₀.rootMultiplicity 0 * d₁) = d * T m := by rw [← hd₁, hd₀]
      rw [map_mul, toLaurent_X_pow] at e1
      rw [sub_eq_add_neg, T_add, ← mul_assoc, mul_comm (toLaurent d₁), e1, mul_assoc, ← T_add,
        add_neg_cancel, T_zero, mul_one]
    rw [e2]
    exact (hu.map toLaurent).mul (isUnit_T _)
  · rintro ⟨⟨x₀, hx₀, hx₀X⟩, hL⟩ e he
    have hu : IsUnit (toLaurent e) :=
      hL _ (by rintro _ ⟨x, hx, rfl⟩; exact map_dvd toLaurent (he x hx))
    obtain ⟨h, hh⟩ := hu.exists_right_inv
    obtain ⟨r, h₀, hh₀⟩ := exists_T_pow h
    have e1 : X ^ r = e * h₀ := by
      apply toLaurent_injective
      rw [map_mul, hh₀, ← mul_assoc, hh, one_mul, toLaurent_X_pow]
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X r).mp ⟨h₀, e1⟩
    have hi0 : i = 0 := by
      by_contra hne
      exact hx₀X (((dvd_pow_self X hne).trans hi.symm.dvd).trans (he x₀ hx₀))
    rw [hi0, pow_zero] at hi
    exact associated_one_iff_isUnit.mp hi

open LaurentPolynomial in
/-- If the map `A[X] → B[X]` induced by `φ` preserves the absence of common divisors, so does
every ring homomorphism `A[T;T⁻¹] → B[T;T⁻¹]` of Laurent polynomials that extends it. -/
theorem PreservesCoprime.laurent {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] {φ : A →+* B} (ψ : A[T;T⁻¹] →+* B[T;T⁻¹])
    (hψ : ∀ p : A[X], ψ (toLaurent p) = toLaurent (p.map φ))
    (h : PreservesCoprime (mapRingHom φ)) : PreservesCoprime ψ := by
  intro S hS d hd
  have h1 : IsCoprimeSet {p : A[X] | ∃ s ∈ S, ∃ n : ℤ, toLaurent p = s * T n} := by
    rw [isCoprimeSet_iff_toLaurent]
    constructor
    · obtain ⟨s, hs, hs0⟩ := hS.exists_ne_zero
      obtain ⟨n, p, hp⟩ := exists_T_pow s
      have hp0 : p ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hp
        exact hs0 ((isUnit_T (n : ℤ)).mul_left_eq_zero.mp hp.symm)
      obtain ⟨p₁, hp₁, hp₁X⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
      rw [C_0, sub_zero] at hp₁ hp₁X
      refine ⟨p₁, ⟨s, hs, (n : ℤ) - p.rootMultiplicity 0, ?_⟩, hp₁X⟩
      have e1 : toLaurent (X ^ p.rootMultiplicity 0 * p₁) = s * T n := by rw [← hp₁, hp]
      rw [map_mul, toLaurent_X_pow] at e1
      rw [sub_eq_add_neg, T_add, ← mul_assoc, ← e1, mul_comm (T _), mul_assoc, ← T_add,
        add_neg_cancel, T_zero, mul_one]
    · intro e he
      refine hS e fun s hs => ?_
      obtain ⟨n, p, hp⟩ := exists_T_pow s
      have h2 := he _ ⟨p, ⟨s, hs, n, hp⟩, rfl⟩
      rw [hp] at h2
      exact (isUnit_T (n : ℤ)).dvd_mul_right.mp h2
  have h2 := h _ h1
  rw [isCoprimeSet_iff_toLaurent] at h2
  refine h2.2 d ?_
  rintro _ ⟨_, ⟨p, ⟨s, hs, n, hp⟩, rfl⟩, rfl⟩
  rw [coe_mapRingHom, ← hψ, hp, map_mul]
  exact (hd _ ⟨s, hs, rfl⟩).mul_right _

open LaurentPolynomial in
/-- Primitive polynomials over `ℤ[t, t⁻¹][M]` stay primitive over `K[t, t⁻¹][M]`, for every
field `K` of characteristic zero: coefficients in `ℤ[t, t⁻¹][M]` without a common divisor have no
common divisor in `K[t, t⁻¹][M]`. -/
theorem isPrimitive_map_int_laurent {K : Type*} [Field K] [CharZero K]
    {α : ℤ[T;T⁻¹][X][X]} (hα : α.IsPrimitive) :
    (α.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))).IsPrimitive := by
  have hinj : Function.Injective (Int.castRingHom K) := RingHom.injective_int _
  have hψ : ∀ p : ℤ[X], AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (toLaurent p) =
      toLaurent (p.map (Int.castRingHom K)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
        AddMonoidAlgebra.mapRingHom_single]
  have hψinj : Function.Injective (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    ext n
    have h1 := congrArg (fun q : K[T;T⁻¹] => q.coeff n) hs
    simp only [AddMonoidAlgebra.coeff_mapRingHom] at h1
    exact hinj (h1.trans (map_zero _).symm)
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
  have h3 : PreservesCoprime (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) :=
    PreservesCoprime.polynomial hψinj
      (PreservesCoprime.laurent _ hψ
        (PreservesCoprime.polynomial hinj (preservesCoprime_of_field _ hinj)))
  rw [isPrimitive_iff_isCoprimeSet] at hα ⊢
  intro e he
  refine h3 _ hα e ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have h4 := he _ ⟨n, rfl⟩
  rwa [coeff_map] at h4

end Coprime

section IntegerCoefficients

open Polynomial LaurentPolynomial

/-- An additive map applied to the coefficients of a polynomial. -/
noncomputable def coeffMap {R S : Type*} [Semiring R] [Semiring S] (μ : R →+ S) : R[X] →+ S[X] where
  toFun p := p.sum fun k c => monomial k (μ c)
  map_zero' := Polynomial.sum_zero_index _
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ => by rw [map_zero, map_zero])
    (fun _ _ _ => by rw [map_add, map_add])

theorem coeffMap_monomial {R S : Type*} [Semiring R] [Semiring S] (μ : R →+ S) (k : ℕ) (c : R) :
    coeffMap μ (monomial k c) = monomial k (μ c) :=
  Polynomial.sum_monomial_index c (fun k c => monomial k (μ c)) (by rw [map_zero, map_zero])

theorem coeff_coeffMap {R S : Type*} [Semiring R] [Semiring S] (μ : R →+ S) (p : R[X]) (k : ℕ) :
    (coeffMap μ p).coeff k = μ (p.coeff k) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, map_add, hp, hq]
  | monomial n c =>
    rw [coeffMap_monomial, coeff_monomial, coeff_monomial]
    split_ifs
    · rfl
    · rw [map_zero]

theorem natDegree_coeffMap_le {R S : Type*} [Semiring R] [Semiring S] (μ : R →+ S) (p : R[X]) :
    (coeffMap μ p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_coeffMap, coeff_eq_zero_of_natDegree_lt hk, map_zero]

/-- An additive map applied to the coefficients of a Laurent polynomial commutes with the
multiplication by a Laurent polynomial with integer coefficients. -/
theorem laurentMap_mul_intCast {K K' : Type*} [Ring K] [Ring K'] (μ : K →+ K') (x : K[T;T⁻¹])
    (p : ℤ[T;T⁻¹]) :
    AddMonoidAlgebra.map μ (x * AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) p) =
      AddMonoidAlgebra.map μ x * AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K') p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, mul_zero, mul_zero, AddMonoidAlgebra.map_zero]
  | add p q hp hq => rw [map_add, map_add, mul_add, mul_add, AddMonoidAlgebra.map_add, hp, hq]
  | single a n =>
    rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, AddMonoidAlgebra.map_zero, zero_mul]
    | add x y hx hy =>
      rw [add_mul, AddMonoidAlgebra.map_add, AddMonoidAlgebra.map_add, add_mul, hx, hy]
    | single b r =>
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.map_single,
        AddMonoidAlgebra.map_single, AddMonoidAlgebra.single_mul_single]
      congr 1
      rw [eq_intCast, eq_intCast, ← zsmul_eq_mul', ← zsmul_eq_mul', map_zsmul]

/-- Integer multiples in the image of a ring homomorphism: if nonzero integer multiples of `x`
and of `y` are in the image, so is one of `x + y`. -/
theorem exists_int_smul_add {B B' : Type*} [Ring B] [Ring B'] (φ : B →+* B') {x y : B'}
    (hx : ∃ N : ℤ, N ≠ 0 ∧ ∃ b, φ b = N • x) (hy : ∃ N : ℤ, N ≠ 0 ∧ ∃ b, φ b = N • y) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ b, φ b = N • (x + y) := by
  obtain ⟨N, hN, b, hb⟩ := hx
  obtain ⟨N', hN', b', hb'⟩ := hy
  refine ⟨N * N', mul_ne_zero hN hN', N' • b + N • b', ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hb, hb', smul_add, smul_smul, smul_smul, mul_comm N' N]

/-- A polynomial whose coefficients have nonzero integer multiples in the image of a ring
homomorphism `φ` has a nonzero integer multiple in the image of `Polynomial.map φ`. -/
theorem exists_int_smul_eq_map {B B' : Type*} [Ring B] [Ring B'] (φ : B →+* B') (q : B'[X])
    (h : ∀ k, ∃ N : ℤ, N ≠ 0 ∧ ∃ b, φ b = N • q.coeff k) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ p : B[X], p.map φ = N • q := by
  have key : ∃ N : ℤ, N ≠ 0 ∧ ∃ p : B[X], mapRingHom φ p =
      N • ∑ k ∈ q.support, monomial k (q.coeff k) := by
    refine Finset.sum_induction _ (fun q => ∃ N : ℤ, N ≠ 0 ∧ ∃ p : B[X], mapRingHom φ p = N • q)
      (fun _ _ => exists_int_smul_add _) ⟨1, one_ne_zero, 0, by rw [map_zero, smul_zero]⟩
      fun k _ => ?_
    obtain ⟨N, hN, b, hb⟩ := h k
    exact ⟨N, hN, monomial k b, by rw [coe_mapRingHom, map_monomial, hb, smul_monomial]⟩
  rwa [← q.as_sum_support] at key

/-- Descent of annihilating operators to integer coefficients: if a nonzero operator
`∑ γ_j(M) L^j` with coefficients in `K[t, t⁻¹][M]`, for a field `K` of characteristic zero,
annihilates a function with values in `ℤ[t, t⁻¹]`, so does a nonzero operator with coefficients in
`ℤ[t, t⁻¹][M]` of at most the same degree in `L`. -/
theorem exists_int_laurent_operator {K : Type*} [Field K] [CharZero K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) (g : ℤ → ℤ[T;T⁻¹]) {γ : K[T;T⁻¹][X][X]} (hγ : γ ≠ 0)
    (hmem : polyOp t γ ∈
      recurrenceIdeal t fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (g n)) :
    ∃ γ' : ℤ[T;T⁻¹][X][X], γ' ≠ 0 ∧
      (γ'.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))).natDegree ≤
        γ.natDegree ∧
      polyOp t (γ'.map (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)))) ∈
        recurrenceIdeal t fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (g n) := by
  -- a nonzero coefficient `c₀` of `γ` and a `ℚ`-linear form on `K` that does not vanish on it
  obtain ⟨j₀, hj₀⟩ : ∃ j, γ.coeff j ≠ 0 := by
    by_contra h
    exact hγ (Polynomial.ext fun j => by simpa using not_exists.mp h j)
  obtain ⟨k₀, hk₀⟩ : ∃ k, (γ.coeff j₀).coeff k ≠ 0 := by
    by_contra h
    exact hj₀ (Polynomial.ext fun k => by simpa using not_exists.mp h k)
  obtain ⟨a₀, ha₀⟩ : ∃ a, ((γ.coeff j₀).coeff k₀).coeff a ≠ 0 := by
    by_contra h
    exact hk₀ (AddMonoidAlgebra.ext (Finsupp.ext fun a => by simpa using not_exists.mp h a))
  obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_ne_zero ℚ ha₀
  -- the form applied to the coefficients of Laurent polynomials, with values in `ℚ ⊆ K`
  let μ : K →+ K := (algebraMap ℚ K).toAddMonoidHom.comp lam.toAddMonoidHom
  let Λ : K[T;T⁻¹] →+ K[T;T⁻¹] :=
    { toFun := AddMonoidAlgebra.map μ
      map_zero' := AddMonoidAlgebra.map_zero μ
      map_add' := AddMonoidAlgebra.map_add μ }
  have hΛ : ∀ (c : K[T;T⁻¹]) (p : ℤ[T;T⁻¹]),
      Λ (c * AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) p) =
        Λ c * AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) p :=
    fun c p => laurentMap_mul_intCast μ c p
  -- the new operator annihilates the function
  have hann : ∀ (x : ℤ[T;T⁻¹]) (y : ℕ → ℤ[T;T⁻¹]) (β : K[T;T⁻¹][X][X]),
      ((coeffMap (coeffMap Λ) β).sum fun j a =>
        a.eval (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) x) *
          AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (y j)) =
      Λ (β.sum fun j a => a.eval (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) x) *
          AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (y j)) := by
    intro x y β
    induction β using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Polynomial.sum_add_index _ _ _ (fun _ => by rw [eval_zero, zero_mul])
        (fun _ _ _ => by rw [eval_add, add_mul]),
        Polynomial.sum_add_index _ _ _ (fun _ => by rw [eval_zero, zero_mul])
        (fun _ _ _ => by rw [eval_add, add_mul]), map_add, hp, hq]
    | monomial j a =>
      rw [coeffMap_monomial, Polynomial.sum_monomial_index _ _ (by rw [eval_zero, zero_mul]),
        Polynomial.sum_monomial_index _ _ (by rw [eval_zero, zero_mul])]
      induction a using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, eval_add, eval_add, add_mul, add_mul, map_add, hp, hq]
      | monomial k c =>
        rw [coeffMap_monomial, eval_monomial, eval_monomial, ← map_pow, mul_assoc, mul_assoc,
          ← map_mul, hΛ]
  have hmem₁ : polyOp t (coeffMap (coeffMap Λ) γ) ∈
      recurrenceIdeal t fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (g n) := by
    rw [polyOp_mem_recurrenceIdeal_iff] at hmem ⊢
    intro n
    have hx : ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) =
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) (T (2 * n)) := by
      rw [laurent_val_zpow t ht]
      exact ((AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)).symm
    have h1 := hmem n
    rw [hx] at h1 ⊢
    rw [hann (T (2 * n)) (fun j => g (n + j)), h1, map_zero]
  -- its coefficients are rational: a nonzero integer multiple has integer coefficients
  have hrat : ∀ c : K[T;T⁻¹], ∃ N : ℤ, N ≠ 0 ∧ ∃ b : ℤ[T;T⁻¹],
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K) b = N • Λ c := by
    intro c
    induction c using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, map_zero, smul_zero]⟩
    | add x y hx hy =>
      rw [map_add]
      exact exists_int_smul_add _ hx hy
    | single a r =>
      refine ⟨(lam r).den, Int.natCast_ne_zero.mpr (lam r).den_nz,
        AddMonoidAlgebra.single a (lam r).num, ?_⟩
      have h1 : Λ (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single a ((lam r : ℚ) : K) :=
        (AddMonoidAlgebra.map_single μ r a).trans (by rw [← eq_ratCast (algebraMap ℚ K)]; rfl)
      rw [h1, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.smul_single, eq_intCast,
        zsmul_eq_mul, Int.cast_natCast, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num,
        Rat.cast_intCast]
  obtain ⟨N, hN, γ', hγ'⟩ := exists_int_smul_eq_map
    (mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K))) (coeffMap (coeffMap Λ) γ)
    fun j => by
      rw [coeff_coeffMap]
      exact exists_int_smul_eq_map _ _ fun k => by
        rw [coeff_coeffMap]
        exact hrat _
  have hNγ : N • coeffMap (coeffMap Λ) γ =
      Polynomial.C (Polynomial.C (N : K[T;T⁻¹])) * coeffMap (coeffMap Λ) γ := by
    rw [← Polynomial.smul_eq_C_mul, Polynomial.C_eq_intCast]
    exact (Int.cast_smul_eq_zsmul K[T;T⁻¹][X] N (coeffMap (coeffMap Λ) γ)).symm
  refine ⟨γ', ?_, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hγ'
    have h1 := congrArg (fun q : K[T;T⁻¹][X][X] => ((q.coeff j₀).coeff k₀).coeff a₀) hγ'
    simp only [Polynomial.coeff_zero, Polynomial.coeff_smul, coeff_coeffMap] at h1
    have h2 : (Λ ((γ.coeff j₀).coeff k₀)).coeff a₀ =
        algebraMap ℚ K (lam (((γ.coeff j₀).coeff k₀).coeff a₀)) := by
      change (AddMonoidAlgebra.map μ _).coeff a₀ = _
      rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
      rfl
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, h2, zsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact hN (Int.cast_eq_zero.mp h)
    · exact hlam ((map_eq_zero (algebraMap ℚ K)).mp h)
  · rw [hγ']
    exact (natDegree_smul_le N _).trans
      ((natDegree_coeffMap_le _ _).trans le_rfl)
  · rw [hγ', hNγ, polyOp_C_mul]
    exact Ideal.mul_mem_left _ _ hmem₁

end IntegerCoefficients

end QHolonomic
