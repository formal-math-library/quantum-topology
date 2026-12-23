/-
Complex roots of minimal polynomials over the rationals.
-/
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Complex roots of minimal polynomials over `ℚ`

The Galois conjugates of an algebraic element `x` of a field of characteristic zero are the
complex roots of its minimal polynomial over `ℚ`. This file collects what is needed to handle
them without a definition of its own.

* Ring homomorphisms preserve minimal polynomials over `ℚ` (`MinpolyRoots.minpoly_map`), so
  they send an element to a root of its minimal polynomial (`MinpolyRoots.aeval_map_minpoly`).
* Conversely every complex root is the image of the element under a ring homomorphism to `ℂ`,
  from the field itself if it is algebraic over `ℚ` (`MinpolyRoots.exists_ringHom_apply_eq`),
  and from the subfield of algebraic elements in general
  (`MinpolyRoots.exists_ringHom_algebraicClosure`).
* Hence the roots for `x + y`, `x * y`, `x⁻¹` and `x ^ n` are sums, products, inverses and
  powers of roots for `x` and `y` (`MinpolyRoots.forall_root_add` and its companions).
* Examples: rational numbers, the imaginary unit, the golden ratio `φ` and `2 + φ`.
-/

open Polynomial

namespace MinpolyRoots

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- A ring homomorphism of fields of characteristic zero preserves minimal polynomials over
`ℚ`. -/
theorem minpoly_map (f : K →+* L) (x : K) : minpoly ℚ (f x) = minpoly ℚ x :=
  minpoly.algHom_eq f.toRatAlgHom f.injective x

/-- A ring homomorphism sends an element to a root of its minimal polynomial over `ℚ`. -/
theorem aeval_map_minpoly (f : K →+* L) (x : K) : aeval (f x) (minpoly ℚ x) = 0 := by
  rw [← minpoly_map f x]
  exact minpoly.aeval ℚ (f x)

/-- In an algebraic extension of `ℚ`, every complex root of the minimal polynomial of an element
is the image of the element under a ring homomorphism to `ℂ`. -/
theorem exists_ringHom_apply_eq [Algebra.IsAlgebraic ℚ K] (x : K) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) : ∃ φ : K →+* ℂ, φ x = z := by
  have h : z ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
    exact hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ x] at h
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.toRingHom, hψ⟩

/-- The subfield of the elements of a field of characteristic zero that are algebraic over `ℚ`
is algebraic over `ℚ`. -/
theorem isAlgebraic_algebraicClosure (K : Type*) [Field K] [CharZero K] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K).toSubfield :=
  ⟨fun y => ((isIntegral_algHom_iff (algebraicClosure ℚ K).toSubfield.subtype.toRatAlgHom
    (algebraicClosure ℚ K).toSubfield.subtype.injective).1 y.2).isAlgebraic⟩

/-- Every complex root of the minimal polynomial over `ℚ` of an algebraic element `x` of a field
`K` is the image of `x` under a ring homomorphism to `ℂ` from the subfield of all elements of
`K` algebraic over `ℚ`. -/
theorem exists_ringHom_algebraicClosure {x : K} (hx : IsIntegral ℚ x) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) :
    ∃ φ : (algebraicClosure ℚ K).toSubfield →+* ℂ, φ ⟨x, hx⟩ = z := by
  have := isAlgebraic_algebraicClosure K
  refine exists_ringHom_apply_eq (⟨x, hx⟩ : (algebraicClosure ℚ K).toSubfield) ?_
  rw [← minpoly_map (algebraicClosure ℚ K).toSubfield.subtype ⟨x, hx⟩]
  exact hz

/-- A ring homomorphism from a subfield `L` of `K` sends a member of `L` to a root of the minimal
polynomial over `ℚ` that it has as an element of `K`. -/
theorem aeval_apply_minpoly_coe {L : Subfield K} (f : L →+* ℂ) (x : L) :
    aeval (f x) (minpoly ℚ (x : K)) = 0 := by
  have h := aeval_map_minpoly f x
  rwa [← minpoly_map L.subtype x] at h

/-- If the complex roots of the minimal polynomials over `ℚ` of `x` and of `y` lie in a set
closed under addition, so do those of `x + y`. -/
theorem forall_root_add {S : Set ℂ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {x y : K}
    (hx : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z ∈ S)
    (hy : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z ∈ S) (z : ℂ)
    (hz : aeval z (minpoly ℚ (x + y)) = 0) : z ∈ S := by
  by_cases hxi : IsIntegral ℚ x
  swap
  · exact hx z (by rw [minpoly.eq_zero hxi, map_zero])
  by_cases hyi : IsIntegral ℚ y
  swap
  · exact hy z (by rw [minpoly.eq_zero hyi, map_zero])
  obtain ⟨φ, hφ⟩ := exists_ringHom_algebraicClosure (hxi.add hyi) hz
  have hz' : z = φ ⟨x, hxi⟩ + φ ⟨y, hyi⟩ := by
    rw [← hφ, ← map_add]
    rfl
  rw [hz']
  exact hS _ (hx _ (aeval_apply_minpoly_coe φ ⟨x, hxi⟩)) _
    (hy _ (aeval_apply_minpoly_coe φ ⟨y, hyi⟩))

/-- If the complex roots of the minimal polynomials over `ℚ` of `x` and of `y` lie in a set
closed under multiplication, so do those of `x * y`. -/
theorem forall_root_mul {S : Set ℂ} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {x y : K}
    (hx : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z ∈ S)
    (hy : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z ∈ S) (z : ℂ)
    (hz : aeval z (minpoly ℚ (x * y)) = 0) : z ∈ S := by
  by_cases hxi : IsIntegral ℚ x
  swap
  · exact hx z (by rw [minpoly.eq_zero hxi, map_zero])
  by_cases hyi : IsIntegral ℚ y
  swap
  · exact hy z (by rw [minpoly.eq_zero hyi, map_zero])
  obtain ⟨φ, hφ⟩ := exists_ringHom_algebraicClosure (hxi.mul hyi) hz
  have hz' : z = φ ⟨x, hxi⟩ * φ ⟨y, hyi⟩ := by
    rw [← hφ, ← map_mul]
    rfl
  rw [hz']
  exact hS _ (hx _ (aeval_apply_minpoly_coe φ ⟨x, hxi⟩)) _
    (hy _ (aeval_apply_minpoly_coe φ ⟨y, hyi⟩))

/-- If the complex roots of the minimal polynomial over `ℚ` of `x` lie in a set closed under
inversion, so do those of `x⁻¹`. -/
theorem forall_root_inv {S : Set ℂ} (hS : ∀ a ∈ S, a⁻¹ ∈ S) {x : K}
    (hx : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z ∈ S) (z : ℂ)
    (hz : aeval z (minpoly ℚ x⁻¹) = 0) : z ∈ S := by
  by_cases hxi : IsIntegral ℚ x
  swap
  · exact hx z (by rw [minpoly.eq_zero hxi, map_zero])
  obtain ⟨φ, hφ⟩ := exists_ringHom_algebraicClosure hxi.inv hz
  have hz' : z = (φ ⟨x, hxi⟩)⁻¹ := by
    rw [← hφ, ← map_inv₀]
    rfl
  rw [hz']
  exact hS _ (hx _ (aeval_apply_minpoly_coe φ ⟨x, hxi⟩))

/-- The complex roots of the minimal polynomial over `ℚ` of an element are among those of every
nonzero rational polynomial vanishing at it. -/
theorem aeval_eq_zero_of_aeval_minpoly {x : K} {p : ℚ[X]} (hp : aeval x p = 0) {z : ℂ}
    (hz : aeval z (minpoly ℚ x) = 0) : aeval z p = 0 := by
  obtain ⟨q, rfl⟩ := minpoly.dvd ℚ x hp
  rw [map_mul, hz, zero_mul]

/-- The minimal polynomial over `ℚ` of an irrational root of a monic quadratic polynomial is
that polynomial. -/
theorem minpoly_eq_of_natDegree_eq_two {x : K} {p : ℚ[X]} (hp : aeval x p = 0) (hm : p.Monic)
    (hd : p.natDegree = 2) (hx : x ∉ (algebraMap ℚ K).range) : minpoly ℚ x = p := by
  have hint : IsIntegral ℚ x := ⟨p, hm, hp⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ x hp) ?_).symm
  rw [hd]
  exact (minpoly.two_le_natDegree_iff hint).2 hx

/-- If the complex roots of the minimal polynomial over `ℚ` of `x` have `n`-th powers in a set,
the roots of the minimal polynomial of `x ^ n` lie in that set. -/
theorem forall_root_pow {S T : Set ℂ} (n : ℕ) (hS : ∀ a ∈ S, a ^ n ∈ T) {x : K}
    (hx : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z ∈ S) (hxi : IsIntegral ℚ x) (z : ℂ)
    (hz : aeval z (minpoly ℚ (x ^ n)) = 0) : z ∈ T := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_algebraicClosure (hxi.pow n) hz
  have hz' : z = (φ ⟨x, hxi⟩) ^ n := by
    rw [← hφ, ← map_pow]
    rfl
  rw [hz']
  exact hS _ (hx _ (aeval_apply_minpoly_coe φ ⟨x, hxi⟩))

/-- The only complex root of the minimal polynomial over `ℚ` of a rational number is that
number. -/
theorem aeval_minpoly_ratCast_iff (K : Type*) [Field K] [CharZero K] (q : ℚ) (z : ℂ) :
    aeval z (minpoly ℚ (q : K)) = 0 ↔ z = q := by
  rw [← eq_ratCast (algebraMap ℚ K) q, minpoly.eq_X_sub_C]
  simp [sub_eq_zero]

/-- The complex roots of the minimal polynomial over `ℚ` of the imaginary unit are square roots
of `-1`. -/
theorem sq_eq_neg_one_of_aeval_minpoly_I {z : ℂ} (hz : aeval z (minpoly ℚ Complex.I) = 0) :
    z ^ 2 = -1 := by
  have hp : aeval Complex.I (X ^ 2 + 1 : ℚ[X]) = 0 := by simp
  have h := aeval_eq_zero_of_aeval_minpoly hp hz
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h

/-- The complex solutions of `z ^ 2 = z + 1` are the golden ratio and its conjugate. -/
theorem eq_goldenRatio_or_eq_goldenConj {z : ℂ} (hz : z ^ 2 = z + 1) :
    z = (Real.goldenRatio : ℝ) ∨ z = (Real.goldenConj : ℝ) := by
  have h1 : ((Real.goldenRatio : ℝ) : ℂ) + ((Real.goldenConj : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have h2 : ((Real.goldenRatio : ℝ) : ℂ) * ((Real.goldenConj : ℝ) : ℂ) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have h3 : (z - (Real.goldenRatio : ℝ)) * (z - (Real.goldenConj : ℝ)) = 0 := by
    linear_combination hz - z * h1 + h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- The minimal polynomial over `ℚ` of the golden ratio is `X ^ 2 - X - 1`. -/
theorem minpoly_goldenRatio : minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
  refine minpoly_eq_of_natDegree_eq_two ?_ ?_ ?_ ?_
  · simp [Real.goldenRatio_sq]
  · monicity!
  · compute_degree!
  · rintro ⟨q, hq⟩
    exact Real.goldenRatio_irrational ⟨q, hq⟩

/-- The conjugate of the golden ratio is a root of the minimal polynomial of the golden
ratio. -/
theorem aeval_goldenConj_minpoly_goldenRatio :
    aeval ((Real.goldenConj : ℝ) : ℂ) (minpoly ℚ Real.goldenRatio) = 0 := by
  rw [minpoly_goldenRatio]
  have h : ((Real.goldenConj : ℝ) : ℂ) ^ 2 = (Real.goldenConj : ℝ) + 1 := by
    exact_mod_cast Real.goldenConj_sq
  simp only [map_sub, map_pow, aeval_X, map_one]
  linear_combination h

/-- The complex roots of the minimal polynomial over `ℚ` of `2 + φ`, for `φ` the golden ratio,
are `2 + φ` and `2 + ψ`, for `ψ` the conjugate of the golden ratio. -/
theorem eq_of_aeval_minpoly_two_add_goldenRatio {z : ℂ}
    (hz : aeval z (minpoly ℚ (2 + Real.goldenRatio)) = 0) :
    z = ((2 + Real.goldenRatio : ℝ) : ℂ) ∨ z = ((2 + Real.goldenConj : ℝ) : ℂ) := by
  have hp : aeval (2 + Real.goldenRatio) (X ^ 2 - 5 * X + 5 : ℚ[X]) = 0 := by
    have h := Real.goldenRatio_sq
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination h
  have h := aeval_eq_zero_of_aeval_minpoly hp hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at h
  have h' : (z - 2) ^ 2 = (z - 2) + 1 := by linear_combination h
  rcases eq_goldenRatio_or_eq_goldenConj h' with h1 | h1
  · left
    rw [Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination h1
  · right
    rw [Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination h1

end MinpolyRoots
