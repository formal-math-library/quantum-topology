/-
Tests for totally positive algebraic numbers.
-/
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.NumberTheory.TotallyPositive
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Tests for totally positive algebraic numbers

* Values: a rational number is totally positive exactly when it is positive; `0` and `-1` are
  not totally positive, `1` is.
* Example: `2 + φ = (5 + √5) / 2`, the global dimension of the Fibonacci category, is totally
  positive, its conjugate being `(5 - √5) / 2`.
* Non-examples: the golden ratio `φ` is positive but not totally positive, its conjugate being
  negative; the imaginary unit is not totally positive; no transcendental element is.
* The notion does not depend on the ambient field: ring homomorphisms preserve and reflect it.
* The source's notion: in an algebraic extension of `ℚ`, such as a number field, an element is
  totally positive exactly when every embedding into `ℂ` sends it to a positive real number, and an
  algebraic number of any field exactly when every embedding of the algebraic numbers of the field
  does; in a totally real field, exactly when every embedding into `ℝ` sends it to a positive
  number.
* Properties: totally positive elements are closed under sums, products, inverses and powers,
  and squares of nonzero elements with real conjugates are totally positive.
-/

namespace IsTotallyPositiveB

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {x y : K}

/-- A totally positive element is algebraic over `ℚ`. -/
theorem isIntegral (h : IsTotallyPositiveB x) : IsIntegral ℚ x := by
  by_contra hx
  obtain ⟨r, hr, h1⟩ := h (-1) (by rw [minpoly.eq_zero hx, map_zero])
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
  linarith

/-- Every ring homomorphism to `ℂ` sends a totally positive element to a positive real
number. -/
theorem exists_pos_eq_map (h : IsTotallyPositiveB x) (φ : K →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ x = r :=
  h _ (MinpolyRoots.aeval_map_minpoly φ x)

/-- A totally positive complex number is a positive real number. -/
theorem exists_pos_eq {z : ℂ} (h : IsTotallyPositiveB z) : ∃ r : ℝ, 0 < r ∧ z = r :=
  h.exists_pos_eq_map (RingHom.id ℂ)

/-- A totally positive real number is positive. -/
theorem pos {a : ℝ} (h : IsTotallyPositiveB a) : 0 < a := by
  obtain ⟨r, hr, h1⟩ := h.exists_pos_eq_map Complex.ofRealHom
  have h2 : a = r := Complex.ofReal_injective h1
  rw [h2]
  exact hr

/-- The sum of two totally positive elements is totally positive. -/
theorem add (hx : IsTotallyPositiveB x) (hy : IsTotallyPositiveB y) : IsTotallyPositiveB (x + y) :=
  MinpolyRoots.forall_root_add (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun _ ⟨r, hr, ha⟩ _ ⟨s, hs, hb⟩ =>
      ⟨r + s, add_pos hr hs, by rw [ha, hb, Complex.ofReal_add]⟩) hx hy

/-- The product of two totally positive elements is totally positive. -/
theorem mul (hx : IsTotallyPositiveB x) (hy : IsTotallyPositiveB y) : IsTotallyPositiveB (x * y) :=
  MinpolyRoots.forall_root_mul (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun _ ⟨r, hr, ha⟩ _ ⟨s, hs, hb⟩ =>
      ⟨r * s, mul_pos hr hs, by rw [ha, hb, Complex.ofReal_mul]⟩) hx hy

/-- The inverse of a totally positive element is totally positive. -/
theorem inv (hx : IsTotallyPositiveB x) : IsTotallyPositiveB x⁻¹ :=
  MinpolyRoots.forall_root_inv (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun a ⟨r, hr, ha⟩ =>
      show ∃ s : ℝ, 0 < s ∧ a⁻¹ = s from ⟨r⁻¹, inv_pos.2 hr, by rw [ha, Complex.ofReal_inv]⟩) hx

/-- The powers of a totally positive element are totally positive. -/
theorem pow (hx : IsTotallyPositiveB x) (n : ℕ) : IsTotallyPositiveB (x ^ n) :=
  MinpolyRoots.forall_root_pow (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r}) n
    (fun a ⟨r, hr, ha⟩ =>
      show ∃ s : ℝ, 0 < s ∧ a ^ n = s from ⟨r ^ n, pow_pos hr n, by rw [ha, Complex.ofReal_pow]⟩)
    hx hx.isIntegral

end IsTotallyPositiveB

section

open Polynomial

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- Total positivity does not depend on the ambient field: a ring homomorphism of fields of
characteristic zero preserves and reflects it. -/
theorem isTotallyPositive_map_iff (f : K →+* L) {x : K} :
    IsTotallyPositiveB (f x) ↔ IsTotallyPositiveB x := by
  unfold IsTotallyPositiveB
  rw [MinpolyRoots.minpoly_map]

/-- A rational number is totally positive exactly when it is positive. -/
theorem isTotallyPositive_ratCast_iff (q : ℚ) : IsTotallyPositiveB (q : K) ↔ 0 < q := by
  constructor
  · intro h
    obtain ⟨r, hr, h1⟩ := h q ((MinpolyRoots.aeval_minpoly_ratCast_iff K q q).2 rfl)
    have h2 : (q : ℝ) = r := by exact_mod_cast h1
    rw [← h2] at hr
    exact_mod_cast hr
  · intro hq z hz
    rw [MinpolyRoots.aeval_minpoly_ratCast_iff] at hz
    exact ⟨q, by exact_mod_cast hq, by rw [hz]; norm_cast⟩

/-- The number `1` is totally positive. -/
theorem isTotallyPositive_one : IsTotallyPositiveB (1 : K) := by
  have h := (isTotallyPositive_ratCast_iff (K := K) 1).2 one_pos
  rwa [Rat.cast_one] at h

/-- The number `0` is not totally positive. -/
theorem not_isTotallyPositive_zero : ¬ IsTotallyPositiveB (0 : K) := by
  intro h
  rw [← Rat.cast_zero, isTotallyPositive_ratCast_iff] at h
  exact lt_irrefl 0 h

/-- The number `-1` is not totally positive. -/
theorem not_isTotallyPositive_neg_one : ¬ IsTotallyPositiveB (-1 : K) := by
  intro h
  have h1 : ((-1 : ℚ) : K) = -1 := by norm_cast
  rw [← h1, isTotallyPositive_ratCast_iff] at h
  norm_num at h

/-- The source's notion: in an algebraic extension of `ℚ`, an element is totally positive
exactly when every embedding into `ℂ` sends it to a positive real number. -/
theorem isTotallyPositive_iff_forall_ringHom [Algebra.IsAlgebraic ℚ K] {x : K} :
    IsTotallyPositiveB x ↔ ∀ φ : K →+* ℂ, ∃ r : ℝ, 0 < r ∧ φ x = r := by
  constructor
  · exact fun h φ => h.exists_pos_eq_map φ
  · intro h z hz
    obtain ⟨φ, rfl⟩ := MinpolyRoots.exists_ringHom_apply_eq x hz
    exact h φ

/-- The source's definition: an algebraic number of a field of characteristic zero is totally
positive exactly when every embedding of the field of its algebraic numbers into `ℂ` sends it to a
positive real number. -/
theorem isTotallyPositive_coe_iff {x : algebraicClosure ℚ K} :
    IsTotallyPositiveB (x : K) ↔
      ∀ φ : algebraicClosure ℚ K →+* ℂ, ∃ r : ℝ, 0 < r ∧ φ x = r := by
  have h : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := by
    convert algebraicClosure.isAlgebraic ℚ K
    · rfl
    · exact Subsingleton.elim _ _
  exact (isTotallyPositive_map_iff (algebraMap (algebraicClosure ℚ K) K)).trans
    isTotallyPositive_iff_forall_ringHom

/-- Link with Mathlib: in a totally real field algebraic over `ℚ`, an element is totally
positive exactly when every embedding into `ℝ` sends it to a positive number. -/
theorem isTotallyPositive_iff_forall_ringHom_real [Algebra.IsAlgebraic ℚ K]
    [NumberField.IsTotallyReal K] {x : K} :
    IsTotallyPositiveB x ↔ ∀ φ : K →+* ℝ, 0 < φ x := by
  rw [isTotallyPositive_iff_forall_ringHom]
  constructor
  · intro h φ
    obtain ⟨r, hr, h1⟩ := h (Complex.ofRealHom.comp φ)
    have h2 : φ x = r := Complex.ofReal_injective h1
    rw [h2]
    exact hr
  · intro h ψ
    have hψ := NumberField.IsTotallyReal.complexEmbedding_isReal ψ
    exact ⟨hψ.embedding x, h hψ.embedding,
      (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hψ x).symm⟩

/-- An element is totally positive as soon as it is a root of a rational polynomial all of
whose complex roots are positive real numbers. -/
theorem isTotallyPositive_of_aeval_eq_zero {x : K} {p : ℚ[X]} (hp : aeval x p = 0)
    (h : ∀ z : ℂ, aeval z p = 0 → ∃ r : ℝ, 0 < r ∧ z = r) : IsTotallyPositiveB x :=
  fun _ hz => h _ (MinpolyRoots.aeval_eq_zero_of_aeval_minpoly hp hz)

/-- The square of a nonzero algebraic element all of whose conjugates are real is totally
positive. -/
theorem isTotallyPositive_sq_of_forall_im_eq_zero {x : K} (hx : x ≠ 0) (hxi : IsIntegral ℚ x)
    (h : ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → z.im = 0) : IsTotallyPositiveB (x ^ 2) := by
  refine MinpolyRoots.forall_root_pow
    (S := {z : ℂ | z.im = 0 ∧ z ≠ 0}) 2 ?_ (fun z hz => ⟨h z hz, ?_⟩) hxi
  · rintro a ⟨ha, ha0⟩
    have ha' : a = (a.re : ℂ) := Complex.ext rfl (by rw [ha, Complex.ofReal_im])
    have hre : a.re ≠ 0 := fun h0 => ha0 (by rw [ha', h0, Complex.ofReal_zero])
    exact ⟨a.re ^ 2, by positivity, by rw [Complex.ofReal_pow, ← ha']⟩
  · rintro rfl
    have h0 := coeff_zero_eq_aeval_zero' (A := ℂ) (minpoly ℚ x)
    rw [hz, map_eq_zero, minpoly.coeff_zero_eq_zero hxi] at h0
    exact hx h0

/-- The global dimension `2 + φ = (5 + √5) / 2` of the Fibonacci category, for `φ` the golden
ratio, is totally positive: its conjugate is `2 + ψ = (5 - √5) / 2`. -/
theorem isTotallyPositive_two_add_goldenRatio : IsTotallyPositiveB (2 + Real.goldenRatio) := by
  intro z hz
  rcases MinpolyRoots.eq_of_aeval_minpoly_two_add_goldenRatio hz with h | h
  · exact ⟨2 + Real.goldenRatio, by linarith [Real.goldenRatio_pos], h⟩
  · exact ⟨2 + Real.goldenConj, by linarith [Real.neg_one_lt_goldenConj], h⟩

/-- The golden ratio is positive but not totally positive: its conjugate is negative. -/
theorem not_isTotallyPositive_goldenRatio : ¬ IsTotallyPositiveB Real.goldenRatio := by
  intro h
  obtain ⟨r, hr, h1⟩ := h _ MinpolyRoots.aeval_goldenConj_minpoly_goldenRatio
  have h2 : Real.goldenConj = r := Complex.ofReal_injective h1
  linarith [Real.goldenConj_neg]

/-- The imaginary unit is not totally positive: its conjugates are not real. -/
theorem not_isTotallyPositive_I : ¬ IsTotallyPositiveB Complex.I := by
  intro h
  obtain ⟨r, -, h1⟩ := h.exists_pos_eq
  have h2 := congrArg Complex.im h1
  rw [Complex.I_im, Complex.ofReal_im] at h2
  exact one_ne_zero h2

end
