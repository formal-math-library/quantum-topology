/-
The index of a unitary matrix along a transvection.
-/
import Canon.Lemmas.Walker.Turning.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The index of a unitary matrix along a transvection

A Lagrangian subspace, the graph of the unitary matrix `U`, is moved by the transvections along the
multiples `r` of a null vector.  The graphs stay graphs of unitary matrices, which differ from `U`
by the rotation of one vector; it runs once round the circle when `r` runs from `-∞` to `∞`.  New
fixed vectors appear for at most one `r`, and there the index changes by one.

## Main results

* `ComparisonTheorems.Walker.eq_of_not_isFixedProjection`: new fixed vectors appear for one angle only.
* `ComparisonTheorems.Walker.add_cornerAngle_unitaryReflection`: the index along a rotation of one vector.
* `ComparisonTheorems.Walker.subsingleton_not_isFixedProjection`: the same for transvections.
* `ComparisonTheorems.Walker.add_cornerAngle_transvection`: the index along a transvection.
-/

open Matrix
open scoped ComplexConjugate ComplexOrder

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix that multiplies the vector `d` by `z` and fixes the orthogonal vectors. -/
def complexReflection (d : n → ℂ) (z : ℂ) : Matrix n n ℂ :=
  1 + ((z - 1) / (star d ⬝ᵥ d)) • vecMulVec d (star d)

/-- The determinant of a reflection. -/
theorem det_complexReflection {d : n → ℂ} (hd : d ≠ 0) (z : ℂ) :
    (complexReflection d z).det = z := by
  have h : star d ⬝ᵥ d ≠ 0 := mt dotProduct_star_self_eq_zero.1 hd
  rw [complexReflection, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  ring

/-- Reflections along the same vector. -/
theorem complexReflection_mul {d : n → ℂ} (hd : d ≠ 0) (z w : ℂ) :
    complexReflection d z * complexReflection d w = complexReflection d (z * w) := by
  have h : star d ⬝ᵥ d ≠ 0 := mt dotProduct_star_self_eq_zero.1 hd
  have h1 : vecMulVec d (star d) * vecMulVec d (star d) =
      (star d ⬝ᵥ d) • vecMulVec d (star d) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [complexReflection, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    h1, smul_smul]
  rw [add_assoc, smul_add, smul_smul, ← add_smul, ← add_smul]
  congr 2
  field_simp
  ring

/-- The adjoint of a reflection. -/
theorem conjTranspose_complexReflection (d : n → ℂ) (z : ℂ) :
    (complexReflection d z)ᴴ = complexReflection d (star z) := by
  have h1 : star (star d ⬝ᵥ d) = star d ⬝ᵥ d := (star_dotProduct d d).symm
  rw [complexReflection, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star, star_div₀, h1, star_sub, star_one, complexReflection]

/-- For `z` on the circle, this matrix is unitary. -/
def unitaryReflection (d : n → ℂ) (hd : d ≠ 0) (z : Circle) : unitaryGroup n ℂ :=
  ⟨complexReflection d z, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_complexReflection,
      complexReflection_mul hd]
    have : star (z : ℂ) * z = 1 := by
      simp [← Complex.normSq_eq_conj_mul_self]
    rw [this]
    simp [complexReflection]⟩

/-- The reflection depends continuously on the angle. -/
theorem continuous_unitaryReflection (d : n → ℂ) (hd : d ≠ 0) :
    Continuous (unitaryReflection d hd) := by
  refine Continuous.subtype_mk ?_ _
  unfold complexReflection
  fun_prop

/-- The determinant after a reflection. -/
theorem unitaryDet_unitaryReflection_mul (d : n → ℂ) (hd : d ≠ 0) (z : Circle)
    (U : unitaryGroup n ℂ) : unitaryDet (unitaryReflection d hd z * U) = z * unitaryDet U := by
  refine Subtype.ext ?_
  change (complexReflection d z * U.1).det = z * U.1.det
  rw [det_mul, det_complexReflection hd]

/-- A reflection can create fixed vectors for one angle only. -/
theorem eq_of_not_isFixedProjection {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) {d : n → ℂ} (hd : d ≠ 0) (hPd : P *ᵥ d = 0) {z w : Circle}
    (hz : ¬IsFixedProjection (unitaryReflection d hd z * U).1 P)
    (hw : ¬IsFixedProjection (unitaryReflection d hd w * U).1 P) : z = w := by
  obtain ⟨hP, hPP, hUP, hu⟩ := h
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hdP : star d ᵥ* P = 0 := by
    have := congrArg star hPd
    rwa [star_mulVec, hP.eq, star_zero] at this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ z : Circle, ¬IsFixedProjection (unitaryReflection d hd z * U).1 P →
      1 + ((z : ℂ) - 1) * κ = 0 := by
    refine ⟨(star d ᵥ* U.1) ⬝ᵥ ((U.1 - 1 + P)⁻¹ *ᵥ d) / (star d ⬝ᵥ d), fun z hz => ?_⟩
    by_contra hne
    refine hz ⟨hP, hPP, ?_, ?_⟩
    · change complexReflection d z * U.1 * P = P
      rw [Matrix.mul_assoc, hUP, complexReflection, add_mul, one_mul, smul_mul_assoc,
        vecMulVec_mul, hdP, vecMulVec_zero, smul_zero, add_zero]
    · rw [Matrix.isUnit_iff_isUnit_det]
      have e : (unitaryReflection d hd z * U).1 - 1 + P =
          (U.1 - 1 + P) + vecMulVec (((z - 1 : ℂ) / (star d ⬝ᵥ d)) • d) (star d ᵥ* U.1) := by
        change complexReflection d z * U.1 - 1 + P = _
        rw [complexReflection, add_mul, one_mul, smul_mul_assoc, vecMulVec_mul, smul_vecMulVec]
        abel
      rw [e, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hd1]
      refine hd1.mul (isUnit_iff_ne_zero.2 ?_)
      rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, ← replicateRow_vecMul,
        replicateRow_mul_replicateCol_apply, ← dotProduct_mulVec, mulVec_smul, dotProduct_smul,
        smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
      exact hne
  have h1 := hκ z hz
  have h2 := hκ w hw
  have h3 : κ ≠ 0 := fun h => by simp [h] at h1
  refine Subtype.ext (mul_right_cancel₀ h3 ?_)
  linear_combination h1 - h2

/-- Angles that differ by less than a turn are equal if they give the same point of the circle. -/
theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t))
    (h1 : |s - t| < 1) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h2 : s = t + m := by
    have := Real.pi_ne_zero
    exact mul_left_cancel₀ (a := 2 * Real.pi) (by positivity) (by linear_combination hm)
  rw [h2, add_sub_cancel_left] at h1
  have h3 : |m| < 1 := by exact_mod_cast h1
  rw [h2, Int.abs_lt_one_iff.1 h3, Int.cast_zero, add_zero]

/-- **The index jumps when a fixed vector appears.**  The matrices in the statement are obtained
from `U` by multiplying a vector `d` by `exp (2πi t)`. -/
theorem add_cornerAngle_unitaryReflection {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) {d : n → ℂ} (hd : d ≠ 0) (hPd : P *ᵥ d = 0) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t < 1)
    (ht : IsFixedProjection
      (unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U).1 P) :
    t + cornerAngle (unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U) P =
      cornerAngle U P + {s ∈ Set.Ioo 0 t | ¬IsFixedProjection
        (unitaryReflection d hd (Circle.exp (2 * Real.pi * s)) * U).1 P}.ncard := by
  set V : ℝ → unitaryGroup n ℂ := fun t =>
    unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U with hV
  have hVc : Continuous V := ((continuous_unitaryReflection d hd).comp (by fun_prop)).mul
    continuous_const
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (unitaryDet U)
  have hone : ∀ k : ℤ, V k = U := fun k => by
    have h1 : Circle.exp (2 * Real.pi * k) = 1 := Circle.exp_eq_one.2 ⟨k, by ring⟩
    refine Subtype.ext ?_
    change complexReflection d (Circle.exp (2 * Real.pi * k)) * U.1 = U.1
    rw [h1]
    simp [complexReflection]
  have hbad : ∀ {r s : ℝ}, ¬IsFixedProjection (V r).1 P → ¬IsFixedProjection (V s).1 P →
      |r - s| < 1 → r = s := fun hr hs => eq_of_exp_eq (eq_of_not_isFixedProjection h hd hPd hr hs)
  have key : ∀ {a b : ℝ}, a ≤ b → (∀ r ∈ Set.Icc a b, IsFixedProjection (V r).1 P) →
      a + cornerAngle (V a) P = b + cornerAngle (V b) P := fun {a b} hab hr => by
    have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have := (isLocallyConstant_index (X := Set.Icc a b) (U := fun r => V r) (P := fun _ => P)
      (θ := fun r => r + θ / (2 * Real.pi)) (by fun_prop) continuous_const (fun r => hr r r.2)
      (by fun_prop) fun r => ?_).apply_eq_of_preconnectedSpace ⟨a, Set.left_mem_Icc.2 hab⟩
        ⟨b, Set.right_mem_Icc.2 hab⟩
    · dsimp only at this
      linarith
    · rw [unitaryDet_unitaryReflection_mul, ← hθ, ← Circle.exp_add]
      congr 1
      have := Real.pi_ne_zero
      field_simp
  by_cases hs : ∃ s ∈ Set.Ioo 0 t, ¬IsFixedProjection (V s).1 P
  · obtain ⟨s, hs, hs'⟩ := hs
    have e : {s ∈ Set.Ioo 0 t | ¬IsFixedProjection (V s).1 P} = {s} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hs, hs'⟩, fun r hr => hbad hr.2 hs' ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hr.1.1, hr.1.2, hs.1, hs.2]
    rw [e, Set.ncard_singleton, key h1.le fun r hr => ?_]
    · have := hone 1
      rw [Int.cast_one] at this
      rw [this]
      push_cast
      ring
    · by_contra hr'
      have := hbad hr' hs' (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, hs.1, hs.2])
      linarith [hr.1, hs.2]
  · push Not at hs
    have e : {s ∈ Set.Ioo 0 t | ¬IsFixedProjection (V s).1 P} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun s h => h.2 (hs s h.1)
    have h00 := hone 0
    rw [Int.cast_zero] at h00
    rw [e, Set.ncard_empty, ← key h0 fun r hr => ?_, h00]
    · simp
    · rcases hr.1.eq_or_lt with rfl | hr1
      · rwa [h00]
      rcases hr.2.eq_or_lt with rfl | hr2
      · exact ht
      exact hs r ⟨hr1, hr2⟩

/-- The graph of a unitary matrix `U`, moved by the transvection along the null vector `(p, q)`, is
the graph of `U` followed by a reflection. -/
theorem eq_complexReflection_mul {U V : Matrix n n ℂ} (hU : Uᴴ * U = 1) {p q : n → ℂ}
    (hpq : star p ⬝ᵥ p = star q ⬝ᵥ q) (hd : q - U *ᵥ p ≠ 0) {r : ℝ} {w : ℂ}
    (hw : w = 1 + Complex.I * r * (star p ⬝ᵥ p - star q ⬝ᵥ (U *ᵥ p))) (hw0 : w ≠ 0)
    (hV : ∀ x, V *ᵥ (x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U *ᵥ x))) • p) =
      U *ᵥ x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U *ᵥ x))) • q) :
    V = complexReflection (q - U *ᵥ p) (star w / w) * U := by
  have hd0 : star (q - U *ᵥ p) ⬝ᵥ (q - U *ᵥ p) ≠ 0 := mt dotProduct_star_self_eq_zero.1 hd
  have h1 : ∀ x, star (U *ᵥ p) ⬝ᵥ (U *ᵥ x) = star p ⬝ᵥ x := fun x => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have h2 : star w - w = -(Complex.I * r * (star (q - U *ᵥ p) ⬝ᵥ (q - U *ᵥ p))) := by
    have h3 : star (star q ⬝ᵥ (U *ᵥ p)) = star (U *ᵥ p) ⬝ᵥ q := (star_dotProduct _ _).symm
    have h4 : star (star p ⬝ᵥ p) = star p ⬝ᵥ p := (star_dotProduct p p).symm
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, hw]
    simp only [star_add, star_mul', star_one, star_sub, h3, h4]
    have h5 : star Complex.I = -Complex.I := Complex.conj_I
    have h6 : star (r : ℂ) = r := Complex.conj_ofReal r
    rw [h5, h6]
    linear_combination -(Complex.I * r) * hpq
  suffices h : ∀ y, V *ᵥ y = (complexReflection (q - U *ᵥ p) (star w / w) * U) *ᵥ y from
    Matrix.ext_of_mulVec_single fun i => h _
  intro y
  -- the vector that the transvection moves to the graph of `V` over `y`
  obtain ⟨x, hx⟩ : ∃ x, y = x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U *ᵥ x))) • p := by
    refine ⟨y - (Complex.I * r * (star p ⬝ᵥ y - star q ⬝ᵥ (U *ᵥ y)) / w) • p, ?_⟩
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      sub_add, ← sub_smul]
    have : Complex.I * r * (star p ⬝ᵥ y - star q ⬝ᵥ (U *ᵥ y)) / w * w =
        Complex.I * r * (star p ⬝ᵥ y - star q ⬝ᵥ (U *ᵥ y)) := div_mul_cancel₀ _ hw0
    generalize Complex.I * r * (star p ⬝ᵥ y - star q ⬝ᵥ (U *ᵥ y)) / w = c at this ⊢
    rw [hw] at this
    simp only [smul_eq_mul]
    have h0 : c - Complex.I * r * (star p ⬝ᵥ y - c * star p ⬝ᵥ p -
        (star q ⬝ᵥ (U *ᵥ y) - c * star q ⬝ᵥ (U *ᵥ p))) = 0 := by
      linear_combination this
    rw [h0, zero_smul, sub_zero]
  have h3 : star (q - U *ᵥ p) ⬝ᵥ (U *ᵥ x) = -(star p ⬝ᵥ x - star q ⬝ᵥ (U *ᵥ x)) := by
    rw [star_sub, sub_dotProduct, h1]
    ring
  have h4 : star (q - U *ᵥ p) ⬝ᵥ (U *ᵥ p) = -(star p ⬝ᵥ p - star q ⬝ᵥ (U *ᵥ p)) := by
    rw [star_sub, sub_dotProduct, h1]
    ring
  rw [hx, hV, ← mulVec_mulVec, mulVec_add, mulVec_smul, complexReflection, add_mulVec, one_mulVec,
    smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul, h3, h4]
  generalize star p ⬝ᵥ x - star q ⬝ᵥ (U *ᵥ x) = ℓ
  have h5 : (star w / w - 1) / (star (q - U *ᵥ p) ⬝ᵥ (q - U *ᵥ p)) =
      -(Complex.I * r) / w := by
    field_simp
    linear_combination h2
  rw [h5, op_smul_eq_smul, smul_smul]
  have h6 : -(Complex.I * r) / w * (-ℓ + (Complex.I * r * ℓ) •
      -(star p ⬝ᵥ p - star q ⬝ᵥ (U *ᵥ p))) = Complex.I * r * ℓ := by
    rw [smul_eq_mul]
    field_simp
    rw [hw]
    ring
  rw [h6, smul_sub]
  module

/-- A point of the circle that runs once around it, up to a factor. -/
theorem exists_exp_arctan {μ : ℂ} (hμ : 0 < μ.re) : ∃ x : ℝ → ℝ, Continuous x ∧ StrictMono x ∧
    ∀ r s : ℝ, star (1 + Complex.I * r * μ) / (1 + Complex.I * r * μ) =
      Circle.exp (2 * (Real.arctan (x s) - Real.arctan (x r))) *
        (star (1 + Complex.I * s * μ) / (1 + Complex.I * s * μ)) := by
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  have hn : 0 < Complex.normSq μ := Complex.normSq_pos.2 hμ0
  refine ⟨fun r => (r * Complex.normSq μ - μ.im) / μ.re, by fun_prop, fun r s hrs => ?_, ?_⟩
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_right hrs hn) _) hμ
  set x : ℝ → ℝ := fun r => (r * Complex.normSq μ - μ.im) / μ.re with hx
  have hs0 : star μ ≠ 0 := star_ne_zero.2 hμ0
  have key : ∀ r : ℝ, ∃ ρ : ℝ, ρ ≠ 0 ∧ 1 + Complex.I * r * μ =
      μ.re / star μ * (ρ * Complex.exp (Real.arctan (x r) * Complex.I)) := fun r => by
    refine ⟨√(1 + x r ^ 2), by positivity, ?_⟩
    have h1 : (√(1 + x r ^ 2) : ℂ) * Complex.exp (Real.arctan (x r) * Complex.I) =
        1 + x r * Complex.I := by
      have h2 : √(1 + x r ^ 2) ≠ 0 := by positivity
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
        Real.sin_arctan]
      have h3 : (√(1 + x r ^ 2) : ℂ) ≠ 0 := by exact_mod_cast h2
      push_cast
      field_simp
    have h4 : (μ.re : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have h5 : (Complex.normSq μ : ℂ) = star μ * μ := Complex.normSq_eq_conj_mul_self
    have h6 : star μ = μ.re - μ.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h1, hx]
    push_cast
    field_simp
    rw [h5]
    linear_combination h6
  have h7 : ∀ r : ℝ, star (1 + Complex.I * r * μ) / (1 + Complex.I * r * μ) =
      star μ / μ * Complex.exp (-(2 * Real.arctan (x r)) * Complex.I) := fun r => by
    obtain ⟨ρ, hρ, h8⟩ := key r
    have h9 : star (Complex.exp (Real.arctan (x r) * Complex.I)) =
        (Complex.exp (Real.arctan (x r) * Complex.I))⁻¹ := by
      change conj _ = _
      rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_neg]
    have h10 : Complex.exp (-(2 * Real.arctan (x r)) * Complex.I) =
        (Complex.exp (Real.arctan (x r) * Complex.I))⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h11 := Complex.exp_ne_zero (Real.arctan (x r) * Complex.I)
    have h12 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
    have h13 : (μ.re : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have h14 : star (ρ : ℂ) = ρ := Complex.conj_ofReal ρ
    have h15 : star (μ.re : ℂ) = μ.re := Complex.conj_ofReal μ.re
    rw [h8, h10]
    simp only [star_mul', star_div₀, star_star, h9, h14, h15]
    field_simp
  intro r s
  rw [h7, h7, Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The graphs `V r` of `U`, moved by the transvections along the multiples `r` of the null vector
`(p, q)`: either nothing moves, or one vector is turned. -/
theorem eq_or_exists_unitaryReflection {U : unitaryGroup n ℂ} {p q : n → ℂ}
    (hpq : star p ⬝ᵥ p = star q ⬝ᵥ q) {V : ℝ → unitaryGroup n ℂ}
    (hV : ∀ (r : ℝ) x, (V r).1 *ᵥ (x + (Complex.I * r *
      (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • p) =
        U.1 *ᵥ x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • q)
    {P : Matrix n n ℂ} (hP : P *ᵥ p = P *ᵥ q) {s : ℝ} (hs : IsFixedProjection (V s).1 P) :
    (∀ r, V r = V s) ∨ ∃ (d : n → ℂ) (hd : d ≠ 0) (t : ℝ → ℝ), P *ᵥ d = 0 ∧ Continuous t ∧
      StrictAnti t ∧ t s = 0 ∧ (∀ r r', |t r - t r'| < 1) ∧
        ∀ r, V r = unitaryReflection d hd (Circle.exp (2 * Real.pi * t r)) * V s := by
  have hU : (U.1)ᴴ * U.1 = 1 := (mem_unitaryGroup_iff').1 U.2
  have h1 : ∀ x, star (U.1 *ᵥ p) ⬝ᵥ (U.1 *ᵥ x) = star p ⬝ᵥ x := fun x => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  by_cases hd : q - U.1 *ᵥ p = 0
  · have e : ∀ r, V r = U := fun r => Subtype.ext <| Matrix.ext_of_mulVec_single fun i => by
      have h2 := hV r (Pi.single i 1)
      rwa [sub_eq_zero.1 hd, h1, sub_self, mul_zero, zero_smul, zero_smul, add_zero,
        add_zero] at h2
    exact Or.inl fun r => (e r).trans (e s).symm
  right
  set μ := star p ⬝ᵥ p - star q ⬝ᵥ (U.1 *ᵥ p) with hμ
  have hre : 0 < μ.re := by
    have h2 : star (q - U.1 *ᵥ p) ⬝ᵥ (q - U.1 *ᵥ p) = μ + star μ := by
      have h3 : star (star q ⬝ᵥ (U.1 *ᵥ p)) = star (U.1 *ᵥ p) ⬝ᵥ q := (star_dotProduct _ _).symm
      have h4 : star (star p ⬝ᵥ p) = star p ⬝ᵥ p := (star_dotProduct p p).symm
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, hμ, star_sub, h3, h4]
      linear_combination -hpq
    have h5 := dotProduct_star_self_pos_iff.2 hd
    rw [h2] at h5
    simpa using (Complex.lt_def.1 h5).1
  have hw0 : ∀ r : ℝ, 1 + Complex.I * r * μ ≠ 0 := fun r h => by
    have h2 := congrArg Complex.im h
    have h3 := congrArg Complex.re h
    simp at h2 h3
    rcases h2 with h2 | h2
    · simp [h2] at h3
    · exact hre.ne' h2
  obtain ⟨x, hx, hx', hxe⟩ := exists_exp_arctan hre
  refine ⟨_, hd, fun r => (Real.arctan (x s) - Real.arctan (x r)) / Real.pi, ?_, by fun_prop,
    fun r r' h => ?_, by simp, fun r r' => ?_, fun r => Subtype.ext ?_⟩
  · have h2 : P * U.1 = P := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have h3 := congrArg (P *ᵥ ·) (hV s (Pi.single i 1))
      simp only [mulVec_mulVec, mul_eq_of_isHermitian hs.1 hs.2.2.1, mulVec_add, mulVec_smul,
        hP] at h3
      exact (add_right_cancel h3).symm
    rw [mulVec_sub, mulVec_mulVec, h2, hP, sub_self]
  · exact div_lt_div_of_pos_right (sub_lt_sub_left (Real.arctan_strictMono (hx' h)) _) Real.pi_pos
  · rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_lt]
    constructor <;> linarith [Real.arctan_lt_pi_div_two (x r), Real.neg_pi_div_two_lt_arctan (x r),
      Real.arctan_lt_pi_div_two (x r'), Real.neg_pi_div_two_lt_arctan (x r')]
  · change (V r).1 = complexReflection (q - U.1 *ᵥ p) _ * (V s).1
    rw [eq_complexReflection_mul hU hpq hd rfl (hw0 r) (hV r),
      eq_complexReflection_mul hU hpq hd rfl (hw0 s) (hV s), ← Matrix.mul_assoc,
      complexReflection_mul hd, hxe r s]
    congr 3
    rw [Circle.coe_exp, Circle.coe_exp]
    congr 2
    have := Real.pi_ne_zero
    push_cast
    field_simp

/-- New fixed vectors appear for at most one parameter of a transvection. -/
theorem subsingleton_not_isFixedProjection {U : unitaryGroup n ℂ} {p q : n → ℂ}
    (hpq : star p ⬝ᵥ p = star q ⬝ᵥ q) {V : ℝ → unitaryGroup n ℂ}
    (hV : ∀ (r : ℝ) x, (V r).1 *ᵥ (x + (Complex.I * r *
      (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • p) =
        U.1 *ᵥ x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • q)
    {P : Matrix n n ℂ} (hP : P *ᵥ p = P *ᵥ q) {s : ℝ} (hs : IsFixedProjection (V s).1 P) :
    {r | ¬IsFixedProjection (V r).1 P}.Subsingleton := by
  intro r hr r' hr'
  obtain h | ⟨d, hd, t, hPd, -, hta, -, ht1, htV⟩ := eq_or_exists_unitaryReflection hpq hV hP hs
  · exact absurd hs (h r ▸ hr)
  · refine hta.injective (eq_of_exp_eq (eq_of_not_isFixedProjection hs hd hPd ?_ ?_) (ht1 r r'))
    · rwa [← htV]
    · rwa [← htV]

/-- **The index along a transvection.**  The graph of `V r` is that of `U`, moved by the
transvection along `r` times the null vector `(p, q)`.  The index, which is the continuous argument
of `det (V r)` plus the angle at the corner, decreases by the number of parameters for which new
fixed vectors appear. -/
theorem add_cornerAngle_transvection {U : unitaryGroup n ℂ} {p q : n → ℂ}
    (hpq : star p ⬝ᵥ p = star q ⬝ᵥ q) {V : ℝ → unitaryGroup n ℂ}
    (hV : ∀ (r : ℝ) x, (V r).1 *ᵥ (x + (Complex.I * r *
      (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • p) =
        U.1 *ᵥ x + (Complex.I * r * (star p ⬝ᵥ x - star q ⬝ᵥ (U.1 *ᵥ x))) • q)
    {P : Matrix n n ℂ} (hP : P *ᵥ p = P *ᵥ q) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hdet : ∀ r, unitaryDet (V r) = Circle.exp (2 * Real.pi * θ r)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (h₁ : IsFixedProjection (V r₁).1 P) (h₂ : IsFixedProjection (V r₂).1 P) :
    θ r₁ + cornerAngle (V r₁) P = θ r₂ + cornerAngle (V r₂) P +
      {r ∈ Set.Ioo r₁ r₂ | ¬IsFixedProjection (V r).1 P}.ncard := by
  obtain e | ⟨d, hd, t, hPd, htc, hta, ht2, ht1, htV⟩ :=
    eq_or_exists_unitaryReflection hpq hV hP h₂
  · have e' : {r ∈ Set.Ioo r₁ r₂ | ¬IsFixedProjection (V r).1 P} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun r hr => hr.2 (by rwa [e])
    rw [e', Set.ncard_empty, Nat.cast_zero, add_zero]
    exact (isLocallyConstant_index (U := V) (P := fun _ => P)
      (by rw [show V = fun _ => V r₂ from funext e]; exact continuous_const) continuous_const
      (fun r => by rwa [e]) hθ hdet).apply_eq_of_preconnectedSpace r₁ r₂
  · have key := add_cornerAngle_unitaryReflection h₂ hd hPd (t := t r₁) (ht2 ▸ hta.antitone h)
      (by simpa [ht2] using (le_abs_self _).trans_lt (ht1 r₁ r₂)) (by rwa [← htV])
    have hθ' : θ r₁ - t r₁ = θ r₂ - t r₂ := by
      have h2 := (isLocallyConstant_of_exp_sq_eq_one (f := fun r => θ r - t r - θ r₂)
        (by fun_prop) fun r => ?_).apply_eq_of_preconnectedSpace r₁ r₂
      · linarith
      · have h3 := congrArg unitaryDet (htV r)
        rw [unitaryDet_unitaryReflection_mul, hdet, hdet, ← Circle.exp_add,
          Circle.exp_eq_exp] at h3
        obtain ⟨m, hm⟩ := h3
        rw [← Circle.exp_nsmul, Circle.exp_eq_one]
        refine ⟨2 * m, ?_⟩
        push_cast
        rw [nsmul_eq_mul]
        push_cast
        linear_combination 2 * hm
    have hset : {s ∈ Set.Ioo 0 (t r₁) | ¬IsFixedProjection (unitaryReflection d hd
        (Circle.exp (2 * Real.pi * s)) * V r₂).1 P} =
        t '' {r ∈ Set.Ioo r₁ r₂ | ¬IsFixedProjection (V r).1 P} := by
      ext s
      constructor
      · rintro ⟨hs, hs'⟩
        obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo' h htc.continuousOn (ht2 ▸ hs)
        exact ⟨r, ⟨hr, by rwa [htV]⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hr'⟩, rfl⟩
        exact ⟨⟨ht2 ▸ hta hr.2, hta hr.1⟩, by rwa [← htV]⟩
    rw [hset, Set.ncard_image_of_injective _ hta.injective, ← htV] at key
    rw [ht2] at hθ'
    linarith

end ComparisonTheorems.Walker

end
