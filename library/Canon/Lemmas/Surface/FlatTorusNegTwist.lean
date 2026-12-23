/-
Minus the Dehn twist of the flat torus: a linear diffeomorphism with four fixed points that is
not an involution.
-/
import Canon.Lemmas.Surface.FlatTorusClass

/-!
# Minus the Dehn twist of the flat torus

The matrix `-T` of `SL(2, ℤ)`, with rows `(-1, -1)` and `(0, -1)`, is minus the matrix of the Dehn
twist.  Its linear diffeomorphism of the flat torus `ℝ² / ℤ²` has exactly four fixed points, as
many as the map `q ↦ -q`, but its square is the square of the Dehn twist and not the identity.

* `Surface.negTwistMatrix`: the matrix `-T`.
* `Surface.negTwistMatrix_mul_self_ne_one`: its square is not the identity matrix.
* `Surface.ncard_fixedPoints_flatSL_negTwistMatrix`: its linear diffeomorphism of the flat torus
  has exactly four fixed points.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace Surface

/-- Minus the matrix of the Dehn twist: the matrix of `SL(2, ℤ)` with rows `(-1, -1)` and
`(0, -1)`. -/
def negTwistMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, -1; 0, -1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `negTwistMatrix` is minus the matrix of the Dehn twist. -/
theorem negTwistMatrix_eq_neg : negTwistMatrix = -Torus.twistMatrix := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_neg]
  fin_cases i <;> fin_cases j <;> simp [negTwistMatrix, Torus.twistMatrix]

/-- The square of minus the matrix of the Dehn twist is not the identity matrix. -/
theorem negTwistMatrix_mul_self_ne_one : negTwistMatrix * negTwistMatrix ≠ 1 := by
  intro h
  have h1 : (negTwistMatrix * negTwistMatrix).1 0 1 =
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 1 := by rw [h]
  rw [Matrix.SpecialLinearGroup.coe_mul] at h1
  simp [negTwistMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- Minus the matrix of the Dehn twist is not the matrix `-1`. -/
theorem negTwistMatrix_ne_neg_one : negTwistMatrix ≠ -1 := by
  intro h
  apply negTwistMatrix_mul_self_ne_one
  rw [h]
  simp

/-- The monomial map of minus the matrix of the Dehn twist is `(z, w) ↦ (z⁻¹ * w⁻¹, w⁻¹)`. -/
theorem slDiffeo_negTwistMatrix_apply (x : Circle × Circle) :
    (Torus.slDiffeo torusOrientation negTwistMatrix : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1⁻¹ * x.2⁻¹, x.2⁻¹) := by
  rw [Torus.slDiffeo_apply]
  simp [negTwistMatrix]

/-- The point `i` of the circle. -/
def circleImag : Circle :=
  Circle.exp (Real.pi / 2)

/-- The point `i` of the circle is the complex number `i`. -/
theorem coe_circleImag : (circleImag : ℂ) = Complex.I := by
  rw [circleImag, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- On the circle, the elements of square `-1` are `i` and `-i`. -/
theorem circle_mul_self_eq_neg_one_iff (a : Circle) :
    a * a = -1 ↔ a = circleImag ∨ a = -circleImag := by
  constructor
  · intro h
    have h2 : (a : ℂ) * (a : ℂ) = -1 := by
      rw [← Circle.coe_mul, h]
      simp
    have h3 : ((a : ℂ) - Complex.I) * ((a : ℂ) + Complex.I) = 0 := by
      have hI := Complex.I_mul_I
      linear_combination h2 - hI
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (Circle.ext (by rw [coe_circleImag]; linear_combination h4))
    · refine Or.inr (Circle.ext ?_)
      have h5 : ((-circleImag : Circle) : ℂ) = -Complex.I := by
        rw [← coe_circleImag]
        simp
      rw [h5]
      linear_combination h4
  · have h0 : circleImag * circleImag = -1 := by
      apply Circle.ext
      rw [Circle.coe_mul, coe_circleImag, Complex.I_mul_I]
      simp
    rintro (rfl | rfl)
    · exact h0
    · rw [neg_mul_neg, h0]

/-- The four points `(±1, 1)` and `(±i, -1)` of the torus `S¹ × S¹`. -/
def negTwistPoint (s : Bool × Bool) : Circle × Circle :=
  if s.2 then (if s.1 then 1 else -1, 1) else (if s.1 then circleImag else -circleImag, -1)

/-- The four points `(±1, 1)` and `(±i, -1)` are distinct. -/
theorem negTwistPoint_injective : Function.Injective negTwistPoint := by
  have hne : (1 : Circle) ≠ -1 := fun h => Circle.neg_ne_self 1 h.symm
  have hne' : (-1 : Circle) ≠ 1 := fun h => hne h.symm
  have hi : circleImag ≠ -circleImag := fun h => Circle.neg_ne_self circleImag h.symm
  have hi' : -circleImag ≠ circleImag := fun h => hi h.symm
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [negTwistPoint]

/-- The fixed points of `(z, w) ↦ (z⁻¹ * w⁻¹, w⁻¹)` on the torus `S¹ × S¹` are the four points
`(±1, 1)` and `(±i, -1)`. -/
theorem fixedPoints_slDiffeo_negTwistMatrix :
    Function.fixedPoints
        (Torus.slDiffeo torusOrientation negTwistMatrix : Circle × Circle ≃ₜ Circle × Circle) =
      Set.range negTwistPoint := by
  ext ⟨a, b⟩
  constructor
  · intro h
    have h1 : (a⁻¹ * b⁻¹, b⁻¹) = (a, b) := (slDiffeo_negTwistMatrix_apply (a, b)).symm.trans h
    have hb := (circle_inv_eq_self_iff b).1 (congrArg Prod.snd h1)
    have ha : a⁻¹ * b⁻¹ = a := congrArg Prod.fst h1
    rcases hb with rfl | rfl
    · rw [inv_one, mul_one] at ha
      rcases (circle_inv_eq_self_iff a).1 ha with rfl | rfl
      · exact ⟨(true, true), rfl⟩
      · exact ⟨(false, true), rfl⟩
    · have h2 : a * a = -1 := by
        have h3 : a * (a⁻¹ * (-1 : Circle)⁻¹) = a * a := congrArg (fun z => a * z) ha
        rw [← h3, ← mul_assoc, mul_inv_cancel, one_mul, inv_neg, inv_one]
      rcases (circle_mul_self_eq_neg_one_iff a).1 h2 with rfl | rfl
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(false, false), rfl⟩
  · rintro ⟨⟨s, t⟩, h⟩
    change (Torus.slDiffeo torusOrientation negTwistMatrix : Circle × Circle ≃ₜ Circle × Circle)
      (a, b) = (a, b)
    rw [slDiffeo_negTwistMatrix_apply]
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases t
    · -- the points `(±i, -1)`
      have hb : b = -1 := by simpa [negTwistPoint] using h2.symm
      have ha : a * a = -1 := (circle_mul_self_eq_neg_one_iff a).2 (by
        cases s
        · exact Or.inr (by simpa [negTwistPoint] using h1.symm)
        · exact Or.inl (by simpa [negTwistPoint] using h1.symm))
      subst hb
      refine Prod.ext ?_ (by simp)
      change a⁻¹ * (-1 : Circle)⁻¹ = a
      rw [inv_neg, inv_one, mul_neg, mul_one, neg_eq_iff_eq_neg]
      exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, ha, neg_neg])
    · -- the points `(±1, 1)`
      have hb : b = 1 := by simpa [negTwistPoint] using h2.symm
      have ha : a⁻¹ = a := (circle_inv_eq_self_iff a).2 (by
        cases s
        · exact Or.inr (by simpa [negTwistPoint] using h1.symm)
        · exact Or.inl (by simpa [negTwistPoint] using h1.symm))
      subst hb
      refine Prod.ext ?_ (by simp)
      change a⁻¹ * (1 : Circle)⁻¹ = a
      rw [inv_one, mul_one, ha]

/-- **The linear diffeomorphism of minus the Dehn twist of the flat torus has exactly four fixed
points**, the classes of `(0, 0)`, `(1/2, 0)`, `(1/4, 1/2)` and `(3/4, 1/2)`. -/
theorem ncard_fixedPoints_flatSL_negTwistMatrix :
    (Function.fixedPoints ((flatSL negTwistMatrix :
      diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2)).ncard = 4 := by
  rw [coe_flatSL, ncard_fixedPoints_conjHomeo, fixedPoints_slDiffeo_negTwistMatrix,
    ← Set.image_univ, Set.ncard_image_of_injective _ negTwistPoint_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  rfl

end Surface
