/-
The solid tori of a sum at two balls in coordinates centred at its two points.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.SideDiffeo
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumBand
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling

/-!
# Solid tori centred at a point

A solid torus of a tube, read on the circle times the plane with angle `0` at a given parameter,
and the rules of the inversion of balls.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.tubeMap`: the solid torus.
* `SeibergWitten.TorsionSide.BallCut.coreTurn`: the turn along the core.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

theorem sizeSq_eq_zero_iff {X : ℝ × ℂ} : sizeSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have h' : X.1 ^ 2 + ‖X.2‖ ^ 2 = 0 := h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h'
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
      (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  · rintro rfl
    simp [sizeSq]

theorem sizeSq_nonneg (X : ℝ × ℂ) : 0 ≤ sizeSq X :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sizeSq_invertBall (X : ℝ × ℂ) : sizeSq (invertBall X) = (sizeSq X)⁻¹ := by
  rw [invertBall, sizeSq_smul,
    show sizeSq ((-X.1, X.2) : ℝ × ℂ) = sizeSq X by simp [sizeSq], sq, mul_assoc]
  rcases eq_or_ne (sizeSq X) 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

theorem invertBall_invertBall (X : ℝ × ℂ) : invertBall (invertBall X) = X := by
  rcases eq_or_ne (sizeSq X) 0 with h | h
  · simp [invertBall, sizeSq_eq_zero_iff.1 h]
  · rw [invertBall, sizeSq_invertBall, inv_inv, invertBall]
    have h' : (sizeSq X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
    ext1 <;> simp <;> field_simp

theorem invertBall_smul {t : ℝ} (ht : t ≠ 0) (X : ℝ × ℂ) :
    invertBall (t • X) = t⁻¹ • invertBall X := by
  rw [invertBall, invertBall, sizeSq_smul, smul_smul,
    show ((-(t • X).1, (t • X).2) : ℝ × ℂ) = t • ((-X.1, X.2) : ℝ × ℂ) by simp, smul_smul]
  congr 1
  rw [mul_inv, sq]
  field_simp

/-- The turn along the core by a given angle. -/
def coreTurn (e : Circle) :
    (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
  ({ toEquiv := Equiv.mulLeft e
     contMDiff_toFun := contMDiff_mul_left
     contMDiff_invFun := contMDiff_mul_left } : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle).prodCongr
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞)

theorem coreTurn_apply (e : Circle) (p : Circle × ℂ) : coreTurn e p = (e * p.1, p.2) :=
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The solid torus of a component, the angle counted from the parameter `b`. -/
def tubeMap (T : Tube L) (i : Fin n) (b : ℝ) (q : Circle × ℂ) : M :=
  T i (Complex.arg ((Circle.exp b * q.1 : Circle) : ℂ), q.2)

theorem tubeMap_exp (T : Tube L) (i : Fin n) (b t : ℝ) (w : ℂ) :
    tubeMap T i b (Circle.exp t, w) = T i (b + t, w) := by
  rw [tubeMap, ← Circle.exp_add]
  exact T.apply_arg_exp i (b + t) w

theorem ballChart_eq_tubeMap (T : Tube L) (i : Fin n) (b δ : ℝ) (X : ℝ × ℂ) :
    ballChart T i b δ X = tubeMap T i b (chartBall δ X) :=
  (tubeMap_exp T i b _ _).symm

theorem tubeMap_eq_iff (T : Tube L) {i j : Fin n} {b : ℝ} {p q : Circle × ℂ} :
    tubeMap T i b p = tubeMap T j b q ↔ i = j ∧ p = q := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain ⟨hi, hw, m, hm⟩ := T.injective h
  refine ⟨hi, Prod.ext (mul_left_cancel (a := Circle.exp b) ?_) hw⟩
  rw [← Circle.exp_arg (Circle.exp b * p.1), ← Circle.exp_arg (Circle.exp b * q.1)]
  exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩

theorem comp_eq_of_tubeMap_eq (T : Tube L) {i j : Fin n} {b b' : ℝ} {p q : Circle × ℂ}
    (h : tubeMap T i b p = tubeMap T j b' q) : i = j :=
  (T.injective h).1

theorem range_tubeMap (T : Tube L) (i : Fin n) (b : ℝ) : range (tubeMap T i b) = range (T i) := by
  refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, rfl⟩) ?_
  rintro _ ⟨⟨t, w⟩, rfl⟩
  exact ⟨(Circle.exp (t - b), w), by rw [tubeMap_exp, add_sub_cancel]⟩

theorem isLocalDiffeomorph_tubeMap [IsManifold (𝓡 3) ∞ M] (T : Tube L) (i : Fin n) (b : ℝ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubeMap T i b) := fun q => by
  have : T2Space M := L.t2Space
  exact IsLocalDiffeomorphAt.comp (𝓡 3) M ((coreTurn (Circle.exp b)).isLocalDiffeomorph q)
    (isLocalDiffeomorph_apply_arg T i _)

end SeibergWitten.TorsionSide.BallCut

end
