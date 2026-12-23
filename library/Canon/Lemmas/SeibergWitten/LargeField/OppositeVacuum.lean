/-
Vacua and the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Flow
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuum

/-!
# Vacua in the opposite frame

A vacuum of a field is one in the opposite frame, too: the one-form has the opposite components, and
the spinor stays the same.  So the curvature of the vacua stays the same.

## Main result

* `SeibergWitten.LargeField.IsVacuumData.opposite`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MonopoleFloer Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}

/-- A vacuum in the opposite frame. -/
theorem IsVacuumAt.opposite (h : AreOpposite e e' u u' 0 0) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsVacuumAt he u v x y) : IsVacuumAt he' u' v (oppositeField x) y where
  isSmoothField := ⟨hx.isSmoothField.1.neg, hx.isSmoothField.2⟩
  spinorVector_eq := by
    rw [h.direction he he']
    exact hx.spinorVector_eq
  dirac_eq_zero := hx.dirac_eq_zero.mono fun z hz => neg_eq_zero.1 <|
    (congrFun (h.diracOperator he he' x.1 x.2) z).trans ((neg_neg _).trans hz)

/-- The curvature of the vacua in the opposite frame is the same. -/
theorem IsVacuumData.opposite (h : AreOpposite e e' u u' 0 0) {A : Y → Fin 3 → ℝ}
    {τ : Y → Fin 3 → Fin 3 → ℝ} (hA : IsVacuumData he u v A τ) :
    IsVacuumData he' u' v A (-τ) where
  starCurvature_eq {x} y hy hx := by
    rw [← hA.starCurvature_eq hy (hx.opposite h.symm)]
    exact (congrFun (h.symm.starCurvature he' he x.1) y).symm
  inner_eq {x} y hy hx j k := by
    have h1 := h.spinorDeriv he he' y (-x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j
    have h2 : (fun i => frameDeriv e' i x.2 y) = -fun i => frameDeriv e i x.2 y :=
      funext fun i => h.frameDeriv i x.2 y
    rw [neg_neg, ← h2] at h1
    rw [h1, mul_neg, inner_neg_right]
    exact congrArg Neg.neg (hA.inner_eq hy (hx.opposite h.symm) j k)

end SeibergWitten.LargeField
