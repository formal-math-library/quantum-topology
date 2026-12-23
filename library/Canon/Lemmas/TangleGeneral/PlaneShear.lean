import Canon.Lemmas.TangleGeneral.PlanePush

/-!
# Planes pushed along shears

Pushing a plane twice is pushing it along the composite, and a shear, the identity plus a
multiple of a map with square zero, is inverted by the opposite one.

## Main results

* `TangleGeneral.pushPlane_pushPlane`: composites.
* `TangleGeneral.injective_shear`: shears are injective.
* `TangleGeneral.shear_mul_shear_neg`: opposite shears are inverse.
-/

open ContinuousLinearMap

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℕ}

/-- **Pushing twice is pushing along the composite.** -/
theorem pushPlane_pushPlane {L L' : V →L[ℝ] V} (P : RealGrassmannian c V)
    (h : ∀ v, P.1 v = 0 → L v = 0 → v = 0) (h' : Function.Injective L')
    (hc : ∀ v, P.1 v = 0 → (L' * L) v = 0 → v = 0) :
    pushPlane L' (pushPlane L P h) (fun _ _ hv ↦ h' (hv.trans (map_zero L').symm)) =
      pushPlane (L' * L) P hc := by
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (pushPlane L' (pushPlane L P h) _).2.1 (pushPlane (L' * L) P hc).2.1).2 ?_)
  change (pushPlane L' (pushPlane L P h) _).toSubmodule = (pushPlane (L' * L) P hc).toSubmodule
  rw [toSubmodule_pushPlane, toSubmodule_pushPlane, toSubmodule_pushPlane,
    Submodule.orthogonal_orthogonal, ← Submodule.map_comp]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : E →L[ℝ] E}

/-- **Shears are injective.** -/
theorem injective_shear (hN : N * N = 0) (t : ℝ) : Function.Injective (1 + t • N : E →L[ℝ] E) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  simp only [add_apply, one_apply_eq_self, smul_apply] at hv
  have h := congrArg N hv
  rw [map_add, map_smul, show N (N v) = 0 from DFunLike.congr_fun hN v, smul_zero, add_zero,
    map_zero] at h
  rwa [h, smul_zero, add_zero] at hv

/-- **Opposite shears are inverse.** -/
theorem shear_mul_shear_neg (hN : N * N = 0) (t : ℝ) :
    (1 + t • N) * (1 + (-t) • N) = (1 : E →L[ℝ] E) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [show N (N v) = 0 from DFunLike.congr_fun hN v, add_assoc]

end TangleGeneral
