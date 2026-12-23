/-
The one-form dual to a vector field with transverse zeros.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.Lemmas.Manifold.SectionImage
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The dual of a vector field

A Riemannian metric makes of a vector field a one-form, with the same zeros, which are transverse if
those of the field are.

## Main results

* `SkeinsOnBranes.contMDiff_dualField`: the dual is smooth.
* `SkeinsOnBranes.transverse_dualField`: its zeros are transverse.
-/

open Bundle Function Manifold
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  (g : ContMDiffRiemannianMetric IM ∞ F fun m : M => TangentSpace IM m)
  {ξ : ∀ m : M, TangentSpace IM m}

/-- The dual of a smooth vector field is smooth. -/
theorem contMDiff_dualField
    (hξ : ContMDiff IM IM.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle IM M)) :
    ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      fun m => (⟨m, g.inner m (ξ m)⟩ : CotangentBundle IM M) :=
  g.contMDiff.clm_bundle_apply hξ

/-- The dual of a vector vanishes only if the vector does. -/
theorem inner_eq_zero_iff {m : M} {v : TangentSpace IM m} : g.inner m v = 0 ↔ v = 0 := by
  refine ⟨fun h => by_contra fun hv => (g.pos m v hv).ne' ?_, fun h => by rw [h, map_zero]⟩
  rw [h]
  rfl

variable [FiniteDimensional ℝ F]

/-- **The dual of a vector field with transverse zeros** has transverse zeros. -/
theorem transverse_dualField
    (hξ : ContMDiff IM IM.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle IM M))
    (ht : Transverse IM IM IM.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle IM M)) fun m => ⟨m, 0⟩) :
    Transverse IM IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun m => (⟨m, g.inner m (ξ m)⟩ : CotangentBundle IM M)) fun m => ⟨m, 0⟩ := by
  intro m m' h
  obtain ⟨rfl, h⟩ := TotalSpace.mk.inj h
  have h0 : ξ m = 0 := (inner_eq_zero_iff g).1 (eq_of_heq h)
  let G : F →L[ℝ] F →L[ℝ] ℝ := g.inner m
  have hG : Injective G := (injective_iff_map_eq_zero G).2 fun v => (inner_eq_zero_iff g).1
  have hF : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := F)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq
  exact surjective_sumDeriv_clm_section (φ := g.inner) (g.contMDiff.mdifferentiableAt (by simp))
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (G : F →ₗ[ℝ] F →L[ℝ] ℝ)) hF).1 hG)
    h0 (hξ.mdifferentiableAt (by simp)) (ht m m (congrArg (TotalSpace.mk m) h0))

end SkeinsOnBranes
