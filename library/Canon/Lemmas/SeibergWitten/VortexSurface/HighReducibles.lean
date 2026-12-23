/-
The degrees of reducible zeros for the data of a contact form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.SeibergWitten.VortexSurface.EnergyLevels

/-!
# Reducible zeros for a contact form

The reducible zeros for the data of a contact form have large degrees, for large perturbations.

## Main result

* `SeibergWitten.VortexSurface.IsReebPath.eventually_hasHighReducibles`
-/

open Filter Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y}

/-- **Reducible zeros have large degrees**, for the data of a contact form. -/
theorem IsReebPath.eventually_hasHighReducibles (hP : IsReebPath P o α v) :
    ∀ᶠ r in atTop, (P.opposite.datum r).HasHighReducibles ⌊r⌋ := by
  have h := hP.isReebFrame
  obtain ⟨C, hC⟩ := P.opposite.exists_hasHighReducibles (v := fun _ => v)
    (l := fun _ y k => -α y fun _ => P.frame 0 k y)
    (LargeField.isSmoothFunctionFamily_const h.contMDiff)
    (LargeField.isSmoothFunctionFamily_const (contMDiff_pi_space.2 h.contMDiff_apply).neg)
    hP.frameCurl_opposite (fun _ => h.dotProduct_self) (fun _ y => by
      rw [← h.dotProduct_eq_one y]
      exact neg_dotProduct _ _) (isCompact_singleton (x := 0))
  filter_upwards [eventually_ge_atTop C] with r hr
  refine hC 0 rfl r hr P.opposite r ?_ rfl (funext (hP.form_eq r))
  change (fun i y => -P.frame r i y) = fun i y => -P.frame 0 i y
  rw [hP.frame_eq r]

end SeibergWitten.VortexSurface
