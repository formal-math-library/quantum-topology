/-
The orbits of short orbit sets of flat data.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath

/-!
# Short closed orbits of flat data

The closed orbits in an orbit set of small action are short, so for flat data they are cores of
tubes.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.exists_orbit_eq_of_mem`
-/

open EmbeddedContact Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*} {T : ι → LinearTube (P.frame 0)}

/-- **The orbits of short orbit sets** are cores of tubes. -/
theorem IsFlatPath.exists_orbit_eq_of_mem (hP : IsFlatPath P o α α' v L T)
    (hα : Manifold3.IsContactForm o α) {q : Set Y →₀ ℕ} (hq : Manifold3.IsOrbitSet α q)
    (hqL : action α q < L) {C : Set Y} (hC : C ∈ q.support) : ∃ i, (T i).orbit = C := by
  obtain ⟨γ, τ, hγ, rfl⟩ := hq C hC
  exact hP.exists_orbit_eq γ τ hγ ((sInf_period_eq hα hγ ▸ sInf_period_le_action hC).trans_lt hqL)

end SeibergWitten.VortexSurface
