import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic

/-!
# The height along the core of the tube of a surgery sphere

For a knot of generic height the height along the core of the tube of a surgery sphere has simple
critical points, at exactly the critical heights of the knot.

## Main results

* `Canon.PropertyR.SurgerySphere.tubeHeight_core_mem_critical`
* `Canon.PropertyR.SurgerySphere.exists_critical_tubeHeight_core`
* `Canon.PropertyR.SurgerySphere.hasSimpleCriticalPoints_tubeHeight_core`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

open ThinPosition

variable {K : Knot} (S : SurgerySphere K)

theorem contDiff_tubeHeight_core : ContDiff ℝ ∞ fun s => tubeHeight S.tube (s, 0) :=
  ThinPosition.contDiff_tubeHeight_core S.seifert.1.isLocalDiffeomorph

theorem periodic_tubeHeight_core :
    Periodic (fun s => tubeHeight S.tube (s, 0)) (2 * Real.pi) :=
  ThinPosition.periodic_tubeHeight_core

/-- A critical point of the height along the core lies at a critical height of the knot. -/
theorem tubeHeight_core_mem_critical {s : ℝ}
    (hs : deriv (fun s => tubeHeight S.tube (s, 0)) s = 0) :
    tubeHeight S.tube (s, 0) ∈ ThinPosition.height K '' critical K :=
  ThinPosition.tubeHeight_core_mem_critical S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.coreCircle_tube hs

/-- A critical height of the knot is the height of a critical point along the core. -/
theorem exists_critical_tubeHeight_core {t : ℝ} (ht : deriv (ThinPosition.height K) t = 0) :
    ∃ s, deriv (fun s => tubeHeight S.tube (s, 0)) s = 0 ∧
      tubeHeight S.tube (s, 0) = ThinPosition.height K t := by
  obtain ⟨s, hs, hd, -⟩ := exists_angle_of_critical S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.coreCircle_tube ht
  exact ⟨s, hd, congrArg (fun x : SphereThree => x.1 3) hs⟩

/-- For a knot of generic height the height along the core has simple critical points. -/
theorem hasSimpleCriticalPoints_tubeHeight_core (hK : HasGenericHeight K) :
    HasSimpleCriticalPoints fun s => tubeHeight S.tube (s, 0) :=
  ThinPosition.hasSimpleCriticalPoints_tubeHeight_core S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.coreCircle_tube hK

end Canon.PropertyR.SurgerySphere

end
