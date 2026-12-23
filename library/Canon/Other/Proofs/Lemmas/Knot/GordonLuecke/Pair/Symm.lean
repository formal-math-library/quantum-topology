import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.CoreSurgery

/-!
# The inverse of a surgery pair

A surgery pair is a gluing of surgery with coefficient `1 / n`. Its inverse is surgery with
coefficient `1 / (-n)` on the dual knot, with the knot as the core of the new solid torus.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.symm`

## Main results

* `Canon.GordonLuecke.SurgeryPair.isReciprocalGluing`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable (S : SurgeryPair)

/-- The core of the tube is the knot. -/
theorem coreCircle_tube : coreCircle S.tube = S.knot.1.sphereImage :=
  S.seifert.elim fun h _ => h.range_core

/-- The core of the dual tube is the dual knot. -/
theorem coreCircle_dualTube : coreCircle S.dualTube = S.dual.1.sphereImage :=
  S.dual_seifert.elim fun h _ => h.range_core

/-- A surgery pair is a gluing of surgery with coefficient `1 / n`. -/
theorem isReciprocalGluing : IsReciprocalGluing (ManifoldOrientation.sphere 3)
    (ManifoldOrientation.sphere 3) (coreCircle S.tube) S.framing S.tube S.dualTube S.map where
  tube := by rw [S.coreCircle_tube]; exact S.seifert
  newTube_isOpenEmbedding := S.dual_seifert.elim fun h _ => h.isOpenEmbedding
  newTube_isLocalDiffeomorph := S.dual_seifert.elim fun h _ => h.isLocalDiffeomorph
  contMDiffOn := S.contMDiffOn_map
  injOn := S.injOn_map
  image_compl := S.image_map
  orientation := S.orientation_map
  gluing := S.map_tube

/-- The inverse of the map of the complements. -/
def invMap : SphereThree → SphereThree :=
  haveI : Nonempty SphereThree := ⟨S.tube (1, 0)⟩
  invFunOn S.map (coreCircle S.tube)ᶜ

theorem invMap_map {p : SphereThree} (hp : p ∉ coreCircle S.tube) : S.invMap (S.map p) = p := by
  have : Nonempty SphereThree := ⟨S.tube (1, 0)⟩
  exact S.injOn_map.leftInvOn_invFunOn hp

theorem exists_map_eq {q : SphereThree} (hq : q ∉ coreCircle S.dualTube) :
    ∃ p ∉ coreCircle S.tube, S.map p = q :=
  S.image_map.superset hq

theorem map_invMap {q : SphereThree} (hq : q ∉ coreCircle S.dualTube) :
    S.map (S.invMap q) = q := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  rw [S.invMap_map hp]

theorem invMap_notMem {q : SphereThree} (hq : q ∉ coreCircle S.dualTube) :
    S.invMap q ∉ coreCircle S.tube := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  rwa [S.invMap_map hp]

private theorem eventually_invMap_map {p : SphereThree} (hp : p ∉ coreCircle S.tube) :
    ∀ᶠ x in 𝓝 p, (S.invMap ∘ S.map) x = x :=
  Filter.eventually_of_mem (S.isReciprocalGluing.isOpen_compl.mem_nhds hp) fun _ hx =>
    S.invMap_map hx

theorem contMDiffAt_invMap {q : SphereThree} (hq : q ∉ coreCircle S.dualTube) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ S.invMap q := by
  obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
  exact (S.isReciprocalGluing.isLocalDiffeomorphAt hp).contMDiffAt_comp_iff_o.1
    (contMDiffAt_id.congr_of_eventuallyEq (S.eventually_invMap_map hp))

/-- The inverse surgery pair, with the two knots exchanged. -/
def symm : SurgeryPair where
  knot := S.dual
  dual := S.knot
  framing := -S.framing
  framing_ne_zero := neg_ne_zero.2 S.framing_ne_zero
  tube := S.dualTube
  dualTube := S.tube
  seifert := S.dual_seifert
  dual_seifert := S.seifert
  map := S.invMap
  contMDiffOn_map := fun q hq => (S.contMDiffAt_invMap hq).contMDiffWithinAt
  injOn_map := fun q hq q' hq' e => by
    rw [← S.map_invMap hq, ← S.map_invMap hq', e]
  image_map := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => S.invMap_notMem hq) fun p hp => ?_
    exact ⟨S.map p, S.image_map.subset (mem_image_of_mem _ hp), S.invMap_map hp⟩
  orientation_map := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := S.exists_map_eq hq
    exact PreservesOrientationAt.of_comp_right (S.orientation_map p hp)
      ((preservesOrientationAt_id p).congr (S.eventually_invMap_map hp))
      ((S.contMDiffAt_invMap hq).mdifferentiableAt (by simp))
      ((S.isReciprocalGluing.isLocalDiffeomorphAt hp).mdifferentiableAt (by simp))
  map_tube := fun z w hw => by
    have hn : (reciprocalTwist (-S.framing) (z, w)).2 ≠ 0 := hw
    rw [S.isReciprocalGluing.newTube_eq (q := (z, w)) hw, S.invMap_map]
    · rfl
    · rintro ⟨u, hu⟩
      exact hn (congrArg Prod.snd
        (S.isReciprocalGluing.tube.1.isOpenEmbedding.injective hu)).symm

end Canon.GordonLuecke.SurgeryPair

end
