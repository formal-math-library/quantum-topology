import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The trace of a level of the dual knot

The map of a surgery pair is an open embedding of the complement of the knot. So the preimage of a
level of the dual knot, its trace off the knot, is a locally connected surface, closed with the
knot.

## Main results

* `Canon.GordonLuecke.SurgeryPair.isOpenEmbedding_map`
* `Canon.GordonLuecke.SurgeryPair.locallyConnectedSpace_trace`
* `Canon.GordonLuecke.SurgeryPair.isClosed_trace_union`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

variable (S : SurgeryPair)

/-- The complement of the knot is open. -/
theorem isOpen_compl_coreCircle : IsOpen (coreCircle S.tube)ᶜ :=
  (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- The map is an open embedding of the complement of the knot. -/
theorem isOpenEmbedding_map : IsOpenEmbedding ((coreCircle S.tube)ᶜ.domRestrict S.map) := by
  have hint : ∀ x : SphereThree, x ∈ manifoldInterior 3 SphereThree := fun x =>
    (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := SphereThree)).symm ▸ mem_univ x
  let O : TopologicalSpace.Opens SphereThree := ⟨_, S.isOpen_compl_coreCircle⟩
  have hO : ∀ x : O, x ∈ manifoldInterior 3 O := fun x =>
    (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := O)).symm ▸ mem_univ x
  exact .of_continuous_injective_isOpenMap S.contMDiffOn_map.continuousOn.domRestrict
    S.injOn_map.injective (isOpenMap_of_injective_interior (X := O) hO hint
      S.contMDiffOn_map.continuousOn.domRestrict S.injOn_map.injective)

variable {S} (L : SphereLevel S.dualTube)

/-- The trace of a level of the dual knot is closed with the knot. -/
theorem isClosed_trace_union :
    IsClosed (((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) ∪ coreCircle S.tube) := by
  have : (((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) ∪ coreCircle S.tube)ᶜ =
      (coreCircle S.tube)ᶜ ∩ (fun x => L.side (S.map x)) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_singleton_iff]
    tauto
  rw [← isOpen_compl_iff, this]
  exact (L.contMDiff_side.continuous.comp_continuousOn
    S.contMDiffOn_map.continuousOn).isOpen_inter_preimage S.isOpen_compl_coreCircle
      isOpen_compl_singleton

/-- The trace of a level of the dual knot is an open piece of the sphere, so it is locally
connected. -/
theorem locallyConnectedSpace_trace :
    LocallyConnectedSpace ↥((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) := by
  set K : Set SphereThree := coreCircle S.tube
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hsection : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      L.collar (y, 0) :=
    L.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hzero : range (fun y => L.collar (y, 0)) = {p | L.side p = 0} :=
    ext fun p => ((L.side_eq_zero_iff p)).symm
  let W : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (fun y => L.collar (y, 0)) ⁻¹' range (Kᶜ.domRestrict S.map)
  have : LocallyConnectedSpace W :=
    (S.isOpenEmbedding_map.isOpen_range.preimage hsection.continuous).locallyConnectedSpace
  let P : Set ↥Kᶜ := Kᶜ.domRestrict S.map ⁻¹' {p | L.side p = 0}
  have himg : Kᶜ.domRestrict S.map '' P = (fun y => L.collar (y, 0)) '' W := by
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, hzero, inter_comm]
  have : LocallyConnectedSpace (Kᶜ.domRestrict S.map '' P) := himg ▸
    (hsection.homeomorphImage W).symm.locallyConnectedSpace
  have : LocallyConnectedSpace P :=
    (S.isOpenEmbedding_map.isEmbedding.homeomorphImage P).locallyConnectedSpace
  have hval : Subtype.val '' P = Kᶜ ∩ {x | L.side (S.map x) = 0} := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  exact hval ▸ (IsEmbedding.subtypeVal.homeomorphImage P).symm.locallyConnectedSpace

end Canon.GordonLuecke.SurgeryPair
