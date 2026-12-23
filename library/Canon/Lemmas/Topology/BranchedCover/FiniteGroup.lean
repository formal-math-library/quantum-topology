import Canon.Lemmas.Topology.BranchedCover.Proper
import Mathlib.Topology.Covering.Quotient

/-!
# Quotients by finite groups are branched coverings

* `Topology.IsQuotientMap.isProperMap_of_finite`: the quotient map by a finite group is proper.
* `Topology.IsQuotientMap.isBranchedCovering`: it is a branched covering over each set off which the
  group acts freely, as long as the preimage of this set does not separate the space locally.
-/

open Set MulAction

namespace Topology.IsQuotientMap

variable {G M X : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace X] [MulAction G M]
  {p : M → X} (hp : IsQuotientMap p) (hG : ∀ {x y}, p x = p y ↔ x ∈ orbit G y)

omit [TopologicalSpace M] [TopologicalSpace X] in
include hG in
/-- The points that a quotient map by a group sends to the image of a set `S` are the translates of
the points of `S`. -/
theorem preimage_image_eq_iUnion_smul (S : Set M) : p ⁻¹' (p '' S) = ⋃ g : G, (g • ·) ⁻¹' S := by
  ext x
  simp only [mem_preimage, mem_image, mem_iUnion, hG, mem_orbit_iff]
  exact ⟨fun ⟨y, hy, g, hg⟩ => ⟨g, hg ▸ hy⟩, fun ⟨g, hg⟩ => ⟨_, hg, g, rfl⟩⟩

variable [Finite G] [ContinuousConstSMul G M]

include hp hG

/-- The quotient map by a finite group is proper. -/
theorem isProperMap_of_finite : IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hp.continuous, fun S hS => ?_, fun y => ?_⟩
  · rw [← hp.isClosed_preimage, preimage_image_eq_iUnion_smul hG]
    exact isClosed_iUnion_of_finite fun g => hS.preimage (continuous_const_smul g)
  · obtain ⟨x, rfl⟩ := hp.surjective y
    exact ((finite_range fun g : G => g • x).subset fun z hz => hG.1 hz).isCompact

/-- **The quotient map by a finite group** of homeomorphisms is a branched covering over each set
off which the group acts freely, as long as the preimage of this set does not separate the space
locally. -/
theorem isBranchedCovering [T2Space M] [LocallyCompactSpace M] {B : Set X}
    (hB : ∀ x, p x ∉ B → stabilizer G x = ⊥)
    (hM : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B)) :
    IsBranchedCovering p B := by
  refine .of_isProperMap (hp.isProperMap_of_finite hG) hp.surjective (fun y => ?_)
    ((hp.isCoveringMapOn_of_properlyDiscontinuousSMul hG).mono fun y hy => ?_) (fun y N hN => ?_) hM
  · obtain ⟨x, rfl⟩ := hp.surjective y
    exact (finite_range fun g : G => g • x).subset fun z hz => hG.1 hz
  · obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨x, hB x hy, rfl⟩
  · obtain ⟨x, rfl⟩ := hp.surjective y
    obtain ⟨V, hVN, hV, hx, hVc⟩ := hM x _ (hp.continuous.continuousAt hN)
    refine ⟨p '' V, image_subset_iff.2 hVN, ?_, mem_image_of_mem p hx, ?_⟩
    · rw [← hp.isOpen_preimage, preimage_image_eq_iUnion_smul hG]
      exact isOpen_iUnion fun g => hV.preimage (continuous_const_smul g)
    · convert hVc.image p hp.continuous.continuousOn
      rw [image_sdiff_preimage]

end Topology.IsQuotientMap
