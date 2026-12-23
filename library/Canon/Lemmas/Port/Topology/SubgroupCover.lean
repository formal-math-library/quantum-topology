import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# The coverings between a quotient covering and its base

The orbit space of a subgroup of the group of a quotient covering lies between the total space and
the base: it is the quotient of the first by the subgroup, and maps to the second by a local
homeomorphism.

## Main results

* `IsQuotientCoveringMap.exists_subgroupCover`
-/

noncomputable section

open Set Function Topology

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X}

/-- A quotient covering factors through the orbit space of each subgroup of its group, as a
quotient covering followed by a local homeomorphism; the orbit space is Hausdorff if the base
is. -/
theorem exists_subgroupCover' [T2Space X] (hp : IsQuotientCoveringMap p G) (H : Subgroup G) :
    ∃ π : MulAction.orbitRel.Quotient H E → X,
      IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel H E)) H ∧ IsLocalHomeomorph π ∧
        T2Space (MulAction.orbitRel.Quotient H E) ∧
        ∀ a, π (Quotient.mk (MulAction.orbitRel H E) a) = p a := by
  set q : E → MulAction.orbitRel.Quotient H E := Quotient.mk (MulAction.orbitRel H E)
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  have hcs : ContinuousConstSMul H E := ⟨fun h => continuous_const_smul (h : G)⟩
  have hq : IsQuotientCoveringMap q H :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := hcs.continuous_const_smul
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun a => by
        obtain ⟨U, hU, hdis⟩ := hp.disjoint a
        exact ⟨U, hU, fun h hh => Subtype.ext (hdis h hh)⟩ }
  let π : MulAction.orbitRel.Quotient H E → X := Quotient.lift p fun a b hab => by
    obtain ⟨h, rfl⟩ := (hab : a ∈ MulAction.orbit H b)
    exact hp.map_smul (h : G)
  have hπq : π ∘ q = p := rfl
  have hπc : Continuous π := isQuotientMap_quotient_mk'.continuous_iff.2 hp.continuous
  refine ⟨π, hq, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_, ⟨fun y y' hne => ?_⟩,
    fun a => rfl⟩
  · have h := IsLocalHomeomorphOn.of_comp_right
      (g := π) (f := q) (s := univ)
      (hπq ▸ isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hp.isCoveringMap.isLocalHomeomorph)
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hq.isCoveringMap.isLocalHomeomorph)
    rwa [image_univ, hq.surjective.range_eq] at h
  obtain ⟨a, rfl⟩ := hq.surjective y
  obtain ⟨b, rfl⟩ := hq.surjective y'
  by_cases hab : p a = p b
  · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hab.symm
    replace hg : g • a = b := hg
    obtain ⟨U, hU, hdis⟩ := hp.disjoint a
    obtain ⟨V, hVU, hVo, haV⟩ := mem_nhds_iff.1 hU
    have hop : IsOpenMap q := hq.isCoveringMap.isLocalHomeomorph.isOpenMap
    refine ⟨q '' V, q '' ((g • ·) '' V), hop _ hVo,
      hop _ ((Homeomorph.smul g).isOpenMap _ hVo), ⟨a, haV, rfl⟩,
      ⟨b, ⟨a, haV, hg⟩, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨u', hu', rfl⟩, hu''⟩
    obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 hu''.symm
    replace hh : (h : G) • g • u' = u := hh
    have h1 := hdis ((h : G) * g) ⟨u, ⟨u', hVU hu', (mul_smul _ _ _).trans hh⟩, hVU hu⟩
    refine hne (hq.apply_eq_iff_mem_orbit.2 ⟨⟨(g⁻¹ : G), ?_⟩, ?_⟩)
    · rw [← eq_inv_of_mul_eq_one_left h1]; exact h.2
    · show g⁻¹ • b = a
      rw [← hg, inv_smul_smul]
  · obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    exact ⟨π ⁻¹' U, π ⁻¹' V, hU.preimage hπc, hV.preimage hπc, haU, hbV, hUV.preimage π⟩

end IsQuotientCoveringMap
