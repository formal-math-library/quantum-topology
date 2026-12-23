import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Families of homeomorphisms of the one-point compactification

A family of homeomorphisms of a Hausdorff space, with a compact space of parameters, extends to a
continuous family of homeomorphisms of the one-point compactification, provided that the inverse
homeomorphisms form a continuous family too.
-/

open OnePoint Topology

namespace Published3

/-- If the homeomorphisms `φ t` and their inverses depend continuously on the parameter `t` of a
compact space and on the point of the Hausdorff space `X` together, then so do the extensions of
`φ t` to the one-point compactification of `X`. -/
theorem continuous_onePointCongr_family {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace X] [T2Space X] {φ : T → X ≃ₜ X} (h : Continuous fun p : T × X => φ p.1 p.2)
    (hs : Continuous fun p : T × X => (φ p.1).symm p.2) :
    Continuous fun p : T × OnePoint X => (φ p.1).onePointCongr p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | coe x =>
    have hx : IsOpenEmbedding fun p : T × X => (p.1, (p.2 : OnePoint X)) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    have hφ : Continuous fun p : T × X => (φ p.1 p.2 : OnePoint X) := continuous_coe.comp h
    exact hx.continuousAt_iff (x := (t, x)).1 hφ.continuousAt
  | infty =>
    intro U hU
    obtain ⟨V, hVU, hV, hinf⟩ := mem_nhds_iff.1 hU
    have hK : IsCompact ((↑) ⁻¹' V : Set X)ᶜ := ((isOpen_iff_of_mem hinf).1 hV).2
    have hK' := (isCompact_univ.prod hK).image hs
    refine Filter.mem_map.2 (Filter.mem_of_superset ((IsOpen.prod isOpen_univ
      (isOpen_compl_image_coe.2 ⟨hK'.isClosed, hK'⟩)).mem_nhds ⟨Set.mem_univ t, ?_⟩) ?_)
    · exact infty_notMem_image_coe
    · rintro ⟨s, y⟩ ⟨-, hy⟩
      refine hVU ?_
      induction y using OnePoint.rec with
      | infty => exact hinf
      | coe y =>
        by_contra hn
        exact hy ⟨y, ⟨(s, φ s y), ⟨Set.mem_univ s, hn⟩, (φ s).symm_apply_apply y⟩, rfl⟩

end Published3
