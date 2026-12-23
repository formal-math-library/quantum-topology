import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Boxes over a collar in a space over the manifold

Near a point over a collared set a local homeomorphism carries a box of the collar. A condition
that holds near each point of a compact set over a point holds at all its points over each point
nearby.

## Main results

* `Canon.eventually_forall_fiber`
* `Canon.TwoSidedCut.exists_sheetBox`
-/

noncomputable section

open Set Topology Filter

namespace Canon

/-- A condition that holds near each point of a compact set over a point holds at all points of
the set over each point nearby. -/
theorem eventually_forall_fiber {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    {π : X → M} (hπ : Continuous π) {Z : Set X} (hZ : IsCompact Z) {y : M} {p : X → Prop}
    (h : ∀ x ∈ Z, π x = y → ∀ᶠ x' in 𝓝 x, p x') :
    ∀ᶠ u in 𝓝 y, ∀ x ∈ Z, π x = u → p x := by
  have hbad : IsClosed (π '' (Z \ interior {x | p x})) :=
    ((hZ.diff isOpen_interior).image hπ).isClosed
  have hy : y ∉ π '' (Z \ interior {x | p x}) := fun ⟨x, hx, hxy⟩ =>
    hx.2 (mem_interior_iff_mem_nhds.2 (h x hx.1 hxy))
  filter_upwards [hbad.isOpen_compl.mem_nhds hy] with u hu x hx hxu
  by_contra hp
  exact hu ⟨x, ⟨hx, fun hi => hp (interior_subset hi)⟩, hxu⟩

/-- Near a point over a collared set a local homeomorphism carries a box of the collar. -/
theorem TwoSidedCut.exists_sheetBox {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    (D : TwoSidedCut M) [LocallyPathConnectedSpace D.surface] {X : Type*} [TopologicalSpace X]
    {π : X → M} (hπ : IsLocalHomeomorph π) {q : X} (hq : π q ∈ D.surface) {O : Set X}
    (hO : O ∈ 𝓝 q) :
    ∃ (N : Set D.surface) (r : ℝ) (L : D.surface × ℝ → X), IsPathConnected N ∧ ⟨π q, hq⟩ ∈ N ∧
      0 < r ∧ ContinuousOn L (N ×ˢ Ioo (-r) r) ∧ L (⟨π q, hq⟩, 0) = q ∧
      (∀ w ∈ N ×ˢ Ioo (-r) r, π (L w) = D.collar w ∧ L w ∈ O) ∧
      ∀ᶠ x in 𝓝 q, ∃ w ∈ N ×ˢ Ioo (-r) r, L w = x := by
  obtain ⟨e, hqe, rfl⟩ := hπ q
  set s₀ : D.surface := ⟨e q, hq⟩
  have hO' : e '' (e.source ∩ interior O) ∈ 𝓝 (e q) :=
    (e.isOpen_image_of_subset_source
      (e.open_source.inter isOpen_interior) inter_subset_left).mem_nhds
      ⟨q, ⟨hqe, mem_interior_iff_mem_nhds.2 hO⟩, rfl⟩
  have hpre : D.collar ⁻¹' (e '' (e.source ∩ interior O)) ∈ 𝓝 (s₀, (0 : ℝ)) :=
    D.isOpenEmbedding.continuous.continuousAt (by rwa [D.collar_zero])
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, B, hB, hUB⟩ := Filter.mem_prod_iff.1 hpre
  obtain ⟨N, ⟨hN, hNc⟩, hNU⟩ := (path_connected_basis s₀).mem_iff.1 hU
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have hin : ∀ w ∈ N ×ˢ Ioo (-r) r, D.collar w ∈ e '' (e.source ∩ interior O) := fun w hw =>
    hUB ⟨hNU hw.1, hrB (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.2 hw.2)⟩
  have htgt : ∀ w ∈ N ×ˢ Ioo (-r) r, D.collar w ∈ e.target := fun w hw => by
    obtain ⟨x, hx, hxw⟩ := hin w hw
    exact hxw ▸ e.map_source hx.1
  refine ⟨N, r, fun w => e.symm (D.collar w), hNc, mem_of_mem_nhds hN, hr, ?_, ?_,
    fun w hw => ?_, ?_⟩
  · exact e.continuousOn_symm.comp D.isOpenEmbedding.continuous.continuousOn htgt
  · show e.symm (D.collar (s₀, 0)) = q
    rw [D.collar_zero, e.left_inv hqe]
  · obtain ⟨x, hx, hxw⟩ := hin w hw
    refine ⟨e.right_inv (htgt w hw), ?_⟩
    show e.symm (D.collar w) ∈ O
    rw [← hxw, e.left_inv hx.1]
    exact interior_subset hx.2
  · have hbox : D.collar '' (N ×ˢ Ioo (-r) r) ∈ 𝓝 (e q) := by
      rw [show e q = D.collar (s₀, 0) from (D.collar_zero s₀).symm]
      exact D.isOpenEmbedding.image_mem_nhds.2 (prod_mem_nhds hN
        (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
    filter_upwards [e.open_source.mem_nhds hqe,
      (e.continuousAt hqe).preimage_mem_nhds hbox] with x hx ⟨w, hw, hwx⟩
    refine ⟨w, hw, ?_⟩
    show e.symm (D.collar w) = x
    rw [hwx, e.left_inv hx]

end Canon

end
