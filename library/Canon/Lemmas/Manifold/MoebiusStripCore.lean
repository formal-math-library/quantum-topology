/-
The core circle of the open Möbius strip is one-sided.
-/
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Topology.OneSidedCircle

/-!
# The core circle of the open Möbius strip is one-sided

## Main results

* `Manifold.MoebiusStrip.isPreconnected_sdiff_range_core`: removing the core circle from a
  connected open set around it leaves a connected set.
* `Manifold.MoebiusStrip.components_twoCores`: the two core circles of two strips side by side
  are the components of their union.
-/

open Set Topology

noncomputable section

namespace Manifold.MoebiusStrip

/-- The projection of the plane onto the strip is open. -/
theorem isOpenMap_proj_strip : IsOpenMap proj := fun U hU => by
  refine isQuotientMap_proj.isOpen_preimage.1 ?_
  have : proj ⁻¹' (proj '' U) =
      ⋃ n : ℤ, (fun q : ℝ × ℝ => (q.1 + n, (-1 : ℝ) ^ n * q.2)) ⁻¹' U := by
    ext q
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h.symm
      exact ⟨n, hn ▸ hp⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, (proj_eq_proj_iff.2 ⟨n, rfl⟩).symm⟩
  rw [this]
  exact isOpen_iUnion fun n => hU.preimage (by fun_prop)

/-- The distance to the core is the same for the points with one projection. -/
theorem abs_snd_of_proj_eq {p q : ℝ × ℝ} (h : proj p = proj q) : |q.2| = |p.2| := by
  obtain ⟨n, rfl⟩ := proj_eq_proj_iff.1 h
  simp

/-- A point of the plane off the axis goes off the core. -/
theorem proj_notMem_range_core {t y : ℝ} (hy : y ≠ 0) : proj (t, y) ∉ range core := by
  rintro ⟨s, h⟩
  exact hy (abs_eq_zero.1 (by simpa [core] using abs_snd_of_proj_eq h))

/-- The core circle is closed. -/
theorem isClosed_range_core : IsClosed (range core) := by
  refine isOpen_compl_iff.1 ?_
  have : (range core)ᶜ = proj '' (univ ×ˢ {0}ᶜ) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨⟨t, y⟩, rfl⟩ := proj_surjective x
      refine ⟨(t, y), ⟨trivial, fun hy => hx ⟨t, ?_⟩⟩, rfl⟩
      rw [core, ← show y = 0 from hy]
    · rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
      exact proj_notMem_range_core hy
  rw [this]
  exact isOpenMap_proj_strip _ (isOpen_univ.prod isOpen_compl_singleton)

/-- **The core circle is one-sided**: removing it from a connected open set around it leaves a
connected set. -/
theorem isPreconnected_sdiff_range_core {U : Set MoebiusStrip} (hU : IsOpen U)
    (hC : range core ⊆ U) (hUc : IsConnected U) : IsPreconnected (U \ range core) :=
  isPreconnected_sdiff_of_glide continuous_proj isOpenMap_proj_strip (fun t y =>
    proj_glideReflection (t, y)) isClosed_range_core rfl (fun _ _ => proj_notMem_range_core) hU hC hUc

/-- The core circle is connected and has a point. -/
theorem isPreconnected_range_core : IsPreconnected (range core) ∧ core 0 ∈ range core :=
  ⟨isPreconnected_range continuous_core, 0, rfl⟩

/-- A copy of the core in an open and closed part separates no connected open set around it. -/
theorem isPreconnected_sdiff_image_core {X : Type*} [TopologicalSpace X] {f : MoebiusStrip → X}
    (hf : Topology.IsOpenEmbedding f) (hclosed : IsClosed (range f)) {U : Set X} (hU : IsOpen U)
    (hC : f '' range core ⊆ U) (hUc : IsConnected U) : IsPreconnected (U \ f '' range core) := by
  have hx := isPreconnected_range_core.2
  have hsub : U ⊆ range f := hUc.isPreconnected.subset_isClopen ⟨hclosed, hf.isOpen_range⟩
    ⟨_, hC (mem_image_of_mem f hx), mem_range_self _⟩
  rw [show U \ f '' range core = f '' (f ⁻¹' U \ range core) by
    rw [image_sdiff hf.injective, image_preimage_eq_of_subset hsub]]
  exact (isPreconnected_sdiff_range_core (hU.preimage hf.continuous)
    (fun x hx => hC (mem_image_of_mem f hx))
    (hUc.preimage_of_isOpenMap hf.injective hf.isOpenMap hsub)).image f hf.continuous.continuousOn

/-- The two cores in two bands side by side, as one set. -/
def twoCores : Set (MoebiusStrip ⊕ MoebiusStrip) := Sum.inl '' range core ∪ Sum.inr '' range core

/-- The components of the two cores are the two cores, and these differ. -/
theorem components_twoCores :
    {C | ∃ x ∈ twoCores, connectedComponentIn twoCores x = C} =
        {Sum.inl '' range core, Sum.inr '' range core} ∧
      (Sum.inl '' range core : Set (MoebiusStrip ⊕ MoebiusStrip)) ≠ Sum.inr '' range core := by
  obtain ⟨hc, hp⟩ := isPreconnected_range_core
  have hl : ∀ x ∈ (Sum.inl '' range core : Set (MoebiusStrip ⊕ MoebiusStrip)),
      connectedComponentIn twoCores x = Sum.inl '' range core := fun x hx => by
    refine Subset.antisymm (fun y hy => ?_) ((hc.image _ continuous_inl.continuousOn)
      |>.subset_connectedComponentIn hx subset_union_left)
    have := isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inl
      ⟨x, mem_connectedComponentIn (Or.inl hx), image_subset_range _ _ hx⟩ hy
    obtain ⟨b, rfl⟩ := this
    exact (connectedComponentIn_subset _ _ hy).resolve_right fun ⟨_, _, h⟩ => Sum.inr_ne_inl h
  have hr : ∀ x ∈ (Sum.inr '' range core : Set (MoebiusStrip ⊕ MoebiusStrip)),
      connectedComponentIn twoCores x = Sum.inr '' range core := fun x hx => by
    refine Subset.antisymm (fun y hy => ?_) ((hc.image _ continuous_inr.continuousOn)
      |>.subset_connectedComponentIn hx subset_union_right)
    have := isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inr
      ⟨x, mem_connectedComponentIn (Or.inr hx), image_subset_range _ _ hx⟩ hy
    obtain ⟨b, rfl⟩ := this
    exact (connectedComponentIn_subset _ _ hy).resolve_left fun ⟨_, _, h⟩ => Sum.inl_ne_inr h
  refine ⟨Subset.antisymm ?_ ?_, fun h => ?_⟩
  · rintro C ⟨x, hx | hx, rfl⟩
    · exact Or.inl (hl x hx)
    · exact Or.inr (hr x hx)
  · rintro C (rfl | rfl)
    · exact ⟨_, Or.inl (mem_image_of_mem _ hp), hl _ (mem_image_of_mem _ hp)⟩
    · exact ⟨_, Or.inr (mem_image_of_mem _ hp), hr _ (mem_image_of_mem _ hp)⟩
  · obtain ⟨_, _, h'⟩ := h.subset (mem_image_of_mem _ hp)
    exact Sum.inr_ne_inl h'

end Manifold.MoebiusStrip

end
