import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamChart
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Shrink

/-!
# Half discs from the colours cut along the middle rims

Two points of the seam that are in one piece of each colour off the middle rims are the corners of
a half disc off the slabs thinned enough. So when no such half disc is essential, the arc in the
sides of the band is homotopic there to a path in the seam.

## Main results

* `Canon.Carving.exists_seam_homotopic_of_inessential`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {K : Carving W}

/-- When no half disc off thinned slabs is essential, two points of the seam that are in one piece
of each colour off the middle rims are the ends of a path in the seam homotopic in the sides of
the band to one off the middle rims. -/
theorem exists_seam_homotopic_of_inessential (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hmin : ∀ (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (H : (K.shrink hr).HalfDisc), ¬ H.IsEssential)
    (x y : W) (hx : x ∈ K.bandSides) (hy : y ∈ K.bandSides) (hxs : x ∈ K.seam) (hys : y ∈ K.seam)
    (ho : y ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x)
    (hb : y ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x) :
    ∃ η β : Path (⟨x, hx⟩ : K.bandSides) ⟨y, hy⟩, (∀ t, (η t : W) ∈ K.seam) ∧
      (∀ t, (β t : W) ∈ K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) ∧ η.Homotopic β := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨Path.refl _, Path.refl _, fun _ => hxs,
      fun _ => connectedComponentIn_nonempty_iff.1 ⟨x, hb⟩, Path.Homotopic.refl _⟩
  set F : Set W := ⋃ j, K.rim j ⟨0, by norm_num⟩ with hFdef
  have hF : IsClosed F := isClosed_iUnion_of_finite fun j =>
    (((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)).isCompact.image
        (K.slabsInBody.isEmbedding j).continuous).isClosed
  obtain ⟨a, ha, haX, has⟩ := exists_arc_offSeam hW (.inl rfl) hF hne ho
  obtain ⟨c, hc, hcX, hcs⟩ := exists_arc_offSeam hW (.inr rfl) hF hne hb
  -- the arcs miss thin slabs
  let P : Set W := range a ∪ range c
  let L : Set ℝ :=
    ⋃ i, (fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 => |(w.2 : ℝ)|) ''
      (K.slab i ⁻¹' P)
  have hP : IsClosed P :=
    (isCompact_range a.continuous).isClosed.union (isCompact_range c.continuous).isClosed
  have hLc : IsClosed L := isClosed_iUnion_of_finite fun i =>
    ((hP.preimage (K.slabsInBody.isEmbedding i).continuous).isCompact.image
      (by fun_prop)).isClosed
  have hL : (0 : ℝ) ∉ L := by
    intro h
    obtain ⟨i, w, hw, h0⟩ := mem_iUnion.1 h
    have hp : K.slab i w ∈ (K.outer ∪ K.bandSides) \ F := by
      rcases hw with ⟨t, ht⟩ | ⟨t, ht⟩
      exacts [⟨.inl (ht ▸ (haX t).1), ht ▸ (haX t).2⟩, ⟨.inr (ht ▸ (hcX t).1), ht ▸ (hcX t).2⟩]
    exact hp.2 (mem_iUnion.2 ⟨i, w, ⟨(K.slabsInBody.mem_iff i w).1 hp.1,
      Subtype.ext (abs_eq_zero.1 h0)⟩, rfl⟩)
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 hLc.isOpen_compl 0 hL
  have hr : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hoff : ∀ {p : W}, p ∈ P → ∀ i, p ∉ range ((K.shrink hr).slab i) := by
    rintro p hp i ⟨⟨w, s⟩, rfl⟩
    refine hεL (a := |min (ε / 2) (1 / 2) * (s : ℝ)|) ?_ (mem_iUnion.2 ⟨i, _, hp, rfl⟩)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_abs, abs_mul, abs_of_pos hr.1]
    exact ((mul_le_of_le_one_right hr.1.le (abs_le.2 s.2)).trans (min_le_left _ _)).trans_lt
      (half_lt_self hε)
  have hball : ∀ {p : W}, p ∈ P → p ∈ K.body → p ∈ (K.shrink hr).balls := fun hp hpb =>
    ⟨hpb, fun hm => by
      obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hm
      exact hoff hp i ⟨w, hw⟩⟩
  have hmem : ∀ (γ : Path x y), range γ ⊆ P → (∀ t, γ t ∈ K.body) →
      ∀ t, γ t ∈ connectedComponentIn (K.shrink hr).balls x := fun γ hγ hγb t =>
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 fun u => hball (hγ (mem_range_self u)) (hγb u)) (mem_range_self t)
  let H : (K.shrink hr).HalfDisc :=
    { source := x
      target := y
      outerArc := a
      bandArc := c
      source_mem := hxs
      target_mem := hys
      source_ne := hne
      injective_outerArc := ha
      injective_bandArc := hc
      outerArc_mem := fun t =>
        ⟨hmem a subset_union_left (fun u => (haX u).1.2) t, (haX t).1⟩
      bandArc_mem := fun t =>
        ⟨hmem c subset_union_right (fun u => K.bandSides_subset_body (hcX u).1) t, (hcX t).1⟩
      outerArc_notMem_seam := has
      bandArc_notMem_seam := hcs
      outerArc_notMem_slab := fun t => hoff (.inl (mem_range_self t))
      bandArc_notMem_slab := fun t => hoff (.inr (mem_range_self t)) }
  obtain ⟨η, hη, hηc⟩ := not_not.1 (hmin _ hr H)
  exact ⟨η, _, hη, hcX, hηc⟩

end Canon.Carving

end
