/-
The star of the origin in subdivisions of the line.
-/
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Canon.Lemmas.RegularNeighbourhood.Derived
import Canon.Lemmas.RegularNeighbourhood.Existence

/-!
# The star of the origin in subdivisions of the line

The vertex `0` of a complex on the line lies in two edges.  In a derived subdivision these end at
the centres of the old ones, which may be any inner points of them.

## Main definition and results

* `Supplements.RegularNeighbourhood.IsStarOfZero K p q`: the edges at `0` end at `p` and `q`.
* `Supplements.RegularNeighbourhood.IsStarOfZero.derivedSubdivision`: the edges at `0` of a
  derived subdivision.
* `Supplements.RegularNeighbourhood.IsStarOfZero.setOf_eq_Icc`: the simplices at `0` fill the
  segment from `p` to `q`.
-/

open ComparisonTheorems.RegularNeighbourhood Geometry Geometry.SimplicialComplex Published2
  Published2.DerivedSubdivision Set

namespace Supplements.RegularNeighbourhood

/-- The inner points of a segment of the line. -/
theorem mem_simplexInterior_pair_iff {p q x : ℝ} (h : p < q) :
    x ∈ OpenStar.simplexInterior {p, q} ↔ x ∈ Ioo p q := by
  have hpq := convexHull_coe_pair h.le
  constructor
  · rintro ⟨hx, hx'⟩
    have hne {v w : ℝ} (hvw : v ≠ w) (hs : ({v, w} : Finset ℝ) = {p, q}) : x ≠ v := by
      rintro rfl
      refine hx' (mem_iUnion₂.2 ⟨{x}, ?_, by simp⟩)
      rw [← hs]
      exact Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hvw (Finset.mem_singleton.1
        (h.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).symm⟩
    rw [hpq] at hx
    exact ⟨hx.1.lt_of_ne (hne h.ne rfl).symm, hx.2.lt_of_ne (hne h.ne' (Finset.pair_comm q p))⟩
  · intro hx
    refine ⟨hpq.ge ⟨hx.1.le, hx.2.le⟩, fun h => ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 h
    obtain ⟨z, hz, hzu⟩ := Finset.exists_of_ssubset hu
    have key {v w : ℝ} (hs : ∀ y ∈ u, y = v ∨ y = w) (hv : v ∉ u) : x = w :=
      convexHull_min (s := (u : Set ℝ)) (fun y hy => (hs y hy).resolve_left
        (by rintro rfl; exact hv hy)) (convex_singleton w) hxu
    have hs (y) (hy : y ∈ u) : y = p ∨ y = q := by simpa using hu.1 hy
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx.2.ne (key hs hzu)
    · rw [Finset.mem_singleton.1 hz] at hzu
      exact hx.1.ne' (key (fun y hy => (hs y hy).symm) hzu)

/-- The edges of `K` at the vertex `0` end at `p < 0` and at `q > 0`. -/
structure IsStarOfZero (K : SimplicialComplex ℝ ℝ) (p q : ℝ) : Prop where
  neg : p < 0
  pos : 0 < q
  left_mem : {p, 0} ∈ K.faces
  right_mem : {0, q} ∈ K.faces
  subset_or : ∀ s ∈ K.faces, 0 ∈ s → s ⊆ {p, 0} ∨ s ⊆ {0, q}

/-- The edges at `0` of the line cut at the integers. -/
theorem isStarOfZero_intLine : IsStarOfZero intLine (-1) 1 := by
  refine ⟨by norm_num, one_pos, by simpa using pair_mem_faces_intLine (-1),
    by simpa using pair_mem_faces_intLine 0, fun s ⟨_, k, hk⟩ h0 => ?_⟩
  rcases Finset.mem_insert.1 (hk h0) with h | h
  · exact .inr (by simpa [← h] using hk)
  · have h : (k : ℝ) = -1 := by linarith [Finset.mem_singleton.1 h]
    exact .inl (by simpa [h] using hk)

namespace IsStarOfZero

variable {K : SimplicialComplex ℝ ℝ} {p q a b : ℝ} {c : Finset ℝ → ℝ}

/-- The point `0` is a vertex. -/
theorem zero_mem (h : IsStarOfZero K p q) : {0} ∈ K.faces :=
  K.down_closed h.left_mem (by simp) (Finset.singleton_nonempty 0)

/-- The simplices at `0` fill the segment between the ends of the edges. -/
theorem setOf_eq_Icc (h : IsStarOfZero K p q) : {x : ℝ | ∃ s ∈ K.faces,
    (convexHull ℝ (s : Set ℝ) ∩ {0}).Nonempty ∧ x ∈ convexHull ℝ (s : Set ℝ)} = Icc p q := by
  ext x
  constructor
  · rintro ⟨s, hs, ⟨z, hzs, rfl⟩, hx⟩
    rcases h.subset_or s hs ((K.vertex_mem_convexHull_iff h.zero_mem hs).1 hzs) with hs | hs
    · have := (convexHull_coe_pair h.neg.le).le (convexHull_mono (Finset.coe_subset.2 hs) hx)
      exact ⟨this.1, this.2.trans h.pos.le⟩
    · have := (convexHull_coe_pair h.pos.le).le (convexHull_mono (Finset.coe_subset.2 hs) hx)
      exact ⟨h.neg.le.trans this.1, this.2⟩
  · rintro ⟨hpx, hxq⟩
    rcases le_total x 0 with hx | hx
    · exact ⟨_, h.left_mem, ⟨0, subset_convexHull ℝ _ (by simp), rfl⟩,
        (convexHull_coe_pair h.neg.le).ge ⟨hpx, hx⟩⟩
    · exact ⟨_, h.right_mem, ⟨0, subset_convexHull ℝ _ (by simp), rfl⟩,
        (convexHull_coe_pair h.pos.le).ge ⟨hx, hxq⟩⟩

/-- The centres of the two edges lie inside them. -/
theorem centre_mem (h : IsStarOfZero K p q) (hc : IsCentreMap K c) :
    c {p, 0} ∈ Ioo p 0 ∧ c {0, q} ∈ Ioo 0 q :=
  ⟨(mem_simplexInterior_pair_iff h.neg).1 (hc _ h.left_mem),
    (mem_simplexInterior_pair_iff h.pos).1 (hc _ h.right_mem)⟩

/-- They may be any inner points of the edges. -/
theorem exists_isCentreMap (h : IsStarOfZero K p q) (ha : a ∈ Ioo p 0) (hb : b ∈ Ioo 0 q) :
    ∃ c, IsCentreMap K c ∧ c {p, 0} = a ∧ c {0, q} = b := by
  classical
  have hne : ({0, q} : Finset ℝ) ≠ {p, 0} := fun e => by
    have : q ∈ ({p, 0} : Finset ℝ) := e ▸ by simp
    rcases Finset.mem_insert.1 this with hq | hq
    · exact (h.neg.trans h.pos).ne' hq
    · exact h.pos.ne' (Finset.mem_singleton.1 hq)
  obtain ⟨d, hd⟩ : ∃ d, IsCentreMap K d := ⟨_, isCentreMap_barycentre K⟩
  refine ⟨fun s => if s = {p, 0} then a else if s = {0, q} then b else d s, fun s hs => ?_,
    if_pos rfl, (if_neg hne).trans (if_pos rfl)⟩
  dsimp only
  split_ifs with h₁ h₂
  · exact h₁ ▸ (mem_simplexInterior_pair_iff h.neg).2 ha
  · exact h₂ ▸ (mem_simplexInterior_pair_iff h.pos).2 hb
  · exact hd s hs

/-- In a derived subdivision the edges at `0` end at the centres. -/
theorem derivedSubdivision (h : IsStarOfZero K p q) (hc : IsCentreMap K c) :
    IsStarOfZero (derivedSubdivision K c hc) (c {p, 0}) (c {0, q}) := by
  obtain ⟨ha, hb⟩ := h.centre_mem hc
  have hc0 : c {0} = 0 := by simpa using (hc _ h.zero_mem).1
  have hedge {s : Finset ℝ} (hs : s ∈ K.faces) (h0 : 0 ∈ s) {x : Finset ℝ}
      (hx : (x : Set ℝ) = {0, c s}) : ∃ C : Finset (Finset ℝ), C.Nonempty ∧
        (C : Set (Finset ℝ)) ⊆ K.faces ∧ IsChain (· ⊆ ·) (C : Set (Finset ℝ)) ∧
          (x : Set ℝ) = c '' C := by
    refine ⟨{{0}, s}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
    · rw [Finset.coe_pair]
      exact insert_subset h.zero_mem (singleton_subset_iff.2 hs)
    · rw [Finset.coe_pair]
      exact IsChain.pair (Finset.singleton_subset_iff.2 h0)
    · rw [hx, Finset.coe_pair, image_pair, hc0]
  refine ⟨ha.2, hb.1, hedge h.left_mem (by simp) (by simp [pair_comm]),
    hedge h.right_mem (by simp) (by simp), fun x hx h0 => ?_⟩
  obtain ⟨-, h₁, h₂⟩ := (mem_faces_derivedSubdivision_iff hc).1 hx
  -- the vertices of a simplex at `0` are centres of simplices at `0`
  have key {z : ℝ} (hz : z ∈ x) : z = 0 ∨ z = c {p, 0} ∨ z = c {0, q} := by
    obtain ⟨t, ht, rfl⟩ := h₁ z hz
    have h0t : 0 ∈ t := by
      rcases h₂ _ h.zero_mem t ht (hc0.symm ▸ h0) hz with h | h
      · exact Finset.singleton_subset_iff.1 h
      · obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces ht
        exact Finset.mem_singleton.1 (h hy) ▸ hy
    have hpair {v : ℝ} (hv : ∀ y ∈ t, y = v ∨ y = 0) : t = {0} ∨ t = {v, 0} := by
      by_cases hvt : v ∈ t
      · exact .inr (Finset.Subset.antisymm (fun y hy => by simpa using hv y hy)
          (by simp [Finset.insert_subset_iff, hvt, h0t]))
      · exact .inl (Finset.eq_singleton_iff_unique_mem.2 ⟨h0t, fun y hy =>
          (hv y hy).resolve_left (by rintro rfl; exact hvt hy)⟩)
    rcases h.subset_or t ht h0t with h' | h'
    · rcases hpair (v := p) fun y hy => by simpa using h' hy with rfl | rfl
      exacts [.inl hc0, .inr (.inl rfl)]
    · rcases hpair (v := q) fun y hy => by simpa [or_comm] using h' hy with rfl | rfl
      exacts [.inl hc0, .inr (.inr (by rw [Finset.pair_comm]))]
  by_cases hbx : c {0, q} ∈ x
  · refine .inr fun z hz => ?_
    rcases key hz with rfl | rfl | rfl
    · simp
    · -- the two edges do not belong to a chain
      have hpq := h.neg.trans h.pos
      rcases h₂ _ h.left_mem _ h.right_mem hz hbx with h' | h'
      · have := h' (Finset.mem_insert_self p _)
        simp [h.neg.ne, hpq.ne] at this
      · have := h' (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        simp [h.pos.ne', hpq.ne'] at this
    · simp
  · refine .inl fun z hz => ?_
    rcases key hz with rfl | rfl | rfl
    exacts [by simp, by simp, (hbx hz).elim]

end IsStarOfZero

end Supplements.RegularNeighbourhood
