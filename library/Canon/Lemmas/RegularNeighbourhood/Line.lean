/-
Subdivided segments of the real line.
-/
import Canon.Lemmas.PiecewiseLinear.RealSegment

/-!
# Subdivided segments

* `ComparisonTheorems.RegularNeighbourhood.lineComplex V`: the simplicial complex on the real line whose
  vertices are the points of the finite set `V` and whose edges join neighbouring vertices.
* `ComparisonTheorems.RegularNeighbourhood.space_lineComplex`: it covers the segment from the first to the
  last vertex.
-/

namespace ComparisonTheorems.RegularNeighbourhood

open Geometry Set

/-- The points of `s` are neighbours in `V`: they belong to `V`, and between two of them lies no
point of `V`. -/
def AreNeighbours (V s : Finset ℝ) : Prop :=
  s ⊆ V ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ v ∈ V, x < v → y ≤ v

variable {V s t : Finset ℝ} {p : ℝ}

/-- Neighbours are the first and the last of their set. -/
theorem AreNeighbours.eq_pair (h : AreNeighbours V s) (hs : s.Nonempty) :
    s = {s.min' hs, s.max' hs} := by
  ext v
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    rcases (s.min'_le v hv).eq_or_lt with h' | h'
    · exact .inl h'.symm
    · exact .inr ((s.le_max' v hv).antisymm (h.2 _ (s.min'_mem hs) _ (s.max'_mem hs) v (h.1 hv) h'))
  · rintro (rfl | rfl)
    exacts [s.min'_mem hs, s.max'_mem hs]

/-- The segment spanned by neighbours. -/
theorem AreNeighbours.convexHull_eq (h : AreNeighbours V s) (hs : s.Nonempty) :
    convexHull ℝ (s : Set ℝ) = Icc (s.min' hs) (s.max' hs) := by
  conv_lhs => rw [h.eq_pair hs]
  exact SimplicialComplex.convexHull_coe_pair (s.min'_le_max' hs)

/-- A point of `V` on the segment spanned by neighbours is one of them. -/
theorem AreNeighbours.mem_of_mem_convexHull (h : AreNeighbours V s) (hs : s.Nonempty) (hpV : p ∈ V)
    (hp : p ∈ convexHull ℝ (s : Set ℝ)) : p ∈ s := by
  rw [h.convexHull_eq hs] at hp
  rcases hp.1.eq_or_lt with h' | h'
  · exact h' ▸ s.min'_mem hs
  · exact (hp.2.antisymm (h.2 _ (s.min'_mem hs) _ (s.max'_mem hs) p hpV h')) ▸ s.max'_mem hs

/-- The simplicial complex on the real line with the vertices `V`, in which the edges join
neighbouring vertices. -/
def lineComplex (V : Finset ℝ) : SimplicialComplex ℝ ℝ where
  faces := {s | s.Nonempty ∧ AreNeighbours V s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2.1,
    fun x hx y hy => hs.2.2 x (hts hx) y (hts hy)⟩⟩
  indep := by
    rintro s ⟨hne, h⟩
    have hs := (h.eq_pair hne).subset
    rcases eq_or_ne (s.min' hne) (s.max' hne) with he | he
    · have : Subsingleton s := ⟨fun x y => Subtype.ext <| by
        have hx := hs x.2
        have hy := hs y.2
        simp only [he, Finset.mem_singleton, Finset.insert_eq_of_mem] at hx hy
        rw [hx, hy]⟩
      exact affineIndependent_of_subsingleton ℝ _
    · exact SimplicialComplex.affineIndependent_of_subset_pair he hs
  inter_subset_convexHull := by
    rintro s t ⟨hs, hsV⟩ ⟨ht, htV⟩ p ⟨hps, hpt⟩
    by_cases hp : p ∈ V
    · exact subset_convexHull ℝ _
        ⟨hsV.mem_of_mem_convexHull hs hp hps, htV.mem_of_mem_convexHull ht hp hpt⟩
    -- inside an edge: the two edges agree
    have key {s : Finset ℝ} (h : AreNeighbours V s) (hs : s.Nonempty)
        (hps : p ∈ convexHull ℝ (s : Set ℝ)) : s.min' hs < p ∧ p < s.max' hs := by
      rw [h.convexHull_eq hs] at hps
      exact ⟨hps.1.lt_of_ne fun h' => hp (h' ▸ h.1 (s.min'_mem hs)),
        hps.2.lt_of_ne fun h' => hp (h' ▸ h.1 (s.max'_mem hs))⟩
    have hle {s t : Finset ℝ} (hs : s.Nonempty) (ht : t.Nonempty) (h : AreNeighbours V s)
        (h' : AreNeighbours V t) (hps : p ∈ convexHull ℝ (s : Set ℝ))
        (hpt : p ∈ convexHull ℝ (t : Set ℝ)) : t.min' ht ≤ s.min' hs ∧ s.max' hs ≤ t.max' ht := by
      constructor
      · refine not_lt.1 fun hlt => ?_
        exact ((key h hs hps).2.trans_le (h.2 _ (s.min'_mem hs) _ (s.max'_mem hs) _
          (h'.1 (t.min'_mem ht)) hlt)).not_gt (key h' ht hpt).1
      · exact h.2 _ (s.min'_mem hs) _ (s.max'_mem hs) _ (h'.1 (t.max'_mem ht))
          ((key h hs hps).1.trans (key h' ht hpt).2)
    have h₁ := hle hs ht hsV htV hps hpt
    have h₂ := hle ht hs htV hsV hpt hps
    have hst : s = t := by
      rw [hsV.eq_pair hs, htV.eq_pair ht, h₁.1.antisymm h₂.1, h₁.2.antisymm h₂.2]
    rw [hst, inter_self]
    exact hpt

/-- The complex with finitely many vertices on the line has finitely many faces. -/
theorem finite_faces_lineComplex (V : Finset ℝ) : (lineComplex V).faces.Finite :=
  V.powerset.finite_toSet.subset fun _ hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.1)

/-- The vertices of the complex are the given points. -/
theorem mem_vertices_lineComplex : p ∈ (lineComplex V).vertices ↔ p ∈ V := by
  refine ⟨fun h => h.2.1 (Finset.mem_singleton_self p), fun h => ⟨Finset.singleton_nonempty p,
    Finset.singleton_subset_iff.2 h, fun x hx y hy v _ hxv => ?_⟩⟩
  rw [Finset.mem_singleton.1 hx] at hxv
  exact (Finset.mem_singleton.1 hy).trans_le hxv.le

/-- A vertex and the next one span an edge. -/
theorem pair_mem_faces_lineComplex {q : ℝ} (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≤ q)
    (h : ∀ v ∈ V, p < v → q ≤ v) : {p, q} ∈ (lineComplex V).faces := by
  refine ⟨Finset.insert_nonempty _ _, ?_, fun x hx y hy v hv hxv => ?_⟩
  · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq⟩
  · have hx : p ≤ x := by
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [le_rfl, (Finset.mem_singleton.1 hx).symm ▸ hpq]
    have hy : y ≤ q := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [hpq, (Finset.mem_singleton.1 hy).le]
    exact hy.trans (h v hv (hx.trans_lt hxv))

/-- A simplex with the vertex `p`, whose neighbours are `q` and `r`, is this vertex or an edge from
it to one of the two. -/
theorem eq_of_mem_faces_lineComplex {q r : ℝ} (hs : s ∈ (lineComplex V).faces) (hp : p ∈ s)
    (hq : q ∈ V) (hr : r ∈ V) (hqp : q < p) (hpr : p < r) (h : ∀ v ∈ V, v ≤ q ∨ v = p ∨ r ≤ v) :
    s = {p} ∨ s = {q, p} ∨ s = {p, r} := by
  have hl {v : ℝ} (hv : v ∈ s) (hvp : v < p) : v = q ∧ ∀ w ∈ s, w ≤ p := by
    refine ⟨((h v (hs.2.1 hv)).resolve_right ?_).antisymm ?_,
      fun w hw => hs.2.2 v hv w hw p (hs.2.1 hp) hvp⟩
    · rintro (rfl | h)
      exacts [hvp.false, (hvp.trans hpr).not_ge h]
    · by_contra! hvq
      exact hqp.not_ge (hs.2.2 v hv p hp q hq hvq)
  have hg {v : ℝ} (hv : v ∈ s) (hpv : p < v) : v = r ∧ ∀ w ∈ s, p ≤ w := by
    refine ⟨(hs.2.2 p hp v hv r hr hpr).antisymm (((h v (hs.2.1 hv)).resolve_left
      (hqp.trans hpv).not_ge).resolve_left hpv.ne'), fun w hw => ?_⟩
    by_contra! hwp
    exact hpv.not_ge (hs.2.2 w hw v hv p (hs.2.1 hp) hwp)
  by_cases h₁ : ∃ v ∈ s, v < p
  · obtain ⟨v, hv, hvp⟩ := h₁
    obtain ⟨rfl, hle⟩ := hl hv hvp
    refine .inr (.inl (Finset.Subset.antisymm (fun w hw => ?_) ?_))
    · rcases (hle w hw).lt_or_eq with h | rfl
      · simp [(hl hw h).1]
      · simp
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hv, hp⟩
  by_cases h₂ : ∃ v ∈ s, p < v
  · obtain ⟨v, hv, hpv⟩ := h₂
    obtain ⟨rfl, hle⟩ := hg hv hpv
    refine .inr (.inr (Finset.Subset.antisymm (fun w hw => ?_) ?_))
    · rcases (hle w hw).lt_or_eq with h | rfl
      · simp [(hg hw h).1]
      · simp
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hp, hv⟩
  push Not at h₁ h₂
  exact .inl (Finset.eq_singleton_iff_unique_mem.2
    ⟨hp, fun v hv => (h₂ v hv).antisymm (h₁ v hv)⟩)

/-- The complex covers the segment from the first to the last vertex. -/
theorem space_lineComplex (hV : V.Nonempty) :
    (lineComplex V).space = Icc (V.min' hV) (V.max' hV) := by
  ext p
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨hs, h⟩, hp⟩
    rw [h.convexHull_eq hs] at hp
    exact ⟨(V.min'_le _ (h.1 (s.min'_mem hs))).trans hp.1,
      hp.2.trans (V.le_max' _ (h.1 (s.max'_mem hs)))⟩
  · intro hp
    have h₁ : (V.filter (· ≤ p)).Nonempty := ⟨_, Finset.mem_filter.2 ⟨V.min'_mem hV, hp.1⟩⟩
    have h₂ : (V.filter (p ≤ ·)).Nonempty := ⟨_, Finset.mem_filter.2 ⟨V.max'_mem hV, hp.2⟩⟩
    set a := (V.filter (· ≤ p)).max' h₁
    set b := (V.filter (p ≤ ·)).min' h₂
    have ha : a ∈ V ∧ a ≤ p := Finset.mem_filter.1 (Finset.max'_mem _ h₁)
    have hb : b ∈ V ∧ p ≤ b := Finset.mem_filter.1 (Finset.min'_mem _ h₂)
    have hab := ha.2.trans hb.2
    refine ⟨{a, b}, pair_mem_faces_lineComplex ha.1 hb.1 hab fun v hv hav => ?_, ?_⟩
    · refine Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hv, ?_⟩)
      by_contra hpv
      exact hav.not_ge (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hv, (not_le.1 hpv).le⟩))
    · rw [SimplicialComplex.convexHull_coe_pair hab]
      exact ⟨ha.2, hb.2⟩

end ComparisonTheorems.RegularNeighbourhood
