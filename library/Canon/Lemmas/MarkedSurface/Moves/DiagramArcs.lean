/-
The vertices, edges and charts of a simple diagram.
-/
import Canon.Lemmas.MarkedSurface.Moves.DiagramEdges
import Canon.Lemmas.MarkedSurface.Moves.EdgeArms
import Canon.Lemmas.MarkedSurface.Moves.VertexCharts

/-!
# The chart system of a simple diagram

A simple diagram on a surface with finitely many marked points is cut into finitely many arcs
between *vertices*, each vertex with a star chart, each arc with a disc of a line chart round
its middle part.

* `MarkedSurface.IsSimpleDiagram.exists_vertices_arcs`: the vertices are the ends of the edges of
  `MarkedSurface.IsSimpleDiagram.exists_edges`, with the pairwise disjoint vertex charts of
  `MarkedSurface.IsSimpleDiagram.exists_vertexCharts`; the edges are recorded as sets: they are
  arcs between vertices, cover the diagram, contain no vertex other than their ends, and meet
  one another in vertices only.
* `MarkedSurface.IsSimpleDiagram.exists_vertices_edges`: the chart system: in addition, each end
  of an edge is an arm of the star of its vertex (`MarkedSurface.exists_arms_edgeDiscs`), and
  the part of each edge between the points of radius `1 / 4` of its two arms is the real
  diameter of the closed unit disc of a line chart, the discs of different edges being
  disjoint.
-/

open scoped Topology

open Set

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- **The vertices and arcs of a simple diagram.**  A simple diagram `L` on a Hausdorff space
with finitely many marked points is a finite union of arcs `Z j` between *vertices*: finitely
many points of `L`, among them the marked points of `L`, with pairwise disjoint star charts
`(Ω v, c v, dirs v)` whose images contain the closed disc (half disc, at a marked point of the
boundary) of radius `3`, the charts at marked points inside a given neighbourhood `W` of the
marked points.  An arc contains no vertex other than its two ends, two arcs meet in vertices
only, and every arc without its ends lies in the domain of one line chart of `L`. -/
theorem IsSimpleDiagram.exists_vertices_arcs [T2Space S] (hM : M.Finite)
    (hL : IsSimpleDiagram M L) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ (𝒱 : Finset S) (Ω : S → Set S) (c : S → S → ℂ) (dirs : S → Finset ℂ) (k : ℕ)
      (x : Fin k → Bool → S) (Z : Fin k → Set S),
      -- the vertices
      (∀ v ∈ 𝒱, v ∈ L) ∧ (∀ m ∈ L ∩ M, m ∈ 𝒱) ∧
      (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v')) ∧
      (∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ Ω v ∩ M ⊆ {v} ∧ (v ∈ M → Ω v ⊆ W) ∧
        (∀ w ∈ dirs v, ‖w‖ = 1) ∧ (v ∉ M → dirs v = {1, -1}) ∧
        L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v) ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧
            Metric.closedBall 0 3 ⊆ e.target) ∨
          (v ∈ M ∧ (∀ w ∈ dirs v, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω v ∧ (∀ y ∈ Ω v, (e y : ℂ) = c v y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))) ∧
      -- the edges, as sets
      ⋃ j, Z j = L ∧
      (∀ j, x j false ∈ 𝒱 ∧ x j true ∈ 𝒱 ∧ Jordan.IsArc (Z j) (x j false) (x j true)) ∧
      (∀ j, ∀ v ∈ 𝒱, v ∈ Z j → ∃ b, x j b = v) ∧
      (∀ j j', j ≠ j' → Z j ∩ Z j' ⊆ (𝒱 : Set S)) ∧
      ∀ j, ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧
        Z j \ {x j false, x j true} ⊆ ψ.source := by
  classical
  obtain ⟨k, h, hc, hinj, hU, hmeet, hnoM, hψ⟩ := hL.exists_edges hM
  have h01 : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) <;> simp
  have hZL : ∀ j, h j '' Icc 0 1 ⊆ L := fun j => by
    rw [← hU]
    exact subset_iUnion (fun j => h j '' Icc 0 1) j
  -- the vertices: the ends of the edges
  obtain ⟨𝒱, h𝒱⟩ : ∃ 𝒱 : Finset S, ∀ y, y ∈ 𝒱 ↔ ∃ j, ∃ b : Bool, h j (if b then 1 else 0) = y :=
    ⟨Finset.univ.image fun p : Fin k × Bool => h p.1 (if p.2 then 1 else 0), fun y => by simp⟩
  have h𝒱0 : ∀ j, h j 0 ∈ 𝒱 := fun j => (h𝒱 _).2 ⟨j, false, by simp⟩
  have h𝒱1 : ∀ j, h j 1 ∈ 𝒱 := fun j => (h𝒱 _).2 ⟨j, true, by simp⟩
  have h𝒱L : ∀ v ∈ 𝒱, v ∈ L := by
    intro v hv
    obtain ⟨j, b, rfl⟩ := (h𝒱 v).1 hv
    exact hZL j (mem_image_of_mem _ (h01 b))
  -- a vertex on an edge is an end of the edge
  have hend : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, h j t ∈ 𝒱 → t = 0 ∨ t = 1 := by
    intro j t ht hv
    obtain ⟨j', b, hb⟩ := (h𝒱 _).1 hv
    by_cases hj : j = j'
    · subst hj
      have h2 := hinj j (h01 b) ht hb
      cases b
      · left
        simpa using h2.symm
      · right
        simpa using h2.symm
    · exact (hmeet j j' hj t ht _ (h01 b) hb.symm).1
  obtain ⟨Ω, c, dirs, hdisj, hvert⟩ := hL.exists_vertexCharts hM hW hMW 𝒱 h𝒱L
  refine ⟨𝒱, Ω, c, dirs, k, fun j b => h j (if b then 1 else 0), fun j => h j '' Icc 0 1, h𝒱L,
    ?_, hdisj, hvert, hU, fun j => ?_, ?_, ?_, fun j => ?_⟩
  · -- the marked points of the diagram are vertices
    rintro m ⟨hmL, hmM⟩
    rw [← hU] at hmL
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hmL
    have h2 : t = 0 ∨ t = 1 := by
      by_contra hne
      push Not at hne
      exact hnoM j t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ hmM
    rcases h2 with rfl | rfl
    · exact h𝒱0 j
    · exact h𝒱1 j
  · exact ⟨by simpa using h𝒱0 j, by simpa using h𝒱1 j, h j, hc j, hinj j, rfl, by simp, by simp⟩
  · rintro j v hv ⟨t, ht, rfl⟩
    rcases hend j t ht hv with rfl | rfl
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  · rintro j j' hjj' y ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
    rcases (hmeet j j' hjj' s hs t ht hst.symm).1 with rfl | rfl
    · exact h𝒱0 j
    · exact h𝒱1 j
  · obtain ⟨ψ, hψ1, hψ2⟩ := hψ j
    refine ⟨ψ, hψ1, ?_⟩
    rintro y ⟨⟨t, ht, rfl⟩, hy⟩
    refine hψ2 (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩)
    · rintro rfl
      exact hy (by simp)
    · rintro rfl
      exact hy (by simp)

/-- **The chart system of a simple diagram.**  A simple diagram `L` on a Hausdorff space with
finitely many marked points `M`, and an open set `W` round the marked points, have

* *vertices*: finitely many points `𝒱` of `L`, among them the marked points of `L`, with
  pairwise disjoint star charts: the coordinate `c v` on `Ω v` vanishes at `v`, its image
  contains the closed disc of radius `3` (the closed half disc, for a half-planar chart at a
  marked point), and `L` is the star with the unit directions `dirs v` there, the real axis at
  an unmarked vertex; `Ω v` contains no marked point other than `v`, and lies in `W` if `v` is
  marked;
* *edges*: arcs `Z j` from the vertex `x j false` to the vertex `x j true` which cover `L`; the
  end of `Z j` at `x j b` is the arm of radius `2` in the direction `u j b`, and `Z j` meets
  the closed discs of radius `2` of the vertex charts in these arms only;
* *edge discs*: line charts `φ j` of `L` off the marked points whose image contains the closed
  unit disc, with pairwise disjoint closed unit discs that contain no vertex; the real diameter
  of the disc of `φ j` lies in `Z j`, its two ends lie in vertex discs of radius less than
  `1 / 2`, and the open disc contains the two arms of `Z j` between the radii `1 / 2` and `2`
  and all of `Z j` outside the open vertex discs of radius `2`. -/
theorem IsSimpleDiagram.exists_vertices_edges [T2Space S] (hM : M.Finite) {L : Set S}
    (hL : IsSimpleDiagram M L) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ (𝒱 : Finset S) (Ω : S → Set S) (c : S → S → ℂ) (dirs : S → Finset ℂ) (k : ℕ)
      (x : Fin k → Bool → S) (u : Fin k → Bool → ℂ) (Z : Fin k → Set S)
      (φ : Fin k → OpenPartialHomeomorph S ℂ),
      -- the vertices
      (∀ v ∈ 𝒱, v ∈ L) ∧ (∀ m ∈ L ∩ M, m ∈ 𝒱) ∧
      (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, v ≠ v' → Disjoint (Ω v) (Ω v')) ∧
      (∀ v ∈ 𝒱, v ∈ Ω v ∧ c v v = 0 ∧ Ω v ∩ M ⊆ {v} ∧ (v ∈ M → Ω v ⊆ W) ∧
        (∀ w ∈ dirs v, ‖w‖ = 1) ∧ (v ∉ M → dirs v = {1, -1}) ∧
        L ∩ Ω v = Ω v ∩ c v ⁻¹' star (dirs v) ∧
        ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω v ∧ (∀ y ∈ Ω v, e y = c v y) ∧
            Metric.closedBall 0 3 ⊆ e.target) ∨
          (v ∈ M ∧ (∀ w ∈ dirs v, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
            e.source = Ω v ∧ (∀ y ∈ Ω v, (e y : ℂ) = c v y) ∧
            {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target))) ∧
      -- the edges
      ⋃ j, Z j = L ∧
      (∀ j, x j false ∈ 𝒱 ∧ x j true ∈ 𝒱 ∧ Jordan.IsArc (Z j) (x j false) (x j true)) ∧
      (∀ j b, u j b ∈ dirs (x j b) ∧
        Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ 0 ((2 : ℝ) • u j b) ⊆ Z j) ∧
      (∀ j, ∀ v ∈ 𝒱, Z j ∩ (Ω v ∩ c v ⁻¹' Metric.closedBall 0 2) ⊆
        {y | ∃ b, x j b = v ∧ c v y ∈ segment ℝ 0 ((2 : ℝ) • u j b)}) ∧
      -- the edge discs
      (∀ j, Metric.closedBall 0 1 ⊆ (φ j).target ∧ (φ j).source ∩ M = ∅ ∧
        φ j '' (L ∩ (φ j).source) = {z | z.im = 0} ∩ (φ j).target ∧
        (φ j).symm '' (Metric.closedBall 0 1 ∩ {z | z.im = 0}) ⊆ Z j ∧
        (∀ v ∈ 𝒱, v ∉ (φ j).symm '' Metric.closedBall 0 1) ∧
        (∀ s ∈ ({1, -1} : Set ℂ), ∃ v ∈ 𝒱, (φ j).symm s ∈ Ω v ∧
          ‖c v ((φ j).symm s)‖ < 1 / 2) ∧
        (∀ b, Ω (x j b) ∩ c (x j b) ⁻¹' segment ℝ ((1 / 2 : ℝ) • u j b) ((2 : ℝ) • u j b) ⊆
          (φ j).symm '' Metric.ball 0 1) ∧
        Z j \ ⋃ v ∈ 𝒱, Ω v ∩ c v ⁻¹' Metric.ball 0 2 ⊆ (φ j).symm '' Metric.ball 0 1) ∧
      ∀ j j', j ≠ j' → Disjoint ((φ j).symm '' Metric.closedBall 0 1)
        ((φ j').symm '' Metric.closedBall 0 1) := by
  obtain ⟨𝒱, Ω, c, dirs, k, x, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    hL.exists_vertices_arcs hM hW hMW
  obtain ⟨u, φ, h10, h11, h12, h13⟩ := exists_arms_edgeDiscs (M := M) h3
    (fun v hv => ⟨(h4 v hv).1, (h4 v hv).2.1, (h4 v hv).2.2.2.2.1, (h4 v hv).2.2.2.2.2.2.1,
      (h4 v hv).2.2.2.2.2.2.2.imp id fun h => ⟨h.2.1, h.2.2⟩⟩) h5 h6 h7 h8 h9
  exact ⟨𝒱, Ω, c, dirs, k, x, u, Z, φ, h1, h2, h3, h4, h5, h6, h10, h11, h12, h13⟩

end MarkedSurface
