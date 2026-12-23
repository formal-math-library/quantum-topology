import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Coefficients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MergedStrand
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Pivot

/-!
# Webs that differ in the strand of one index

Let two webs differ in one index, which belongs to another strand at one vertex and at its two
edges. If the index is split off both edges, then it is a pivot. After the elimination it can merge
with its new strand. So an open substack of the web in which the index is split off has maps to both
webs.

## Main definitions

* `WebsterWilliamson.Web.Move W W'`: an index is moved to another strand.
* `WebsterWilliamson.Web.Move.web`: the web in which the index is split off both edges.
* `WebsterWilliamson.Web.Move.pivot`: the index as a pivot.
* `WebsterWilliamson.Web.Move.source`, `WebsterWilliamson.Web.Move.target`: the index merges with
  its old or its new strand.
-/

open CategoryTheory

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace Web

/-- An index is moved to another strand at a vertex and at its two edges. The webs have the same
graph, and the same partitions otherwise. -/
structure Move (W W' : Web N) where
  /-- The vertices of the webs correspond. -/
  vertex : W'.Vertex ≃ W.Vertex
  /-- The edges of the webs correspond. -/
  edge : W'.Edge ≃ W.Edge
  left_vertex (a : W'.Vertex) : W.left (vertex a) = edge (W'.left a)
  right_vertex (a : W'.Vertex) : W.right (vertex a) = edge (W'.right a)
  /-- The vertex where the index is moved. -/
  center : W'.Vertex
  /-- The index. -/
  index : Fin N
  left_ne_right : W'.left center ≠ W'.right center
  vertex_eq_iff (a : W'.Vertex) {i j : Fin N} (h : a = center → i ≠ index ∧ j ≠ index) :
    W.vertex (vertex a) i = W.vertex (vertex a) j ↔ W'.vertex a i = W'.vertex a j
  edge_eq_iff (x : W'.Edge) {i j : Fin N}
    (h : x = W'.left center ∨ x = W'.right center → i ≠ index ∧ j ≠ index) :
    W.edge (edge x) i = W.edge (edge x) j ↔ W'.edge x i = W'.edge x j
  edge_right_eq (i : Fin N) : W'.vertex center i = W'.vertex center index →
    W'.edge (W'.right center) i = W'.edge (W'.right center) index

namespace Move

variable {W W' : Web N} (m : W.Move W')

/-- The web in which the index is split off the edge on the left. -/
abbrev leftWeb : Web N :=
  W.splitOff (W.left (m.vertex m.center)) m.index

/-- The web in which the index is split off both edges. -/
abbrev web : Web N :=
  m.leftWeb.splitOff (W.right (m.vertex m.center)) m.index

theorem left_ne_right' : W.left (m.vertex m.center) ≠ W.right (m.vertex m.center) := by
  rw [m.left_vertex, m.right_vertex]
  exact fun h ↦ m.left_ne_right (m.edge.injective h)

theorem web_edge_eq_iff {x : W.Edge}
    (hx : x = W.left (m.vertex m.center) ∨ x = W.right (m.vertex m.center)) {i j : Fin N} :
    m.web.edge x i = m.web.edge x j ↔
      i = j ∨ i ≠ m.index ∧ j ≠ m.index ∧ W.edge x i = W.edge x j := by
  obtain rfl | rfl := hx
  · refine .trans ?_ (W.splitEdge_self_eq_iff _ m.index)
    exact Eq.to_iff (congrArg₂ Eq (congrFun (m.leftWeb.splitEdge_of_ne _ _ m.left_ne_right') i)
      (congrFun (m.leftWeb.splitEdge_of_ne _ _ m.left_ne_right') j))
  · refine (m.leftWeb.splitEdge_self_eq_iff _ m.index).trans ?_
    have h : m.leftWeb.edge (W.right (m.vertex m.center)) = W.edge _ :=
      W.splitEdge_of_ne _ _ m.left_ne_right'.symm
    rw [h]

theorem web_edge_of_ne {x : W.Edge}
    (hl : x ≠ W.left (m.vertex m.center)) (hr : x ≠ W.right (m.vertex m.center)) :
    m.web.edge x = W.edge x :=
  (m.leftWeb.splitEdge_of_ne _ _ hr).trans (W.splitEdge_of_ne _ _ hl)

/-- The index merges with its old strand. -/
def source : m.web.Hom W :=
  (W.fromSplitOff _ _).comp (m.leftWeb.fromSplitOff _ _)

/-- The index is a strand of colour one on both edges. -/
@[simps]
def pivot : m.web.Pivot where
  vertex := m.vertex m.center
  index := m.index
  eq_of_left _ h := ((m.web_edge_eq_iff (.inl rfl)).1 h).resolve_right fun h ↦ h.2.1 rfl
  eq_of_right _ h := ((m.web_edge_eq_iff (.inr rfl)).1 h).resolve_right fun h ↦ h.2.1 rfl

theorem blocks_center_eq_iff {i j : Fin N} :
    m.pivot.blocks (m.vertex m.center) i = m.pivot.blocks (m.vertex m.center) j ↔
      i = j ∨ i ≠ m.index ∧ j ≠ m.index ∧ W'.vertex m.center i = W'.vertex m.center j :=
  m.pivot.blocks_vertex_eq_iff.trans (or_congr_right (and_congr_right fun hi ↦
    and_congr_right fun hj ↦ m.vertex_eq_iff _ fun _ ↦ ⟨hi, hj⟩))

theorem edge_apply_eq_iff {x : W'.Edge} (hx : x = W'.left m.center ∨ x = W'.right m.center)
    {i j : Fin N} : m.web.edge (m.edge x) i = m.web.edge (m.edge x) j ↔
      i = j ∨ i ≠ m.index ∧ j ≠ m.index ∧ W'.edge x i = W'.edge x j := by
  rw [m.web_edge_eq_iff (by rwa [m.left_vertex, m.right_vertex, m.edge.apply_eq_iff_eq,
    m.edge.apply_eq_iff_eq])]
  exact or_congr_right (and_congr_right fun hi ↦ and_congr_right fun hj ↦
    m.edge_eq_iff _ fun _ ↦ ⟨hi, hj⟩)

theorem edge_apply_of_ne {x : W'.Edge} (hl : x ≠ W'.left m.center) (hr : x ≠ W'.right m.center)
    {i j : Fin N} : m.web.edge (m.edge x) i = m.web.edge (m.edge x) j ↔
      W'.edge x i = W'.edge x j := by
  rw [m.web_edge_of_ne]
  · exact m.edge_eq_iff _ fun h ↦ (h.elim hl hr).elim
  · rwa [m.left_vertex, Ne, m.edge.apply_eq_iff_eq]
  · rwa [m.right_vertex, Ne, m.edge.apply_eq_iff_eq]

/-- The index merges with its new strand. -/
def target : m.pivot.web.Hom W' where
  vertex := m.vertex
  edge := m.edge
  left_vertex := m.left_vertex
  right_vertex := m.right_vertex
  vertex_eq a i j h := by
    obtain rfl | ha := eq_or_ne a m.center
    · obtain rfl | h := m.blocks_center_eq_iff.1 h
      exacts [rfl, h.2.2]
    · exact (m.vertex_eq_iff _ fun h ↦ (ha h).elim).1
        ((m.pivot.blocks_of_ne fun h ↦ ha (m.vertex.injective h)) ▸ h)
  edge_eq x i j h := by
    by_cases hx : x = W'.left m.center ∨ x = W'.right m.center
    · obtain rfl | h := (m.edge_apply_eq_iff hx).1 h
      exacts [rfl, h.2.2]
    · rw [not_or] at hx
      exact (m.edge_apply_of_ne hx.1 hx.2).1 h

theorem isMerge_target : m.target.IsMerge m.center m.index where
  bijective_vertex := m.vertex.bijective
  bijective_edge := m.edge.bijective
  left_ne_right := m.left_ne_right
  vertex_eq ha i j h := (congrFun (m.pivot.blocks_of_ne fun h ↦ ha (m.vertex.injective h)) i).trans
    (((m.vertex_eq_iff _ fun h ↦ (ha h).elim).2 h).trans
      (congrFun (m.pivot.blocks_of_ne fun h ↦ ha (m.vertex.injective h)) j).symm)
  edge_eq hl hr _ _ := (m.edge_apply_of_ne hl hr).2
  vertex_eq_iff _ _ := m.blocks_center_eq_iff
  edge_eq_iff hx _ _ := m.edge_apply_eq_iff hx
  edge_right_eq := m.edge_right_eq

end Move

end Web

end WebsterWilliamson
