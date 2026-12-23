import Canon.Lemmas.FareySet.Faces
import Canon.QuantumTeichmuller.ClusterSeed

/-!
# The cluster seed of a triangulated polygon

The exchange matrix of a triangulated polygon is the adjacency matrix of its diagonals: two
diagonals are adjacent if they share a vertex and no edge of the triangulation runs between them.
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The edges `i` and `j` of a triangulated polygon share a vertex, `i` comes before `j` clockwise
at this vertex, and there are no edges of the triangulation between them. -/
def IsJustBefore (T : IdealTriangulation G p cusp ι) (i j : ι) : Prop :=
  ∃ v x y : C, sbtw v x y ∧ T.label s(v, y) = some i ∧ T.label s(v, x) = some j ∧
    ∀ z, sbtw x z y → ¬ T.IsEdge s(v, z)

variable (T : IdealTriangulation G p cusp ι) {i j : ι}

/-- Two consecutive edges at a vertex are sides of one triangle. -/
theorem nonempty_cornerSet_iff : (T.cornerSet j i).Nonempty ↔ T.IsJustBefore i j := by
  constructor
  · rintro ⟨⟨v, x, y⟩, h, hj, hi, hxy⟩
    exact ⟨v, x, y, h, hi, hj, fun z hz hv => hxy.not_crosses hv
      (crosses_iff.2 (Or.inr ⟨hz, h.cyclic_right⟩))⟩
  · rintro ⟨v, x, y, h, hi, hj, hz⟩
    have hi' := T.isEdge_of_label_eq_some hi
    obtain ⟨z, hxz, hx, hv⟩ := T.exists_face (T.isEdge_comm.1 (T.isEdge_of_label_eq_some hj))
      h.cyclic_left
    obtain rfl : z = y := by
      by_contra hne
      rcases sbtw_or_sbtw hx.ne (fun h' => sbtw_irrefl_right (h' ▸ h)) hne with h1 | h1
      · exact hz z h1 (T.isEdge_comm.1 hv)
      · exact hx.not_crosses hi' (crosses_iff.2 (Or.inr ⟨h1, hxz.cyclic_left⟩))
    exact ⟨⟨v, x, z⟩, h, hj, hi, hx⟩

variable {T} [Subsingleton G]

/-- In a polygon every edge has a single lift. -/
theorem eq_of_label_eq {s t : Sym2 C} (hs : T.label s = some i) (ht : T.label t = some i) :
    s = t := by
  obtain ⟨g, rfl⟩ := T.exists_smul_eq s t i hs ht
  simp [Subsingleton.elim g 1]

/-- In a polygon two edges have at most one corner. -/
theorem eq_and_notMem_of_mem_cornerSet {a b : C × C × C} (ha : a ∈ T.cornerSet i j) :
    (b ∈ T.cornerSet i j → b = a) ∧ b ∉ T.cornerSet j i := by
  obtain ⟨v, x, y⟩ := a
  obtain ⟨v', x', y'⟩ := b
  obtain ⟨h, h1, h2, -⟩ := ha
  have key {x' y' : C} (h1' : s(v', x') = s(v, x)) (h2' : s(v', y') = s(v, y)) :
      v' = v ∧ x' = x ∧ y' = y := by
    obtain rfl : v' = v := by
      have m1 := Sym2.mem_iff.1 (h1' ▸ Sym2.mem_mk_left v' x')
      have m2 := Sym2.mem_iff.1 (h2' ▸ Sym2.mem_mk_left v' y')
      refine m1.elim id fun e1 => m2.elim id fun e2 => ?_
      exact absurd (e1.symm.trans e2) fun e => sbtw_irrefl_right (e ▸ h)
    exact ⟨rfl, Sym2.congr_right.1 h1', Sym2.congr_right.1 h2'⟩
  constructor
  · rintro ⟨-, h1', h2', -⟩
    obtain ⟨rfl, rfl, rfl⟩ := key (eq_of_label_eq h1' h1) (eq_of_label_eq h2' h2)
    rfl
  · rintro ⟨h', h2', h1', -⟩
    obtain ⟨rfl, rfl, rfl⟩ := key (eq_of_label_eq h1' h1) (eq_of_label_eq h2' h2)
    exact h.not_sbtw h'.cyclic_left

open scoped Classical in
/-- In a polygon two consecutive edges have one corner. -/
theorem cornerCount_eq_ite_isJustBefore :
    T.cornerCount j i = if T.IsJustBefore i j then 1 else 0 := by
  rw [cornerCount, ← T.nonempty_cornerSet_iff]
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    rw [Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun b => (eq_and_notMem_of_mem_cornerSet ha).1⟩]
    simp
  · simp [Set.not_nonempty_iff_eq_empty.1 h]

open scoped Classical in
/-- **The exchange matrix of a triangulated polygon.** For diagonals `i` and `j` the entry is `1` if
they share a vertex, `i` comes before `j` clockwise at this vertex, and there are no edges of the
triangulation between them; it is `-1` if this holds for `j` and `i`, and else `0`. -/
theorem exchangeMatrix_eq_ite (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    T.exchangeMatrix i j =
      if T.IsJustBefore i j then 1 else if T.IsJustBefore j i then -1 else 0 := by
  have h : T.IsJustBefore i j → ¬ T.IsJustBefore j i := by
    simp only [← nonempty_cornerSet_iff]
    exact fun ⟨a, ha⟩ ⟨b, hb⟩ => (eq_and_notMem_of_mem_cornerSet ha).2 hb
  rw [exchangeMatrix, Matrix.of_apply, if_pos ⟨hi, hj⟩, adjacency,
    cornerCount_eq_ite_isJustBefore, cornerCount_eq_ite_isJustBefore]
  split_ifs <;> simp_all

end FareySet.IdealTriangulation
