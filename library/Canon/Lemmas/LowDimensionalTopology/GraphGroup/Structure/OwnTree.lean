/-
A graph of groups is realised on its tree.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Tree
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Realisation

/-!
# The realisation on the tree of a graph of groups

The group of a graph of groups acts on the tree of the graph.  The cosets of the identity and
the elements of the darts realise the graph of groups there, so what is proved of realisations
applies to every graph of groups.

## Main definitions

* `LowDimensionalTopology.GraphGroup.treeRealisation`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- Translation of the coset of the identity. -/
theorem smul_one_vertex (g : Γ.Group) (v : V) :
    g • (⟨v, ((1 : Γ.Group) : Γ.Group ⧸ _)⟩ : Γ.Vertex) = ⟨v, (g : Γ.Group)⟩ :=
  Γ.vertex_eq_iff.2 ⟨rfl, by simp⟩

/-- **The realisation of a graph of groups on its tree.** -/
def treeRealisation : Realisation Γ Γ.Group Γ.tree where
  pos v := ⟨v, ((1 : Γ.Group) : Γ.Group ⧸ _)⟩
  elem := Γ.dart
  incl := Γ.vert
  incl_injective := Γ.vert_injective
  range_incl v := by
    ext g
    rw [MulAction.mem_stabilizer_iff, Γ.smul_one_vertex, Γ.vertex_eq_iff]
    simp
  elem_rev := Γ.dart_rev
  elem_parent := Γ.dart_parent
  adj d := by
    rw [Γ.smul_one_vertex]
    exact Γ.tree_adj_iff.2 ⟨d, 1, rfl, by rw [one_mul]⟩
  edge_iff d a := by
    have h := Γ.dart_coset_eq_iff (d := d) (1 : Γ.Group) a.2 (one_mem _)
    rw [mul_one, inv_mem_iff, Γ.vertOf_mem a.2, Γ.vertOf_one, one_mul, one_mul, one_mul] at h
    rw [← mul_smul, Γ.smul_one_vertex, Γ.smul_one_vertex]
    exact h.symm
  tr_eq d a ha := by
    rw [mul_assoc, Γ.vert_mul_dart ha, inv_mul_cancel_left]
  pos_inj v w g h := by
    rw [Γ.smul_one_vertex] at h
    exact (Γ.vertex_eq_iff.1 h).1
  pos_cover := by
    rintro ⟨v, x⟩
    induction x using QuotientGroup.induction_on with | H g =>
    exact ⟨v, g, Γ.smul_one_vertex g v⟩
  dart_cover v x h := by
    obtain ⟨d, g, hv, rfl⟩ := Γ.tree_adj_iff.1 h
    obtain ⟨rfl, -⟩ := Γ.vertex_eq_iff.1 hv
    refine ⟨d, rfl, g, by rw [Γ.smul_one_vertex, ← hv], ?_⟩
    rw [← mul_smul, Γ.smul_one_vertex]
  dart_inj d d' g hs hfix h := by
    rw [Γ.smul_one_vertex] at hfix
    rw [← mul_smul, Γ.smul_one_vertex, Γ.smul_one_vertex] at h
    exact Γ.dart_unique (x := g) (x' := 1) (hfix.trans (by rw [hs])) (by rw [one_mul]; exact h)

end LowDimensionalTopology.GraphGroup
