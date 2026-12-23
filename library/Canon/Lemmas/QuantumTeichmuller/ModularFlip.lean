/-
Lemmas on diagonal exchanges and the classes of pairs of triangulations in the modular groupoid.
-/
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.FareySet.SquareSymmetry

/-!
# Diagonal exchanges and classes of pairs

The flips of the modular groupoid are the classes of the pairs of a diagonal exchange, with any
indexing of the edges of the second triangulation.  This file collects what is needed to
compute with them: a diagonal exchange changes the set of edges, so that a re-indexing of a
triangulation is never a diagonal exchange of it; the pairs in the class of a diagonal exchange
are diagonal exchanges; and the rotation of the square by one vertex carries each of its two
triangulations to a re-indexing of the other.

## Main results

* `FareySet.IdealTriangulation.IsFlip.exists_label_eq_not_isEdge`,
  `FareySet.IdealTriangulation.IsFlip.not_forall_isEdge_iff`: a diagonal exchange changes the
  set of edges.
* `FareySet.IdealTriangulation.IsModularHom.isFlip_of_isFlip`: every pair in the class of a
  diagonal exchange with re-indexed edges is a diagonal exchange with re-indexed edges.
* `FareySet.Polygon.finRotate_smul_square`: the rotation of the square by one vertex.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

variable {T T' U U' : IdealTriangulation G p cusp ι} {a b : modularGroupoid G p cusp ι} {i : ι}

/-- A diagonal exchange changes the set of edges: some lift of the exchanged edge of the first
triangulation is not an edge of the second. -/
theorem IsFlip.exists_label_eq_not_isEdge (hf : T.IsFlip T' i) :
    ∃ s : Sym2 C, T.label s = some i ∧ ¬ T'.IsEdge s := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  refine ⟨s, hs, ?_⟩
  unfold IsEdge
  rw [hf.label_eq_none hs]
  exact Bool.false_ne_true

/-- The two triangulations of a diagonal exchange do not have the same edges. -/
theorem IsFlip.not_forall_isEdge_iff (hf : T.IsFlip T' i) : ¬ ∀ s, T.IsEdge s ↔ T'.IsEdge s := by
  intro h
  obtain ⟨s, hs, hn⟩ := hf.exists_label_eq_not_isEdge
  exact hn ((h s).mp (T.isEdge_of_label_eq_some hs))

/-- No re-indexing of a triangulation is a diagonal exchange of it. -/
theorem IsFlip.ne_reindex (hf : T.IsFlip T' i) (π : Equiv.Perm ι) : T ≠ T'.reindex π := by
  rintro rfl
  exact hf.not_forall_isEdge_iff fun s => isEdge_reindex_iff T' π s

/-- Every pair in the class of the pair of a diagonal exchange, the edges of the second
triangulation being re-indexed, is such a pair. -/
theorem IsModularHom.isFlip_of_isFlip {f : a ⟶ b} {π : Equiv.Perm ι}
    (hf : T.IsModularHom (T'.reindex π) f) (h : T.IsFlip T' i) (hU : U.IsModularHom U' f) :
    U.IsFlip (U'.reindex π⁻¹) i := by
  obtain ⟨φ, rfl, rfl⟩ := hf.iff_exists_smul.mp hU
  rw [smul_reindex, reindex_reindex, mul_inv_cancel, reindex_one]
  exact h.smul φ

end IdealTriangulation

namespace Polygon

open IdealTriangulation

attribute [local instance] btwDecidable sbtwDecidable

/-- The rotation of the square by one vertex is a symmetry of its Farey set. -/
theorem finRotate_mem_orderNormalizer :
    finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) :=
  ⟨btw_finRotate_iff, fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩,
    fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩⟩

/-- The rotation of the square by one vertex carries the triangulation by one diagonal to the
triangulation by the other diagonal, with the indices of the sides moved by one step. -/
theorem finRotate_smul_square (d : Bool)
    (h : finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
    (⟨finRotate 4, h⟩ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) • square d =
      (square (!d)).reindex (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3) := by
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ a b =>
    change (square d).label s((finRotate 4).symm a, (finRotate 4).symm b) =
      ((square (!d)).label s(a, b)).map
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3).symm
    rw [square_label, square_label]
    revert d a b
    decide

end Polygon

end FareySet
