/-
Pieces of a surface inside a space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus

/-!
# Pieces of a surface

A set covered by relatively open subsets, each lying as an open subset in a manifold piece, is a
manifold, with the boundary read in the pieces; a piece whose interior is open in an orientable
manifold is orientable.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.of_pieces`
* `Canon.mem_manifoldBoundary_iff_of_pieces`
* `Canon.IsOrientableManifold.of_piece`
-/

open Set Topology

namespace Canon

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Q P O : Set X}

/-- A set covered by relatively open subsets that are open in manifold pieces is a manifold. -/
theorem IsTopologicalManifoldWithBoundary.of_pieces [NeZero n] [T2Space X]
    [SecondCountableTopology X]
    (h : ∀ x ∈ Q, ∃ O P : Set X, x ∈ O ∧ O ⊆ Q ∧ O ⊆ P ∧ IsOpen (Subtype.val ⁻¹' O : Set Q) ∧
      IsOpen (Subtype.val ⁻¹' O : Set P) ∧ IsTopologicalManifoldWithBoundary n P) :
    IsTopologicalManifoldWithBoundary n Q := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨O, P, hxO, hOQ, hOP, hQo, hPo, hP⟩ := h x x.2
  obtain ⟨e, he⟩ := hP.exists_chart ⟨x, hOP hxO⟩
  have : Nonempty O := ⟨⟨x, hxO⟩⟩
  refine ⟨((IsOpenEmbedding.inclusion hOQ hQo).toOpenPartialHomeomorph _).symm.trans
    (((IsOpenEmbedding.inclusion hOP hPo).toOpenPartialHomeomorph _).trans e), ?_⟩
  rw [show x = inclusion hOQ ⟨x, hxO⟩ from rfl]
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_range_self, true_and,
    mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  exact he

/-- In a relatively open common part of two sets the boundary is the same. -/
theorem mem_manifoldBoundary_iff_of_pieces (hOQ : O ⊆ Q) (hOP : O ⊆ P)
    (hQo : IsOpen (Subtype.val ⁻¹' O : Set Q)) (hPo : IsOpen (Subtype.val ⁻¹' O : Set P)) {x : X}
    (hx : x ∈ O) : (⟨x, hOQ hx⟩ : Q) ∈ manifoldBoundary n Q ↔
      (⟨x, hOP hx⟩ : P) ∈ manifoldBoundary n P :=
  (mem_manifoldBoundary_iff_of_isOpenEmbedding (IsOpenEmbedding.inclusion hOQ hQo) ⟨x, hx⟩).trans
    (mem_manifoldBoundary_iff_of_isOpenEmbedding (IsOpenEmbedding.inclusion hOP hPo) ⟨x, hx⟩).symm

/-- A manifold whose interior is open in an orientable manifold is orientable. -/
theorem IsOrientableManifold.of_piece [NeZero n] (hP : IsOrientableManifold n P)
    (hQ : IsTopologicalManifoldWithBoundary n Q) (hOQ : O ⊆ Q) (hOP : O ⊆ P)
    (hQo : IsOpen (Subtype.val ⁻¹' O : Set Q)) (hPo : IsOpen (Subtype.val ⁻¹' O : Set P))
    (hint : manifoldInterior n Q ⊆ Subtype.val ⁻¹' O) : IsOrientableManifold n Q := by
  rcases isEmpty_or_nonempty O with hO | hO
  · refine ⟨hQ, ∅, fun x hx => (hO.false ⟨x, hint hx⟩).elim, fun e he => he.elim⟩
  exact isOrientableManifold_of_partialHomeomorph hQ hP
    (((IsOpenEmbedding.inclusion hOQ hQo).toOpenPartialHomeomorph _).symm.trans
      ((IsOpenEmbedding.inclusion hOP hPo).toOpenPartialHomeomorph _))
    fun x hx => ⟨⟨⟨x, hint hx⟩, trivial, rfl⟩, trivial⟩

end Canon
