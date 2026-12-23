/-
The disjoint union of two polarised manifolds as their gluing along nothing.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.EmptyPiece
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ResidualFields

/-!
# Disjoint unions of polarised manifolds

The disjoint union of two polarised manifolds is their gluing along an empty seam: the folding map
and the map of boundaries are identities.

## Main definition

* `QuantisationTheory.BVBFV.DisjointUnion.unionGluing`: the disjoint union as a gluing along nothing.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Manifold
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.DisjointUnion

variable {n : ℕ} (P₁ P₂ : PolarisedManifold n)

/-- The seam of a disjoint union: no points. -/
abbrev NoSeam : Type := (EmptyModel.emptyPiece n).N

/-- A map from nothing is an embedding. -/
theorem isEmbedding_nothing {X : Type} [TopologicalSpace X] (f : NoSeam (n := n) → X) :
    Topology.IsEmbedding f :=
  @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _

/-- A map from nothing has no values. -/
theorem range_nothing {X : Type} (f : NoSeam (n := n) → X) : range f = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (hx.choose : Empty).elim

/-- The disjoint union is cut along nothing. -/
theorem isCutAlong_union :
    IsCutAlong (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (𝓡 n)
      (fun s : NoSeam (n := n) => ((s : Empty).elim : (P₁.disjointUnion P₂).M))
      (id : P₁.M ⊕ P₂.M → P₁.M ⊕ P₂.M)
      (Sum.inl ∘ P₁.incl ∘ fun s : NoSeam (n := n) => (s : Empty).elim)
      (Sum.inr ∘ P₂.incl ∘ fun s : NoSeam (n := n) => (s : Empty).elim) := by
  refine ⟨by simp, ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
      fun x hx => (hx.choose : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim⟩,
    disjoint_iff_inf_le.2 fun x hx => (hx.1.choose : Empty).elim,
    ⟨contMDiff_id, continuous_id.isProperMap, Function.surjective_id, fun x => ?_⟩,
    ⟨funext fun s => (s : Empty).elim, funext fun s => (s : Empty).elim, ?_, ?_⟩, ?_⟩
  · show Function.Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (id : P₁.M ⊕ P₂.M → _) x)
    exact (mfderiv_id (I := 𝓡∂ (n + 1)) (x := x)).symm ▸ Function.bijective_id
  · rw [range_nothing, range_nothing, range_nothing]
    exact (preimage_empty).trans (union_empty _).symm
  · exact fun _ _ _ _ h => h
  · simp only [range_nothing, union_empty]
    rfl

/-- The disjoint union is the gluing of its two parts along nothing. -/
def unionGluing : BoundaryGluing P₁ P₂ (P₁.disjointUnion P₂) where
  S := NoSeam (n := n)
  topS := (EmptyModel.emptyPiece n).topN
  chartedS := (EmptyModel.emptyPiece n).chartedN
  smoothS := (EmptyModel.emptyPiece n).smoothN
  t2S := (EmptyModel.emptyPiece n).t2N
  compactS := (EmptyModel.emptyPiece n).compactN
  seamOrientation := (EmptyModel.emptyPiece n).boundaryOrientation
  seam₁ := fun s => (s : Empty).elim
  seam₁_spec := ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
    range_nothing (n := n) _ ▸ isClopen_empty, fun _ hx => (hx.choose : Empty).elim⟩
  seam₂ := fun s => (s : Empty).elim
  seam₂_spec := ⟨fun s => (s : Empty).elim, isEmbedding_nothing _, fun s => (s : Empty).elim,
    range_nothing (n := n) _ ▸ isClopen_empty, fun _ hx => (hx.choose : Empty).elim⟩
  seam := fun s => (s : Empty).elim
  fold := id
  isCutAlong := isCutAlong_union P₁ P₂
  preserves_fold := fun x => Orientation.preservesAt_id _ x
  outer := id
  outer_spec := ⟨contMDiff_id, Function.injective_id, by
      rw [range_nothing, range_nothing]
      ext (x | x)
      · exact ⟨fun _ => Or.inl ⟨x, fun h => h, rfl⟩, fun _ => ⟨Sum.inl x, rfl⟩⟩
      · exact ⟨fun _ => Or.inr ⟨x, fun h => h, rfl⟩, fun _ => ⟨Sum.inr x, rfl⟩⟩,
    fun _ => rfl, rfl⟩

/-- Its seam is empty. -/
theorem isEmpty_unionGluing_seam : IsEmpty (unionGluing P₁ P₂).S :=
  inferInstanceAs (IsEmpty Empty)

/-- The inclusion of the boundary of the first part lies over the first summand. -/
theorem outer_inl (y : P₁.N) : (unionGluing P₁ P₂).outer (Sum.inl y) = Sum.inl y := rfl

/-- The inclusion of the boundary of the second part lies over the second summand. -/
theorem outer_inr (y : P₂.N) : (unionGluing P₁ P₂).outer (Sum.inr y) = Sum.inr y := rfl

end QuantisationTheory.BVBFV.DisjointUnion

end
