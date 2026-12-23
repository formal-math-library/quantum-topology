import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPullback
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed

/-!
# Lifting pictures of ribbon graphs

A map that is injective and a local diffeomorphism on an open set lets us lift every graph lying in
the image of that set. The picture of the lifted graph is then carried to the picture of the
original one.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_map_ofGraph_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {Colour : Type u}
  {Vertex : List (TangleEnd Colour) → List (TangleEnd Colour) → Type v}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [TopologicalSpace A]
  {IX : ModelWithCorners ℝ V A} {X : Type*} [TopologicalSpace X] [ChartedSpace A X]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : Type*} [TopologicalSpace B]
  {IY : ModelWithCorners ℝ W B} {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y]

namespace EmbeddedRibbonGraph

/-- Let `φ` be injective on an open set `O` and a local diffeomorphism at every point of `O`. A
graph inside `φ '' O` then lifts to a graph inside `O` having equally many ends, and `φ` sends the
picture of the lift to the picture of the graph we started from. -/
theorem exists_map_ofGraph_eq
    [IsManifold IX ∞ X]
    [IsManifold IY ∞ Y]
    {φ : X → Y} {O : Set X}
    (openO : IsOpen O) (injφ : InjOn φ O)
    (diffφ : ∀ x ∈ O, IsLocalDiffeomorphAt IX IY ∞ φ x)
    (Γ : EmbeddedRibbonGraph Colour Vertex IY Y) (inside : Γ.image ⊆ φ '' O) :
    ∃ L : EmbeddedRibbonGraph Colour Vertex IX X,
      L.numEnds = Γ.numEnds ∧ L.image ⊆ O ∧ IsCarriedBy φ L Γ ∧
        (Skein.RibbonPicture.ofGraph L).map φ = Skein.RibbonPicture.ofGraph Γ := by
  obtain ⟨L, sameEnds, inO, carries, onStrands, onCoupons⟩ :=
    exists_strandsAlong_eq_of_injOn openO injφ diffφ Γ inside
  exact ⟨L, sameEnds, inO, carries, map_ofGraph_eq_of_strandsAlong_eq onStrands onCoupons⟩

end EmbeddedRibbonGraph

end Canon

end
