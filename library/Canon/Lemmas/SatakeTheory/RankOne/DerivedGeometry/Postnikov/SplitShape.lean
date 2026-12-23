import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.HigherCat.SquareLoops
import Canon.Lemmas.InfinityCat.ObjectPieces

/-!
# Rigidified squares of split extensions

The square of `T ⊕ N[j]` with `T` as terminal vertex is a rigidified cospan: its legs are the
discrete corners, both equivalent to `T`, with the base and `T`; its parts are `T ⊕ N[j]` and the
base, each with `T`. A left fibration local along the square is local along these legs, and its
relative fibres on the legs are contractible.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A square with a terminal vertex added. -/
abbrev SquareOverShape : Type := WithTerminal (WithInitial WalkingCospan)

/-- The square with a terminal vertex is thin. -/
theorem isThin_squareOverShape : Quiver.IsThin SquareOverShape := fun a b => ⟨fun f g => by
  have h : ∀ x y : WithInitial WalkingCospan, ∀ p q : x ⟶ y, p = q := fun x y p q => by
    cases x <;> cases y
    · exact Subsingleton.elim (α := (_ : WalkingCospan) ⟶ _) p q
    · exact p.elim
    · rfl
    · rfl
  cases a <;> cases b
  · exact h _ _ f g
  · rfl
  · exact f.elim
  · rfl⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An arrow of a diagram of connective algebras bijective on homology gives an invertible edge. -/
theorem isInvertibleEdge_map_resolvedDiagram {J : Type} [SmallCategory J]
    (D : J ⥤ CommDGAlgCat.{u} k) {i i' : J} (g : i ⟶ i') (hi : ∀ n < 0, (D.obj i).obj.deg n = ⊥)
    (hi' : ∀ n < 0, (D.obj i').obj.deg n = ⊥) (hg : IsHomologyBijective (D.map g)) :
    InfinityCat.IsInvertibleEdge
      ((nerve.edgeMk ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map g)).map (resolvedDiagram D)) :=
  InfinityCat.isInvertibleEdge_of_edge_eq (f := resolutionEdge (D.map g))
    (resolvedDiagram_edge D g).symm (isInvertibleEdge_resolutionEdge hi hi' hg)

end SatakeTheory.RankOne.DerivedGeometry

end
