import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover
import Canon.Lemmas.RefinedNotions.HorizontalComposites.Source
import Canon.Lemmas.RefinedNotions.HorizontalComposites.Unique

/-!
# Horizontal composites over objects without loops

If any two objects of an (n+2)-fold Segal space `X` are joined by at most one path up to homotopy,
the 2-morphisms with fixed ends have exactly one horizontal composite in the cells of `X`: the one
that the functor `HigherCat.NUpleSimplicialSpace.horizontalComp` gives.

## Main results

* `RefinedNotions.HorizontalComposites.isHorizontalComposite_iff_eq_horizontalComp`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

namespace RefinedNotions.HorizontalComposites

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X) {x y z : X.Obj}
  {s t : FibreCat X ![x, y, z]}

/-- If any two objects are joined by at most one path up to homotopy, an arrow is a horizontal
composite of two 2-morphisms with fixed ends exactly when it is their composite by the functor
`HigherCat.NUpleSimplicialSpace.horizontalComp`, moved along the cells of the two triangles. -/
theorem isHorizontalComposite_iff_eq_horizontalComp
    (h₀ : ∀ p q : (((X.cells 1) _⦋0⦌) _⦋0⦌) _⦋0⦌,
      Nonempty ((mapSpace ((X.cells 1) _⦋0⦌) p q) _⦋0⦌) →
        IsWeakEquivalence (toUnit (mapSpace ((X.cells 1) _⦋0⦌) p q)))
    (a : (X.firstEdge x y z).obj s ⟶ (X.firstEdge x y z).obj t)
    (b : (X.secondEdge x y z).obj s ⟶ (X.secondEdge x y z).obj t)
    {γ : HoArrow ((X.cells 1) _⦋1⦌)} :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
        (cellArrow hX a) (cellArrow hX b) γ ↔
      γ = cellArrow hX ((triangleCell hX x y z).hom.app s ≫
        (horizontalComp hX x y z).map (X := (X.twoEdges x y z).obj s)
          (Y := (X.twoEdges x y z).obj t) (a, b) ≫ (triangleCell hX x y z).inv.app t) := by
  have h := isHorizontalComposite_horizontalComp hX a b
  refine ⟨fun h' => eq_of_isHorizontalComposite (fun _ =>
    FurtherTheory.FusionLoops.HigherCat.IsNUpleSegal.isSegalSpace_cells_column hX.1 one_pos
      (by omega) _) h₀ h' h, ?_⟩
  rintro rfl
  exact h

end RefinedNotions.HorizontalComposites
