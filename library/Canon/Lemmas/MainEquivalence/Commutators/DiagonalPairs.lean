import Canon.ClassicalLanglands.Picard.Maps
import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections

/-!
# Pairs of points of a curve

Pairs of points with disjoint graphs are the complement of the diagonal.  Pairs with a given second
point are a copy of the curve that meets the diagonal once.

## Main definitions

* `SatakeTheory.MainEquivalence.offDiagonal X`: pairs with disjoint graphs.
* `SatakeTheory.MainEquivalence.withSecond z`: pairs with a given second point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  ClassicalLanglands SemiCartesianMonoidalCategory
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The pairs of points with disjoint graphs. -/
def offDiagonal (X : Over (Spec (CommRingCat.of k))) : Set (pointsStack X (Labels.{u} 1)).obj :=
  {a | LiesOffGraphs (fun _ : PUnit.{1} => (a.2 ⟨0⟩).left) (𝟙 _) (a.2 ⟨1⟩).left}

/-- The pairs with a given second point. -/
def withSecond {X : Over (Spec (CommRingCat.of k))} (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (pointsStack X (Labels.{u} 1)).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (F := (Scheme.schemePoints (CommRingCat.of k)).obj X)
    (F' := specOver ⋙ markedPoints X (Labels.{u} 1))
    { app R := ↾fun x => fun i : Labels.{u} 1 =>
        Fin.cases (motive := fun _ => testScheme R ⟶ X) x (fun _ => toUnit _ ≫ z) i.down
      naturality _ _ f := by
        ext x
        exact funext fun ⟨i⟩ => Fin.cases rfl (fun _ => (comp_toUnit_assoc _ _).symm) i }

end SatakeTheory.MainEquivalence

end
