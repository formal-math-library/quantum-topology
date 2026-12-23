import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# The tuples of points of one colour

The tuples of points of a curve with the labels of a colour, disjoint for different clusters, are
the points of an open part of a power of the curve.  They restrict along maps of operations, and
those of the output of an operation are a part of the tuples over all operations.

## Main definitions

* `SatakeTheory.colourTuples`: the tuples, as a functor on algebras;
* `SatakeTheory.restrictTuples`: their restriction along maps of operations;
* `SatakeTheory.operationElements`: the tuples over one operation among those over all.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation (colour labelMap)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **The tuples of a colour**: points with its labels, disjoint for different clusters. -/
def colourTuples (c : FactorisationColour.{u + 1}) : CommAlgCat.{u} k ⥤ Type u where
  obj A := {x : c.Label → (testScheme A ⟶ X) // IsClusterDisjoint X c x}
  map f := ↾fun x => ⟨fun i => testHom f ≫ x.1 i, fun i j h => by
    simpa using (x.2 i j h).restrict (testHom f).left⟩
  map_id A := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    change (algSpec _).map (𝟙 A).op ≫ x.1 i = x.1 i
    simp
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    change (algSpec _).map (f ≫ g).op ≫ x.1 i = (algSpec _).map g.op ≫ (algSpec _).map f.op ≫ x.1 i
    simp

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- Tuples restrict along maps of operations. -/
def restrictTuples (f : ρ ⟶ σ) : colourTuples X (colour ρ) ⟶ colourTuples X (colour σ) where
  app _ := ↾fun x => ⟨fun i => x.1 (labelMap f i), fun i j h =>
    x.2 _ _ fun h' => h (f.post.reflects _ _ _ i j h')⟩

variable (ρ) in
/-- The tuples over one operation among those over all operations. -/
def operationElements :
    (colourTuples X (colour ρ)).Elements ⥤ (operationTupleFunctor X).Elements where
  obj z := ⟨(ρ, z.1), ⟨z.2⟩⟩
  map f := CategoryOfElements.homMk _ _ (𝟙 ρ, f.1) (congrArg ULift.up f.2)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp (𝟙 ρ)).symm rfl)

variable {X} in
/-- A tuple maps to its restriction. -/
def toRestrictTuples (f : ρ ⟶ σ) (z : (colourTuples X (colour ρ)).Elements) :
    (operationElements X ρ).obj z ⟶
      (operationElements X σ).obj ⟨z.1, (restrictTuples X f).app _ z.2⟩ :=
  CategoryOfElements.homMk _ _ (f, 𝟙 z.1) (congrArg ULift.up (Subtype.ext (funext fun i => by
    change (algSpec (CommRingCat.of k)).map (𝟙 z.1).op ≫ z.2.1 (labelMap f i) = z.2.1 (labelMap f i)
    simp)))

end SatakeTheory

end
