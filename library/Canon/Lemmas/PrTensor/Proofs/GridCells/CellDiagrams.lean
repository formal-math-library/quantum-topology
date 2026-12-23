import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TwoMorphisms
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraRestrictions
import Canon.Lemmas.PrTensor.Proofs.GridCells.Squares

/-!
# The diagrams of objects, 1-morphisms and 2-morphisms

Let `X` be a multi-simplicial space of algebras with two compatible multiplications in the rows of a
bicategory, of their maps and of chains of these.  An object of `X` has a diagram on a point, a
1-morphism one on an edge and a 2-morphism one on a square.  The sides of these diagrams are those
of the ends of the morphism.

## Main definitions and results

* `PrTensor.zeroDiagram`, `PrTensor.oneDiagram`, `PrTensor.twoDiagram`: the diagrams.
* `PrTensor.restrictObj_oneDiagram`: the ends of the diagram of a 1-morphism.
* `PrTensor.restrictObj_twoDiagram_zero`, `PrTensor.restrictObj_twoDiagram_one`: the sides of the
  diagram of a 2-morphism.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory Opposite Published2.DuskinNerve
open InfinityCat HigherCat Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj)
open PrTensor.AlgebraPoints
open Supplements (slice_map_eq_objectSimplex)

namespace PrTensor

/-- The multi-index of edges. -/
abbrev edgeIndex : MultiSimplex 4 := (MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)

/-- The multi-index of squares. -/
abbrev squareIndex : MultiSimplex 4 :=
  (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))

/-- The shape of an edge. -/
def edgeIndexIso : sideShape 1 ≅ algebraIndex edgeIndex :=
  Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _

/-- The shape of a square. -/
def squareIndexIso : squareShape ≅ algebraIndex squareIndex :=
  Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _

/-- The shape of a point. -/
abbrev pointShape : Fin 2 → SimplexCategory := fun _ => ⦋0⦌

section Inclusions

variable {X : MultiSimplicialSpace.{u} 4} {x y : X.Object}

variable (x y) in
/-- The inclusion of the 1-morphisms into the edges. -/
def edgeIncl : (Hom x y).obj (op (MultiSimplex.zero 3)) ⟶ X.obj (op edgeIndex) :=
  (homι x y).app _

/-- The inclusion of the 2-morphisms into the squares. -/
def squareIncl (f g : (Hom x y).Object) :
    (Hom f g).obj (op (MultiSimplex.zero 2)) ⟶ X.obj (op squareIndex) :=
  (homι f g).app _ ≫ (homι x y).app _

end Inclusions

variable {B : Type v} [Bicategory.{w, w'} B] {X : MultiSimplicialSpace.{max v w w'} 4}
  (j : X ⟶ (rowsAmbient (rows B) 2).obj (1 : ℕ)) {x y : X.Object}

/-- The diagram of a restriction of an algebra, for given names of the entries of the
multi-indices. -/
theorem algebraDiagram_map_eq {K K' : MultiSimplex 4} {I I' : Fin 2 → SimplexCategory}
    (γ : I ≅ algebraIndex K) (δ : ⦋0⦌ ≅ mapLength K) (γ' : I' ≅ algebraIndex K')
    (δ' : ⦋0⦌ ≅ mapLength K') (y : (X.obj (op K)) _⦋0⦌) (hK : chainLength K = ⦋0⦌) {w : K' ⟶ K}
    {f : I' ⟶ I} (hf : γ'.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map w) = f ≫ γ.hom) :
    algebraDiagram j γ' δ' ((X.map w.op).app _ y) =
      restrictObj (shapeMap f) (algebraDiagram j γ δ y) := by
  rw [algebraDiagram_map j γ δ γ' δ' hK w y, ← Category.assoc, hf, Category.assoc, γ.hom_inv_id,
    Category.comp_id]

/-- The diagram of an object. -/
def zeroDiagram (x : X.Object) : Diagrams (NDelta.over.{max v w w'} pointShape) B :=
  algebraDiagram j (K := MultiSimplex.zero 4) (Iso.refl _) (Iso.refl _) x

/-- The diagram of a 1-morphism. -/
def oneDiagram (f : (Hom.{max v w w'} x y).Object) :
    Diagrams (NDelta.over.{max v w w'} (sideShape 1)) B :=
  algebraDiagram j edgeIndexIso (Iso.refl _) ((edgeIncl x y).app _ f)

/-- The diagram of a 2-morphism. -/
def twoDiagram {f g : (Hom.{max v w w'} x y).Object} (z : (Hom.{max v w w'} f g).Object) :
    Diagrams (NDelta.over.{max v w w'} squareShape) B :=
  algebraDiagram j squareIndexIso (Iso.refl _) ((squareIncl f g).app _ z)

/-- The diagram of a degenerate algebra. -/
theorem algebraDiagram_degenerate {K : MultiSimplex 4} {I : Fin 2 → SimplexCategory}
    (γ : I ≅ algebraIndex K) (δ : ⦋0⦌ ≅ mapLength K) (f : I ⟶ pointShape) :
    algebraDiagram j γ δ (degenerate x K) = restrictObj (shapeMap f) (zeroDiagram j x) := by
  have hf : γ.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map (MultiSimplex.toZero K)) =
      f ≫ (Iso.refl pointShape).hom := funext fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  exact algebraDiagram_map_eq j (K := MultiSimplex.zero 4) (K' := K) (Iso.refl pointShape)
    (Iso.refl ⦋0⦌) γ δ x rfl hf

/-- The ends of a 1-morphism have the diagrams of objects. -/
theorem restrictObj_oneDiagram (f : (Hom.{max v w w'} x y).Object) (p : Fin 2) :
    restrictObj (shapeMap (vertex 1 p)) (oneDiagram j f) =
      restrictObj (shapeMap (𝟙 pointShape)) (zeroDiagram j (![y, x] p)) := by
  let K : MultiSimplex 4 := (MultiSimplex.cons 3).obj (⦋0⦌, MultiSimplex.zero 3)
  let γ : pointShape ≅ algebraIndex K := Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
  let w : K ⟶ edgeIndex := (MultiSimplex.cons 3).map (X := (⦋0⦌, _)) (Y := (⦋1⦌, _))
    (SimplexCategory.δ p, 𝟙 _)
  have hw : γ.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map w) =
      vertex 1 p ≫ edgeIndexIso.hom := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
  refine (algebraDiagram_map_eq j edgeIndexIso (Iso.refl ⦋0⦌) γ (Iso.refl ⦋0⦌)
    ((edgeIncl x y).app _ f) rfl hw).symm.trans ?_
  exact (congrArg (algebraDiagram j γ (Iso.refl ⦋0⦌)) (slice_map_eq_objectSimplex f p)).trans
    (algebraDiagram_degenerate j γ (Iso.refl ⦋0⦌) _)

section Square

variable {f g : (Hom.{max v w w'} x y).Object} (z : (Hom.{max v w w'} f g).Object)

/-- Two sides of a 2-morphism have the diagrams of objects. -/
theorem restrictObj_twoDiagram_zero (p : Fin 2) (s : sideShape 0 ⟶ pointShape) :
    restrictObj (shapeMap (side (0, p))) (twoDiagram j z) =
      restrictObj (shapeMap s) (zeroDiagram j (![y, x] p)) := by
  let K : MultiSimplex 4 :=
    (MultiSimplex.cons 3).obj (⦋0⦌, (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))
  let γ : sideShape 0 ≅ algebraIndex K := Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
  let w : K ⟶ squareIndex := (MultiSimplex.cons 3).map (X := (⦋0⦌, _)) (Y := (⦋1⦌, _))
    (SimplexCategory.δ p, 𝟙 _)
  have hw : γ.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map w) =
      side (0, p) ≫ squareIndexIso.hom := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
  refine (algebraDiagram_map_eq j squareIndexIso (Iso.refl ⦋0⦌) γ (Iso.refl ⦋0⦌)
    ((squareIncl f g).app _ z) rfl hw).symm.trans ?_
  exact (congrArg (algebraDiagram j γ (Iso.refl ⦋0⦌))
    (slice_map_eq_objectSimplex (((homι f g).app _).app _ z) p)).trans
      (algebraDiagram_degenerate j γ (Iso.refl ⦋0⦌) s)

/-- The other two sides of a 2-morphism have the diagrams of 1-morphisms. -/
theorem restrictObj_twoDiagram_one (p : Fin 2) :
    restrictObj (shapeMap (side (1, p))) (twoDiagram j z) =
      restrictObj (shapeMap (𝟙 (sideShape 1))) (oneDiagram j (![g, f] p)) := by
  let K : MultiSimplex 4 :=
    (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋0⦌, MultiSimplex.zero 2))
  let γ : sideShape 1 ≅ algebraIndex K := Pi.isoMk fun i => match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
  let w : K ⟶ squareIndex := (MultiSimplex.cons 3).map (X := (⦋1⦌, _)) (Y := (⦋1⦌, _))
    (𝟙 _, (MultiSimplex.cons 2).map (X := (⦋0⦌, _)) (Y := (⦋1⦌, _)) (SimplexCategory.δ p, 𝟙 _))
  have hw : γ.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map w) =
      side (1, p) ≫ squareIndexIso.hom := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
  refine (algebraDiagram_map_eq j squareIndexIso (Iso.refl ⦋0⦌) γ (Iso.refl ⦋0⦌)
    ((squareIncl f g).app _ z) rfl hw).symm.trans ?_
  let w' : K ⟶ edgeIndex := (MultiSimplex.cons 3).map (X := (⦋1⦌, _)) (Y := (⦋1⦌, _))
    (𝟙 _, MultiSimplex.toZero _)
  have hw' : γ.hom ≫ (initFunctor 2).map ((takeFunctor 3 1).map w') =
      𝟙 (sideShape 1) ≫ edgeIndexIso.hom := funext fun i => match i with
    | 0 => rfl
    | 1 => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  refine Eq.trans ?_ (algebraDiagram_map_eq j edgeIndexIso (Iso.refl ⦋0⦌) γ (Iso.refl ⦋0⦌)
    ((edgeIncl x y).app _ (![g, f] p)) rfl hw')
  refine congrArg (algebraDiagram j γ (Iso.refl ⦋0⦌)) ?_
  exact congrArg Subtype.val (slice_map_eq_objectSimplex z p)

end Square

end PrTensor
