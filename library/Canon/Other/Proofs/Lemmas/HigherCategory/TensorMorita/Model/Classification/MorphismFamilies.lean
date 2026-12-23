import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeFamilies

/-!
# Morphisms as families of edges

In an injectively fibrant multi-simplicial space of Segal lines, the space of morphisms between
two objects maps, naturally and by a weak equivalence, to the simplicial set of families of edges
between them parametrised by simplices.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

namespace SimplicialSpace

/-- The values of a constant family. -/
theorem constFamily_app {X : SimplicialSpace.{u}} {x y : (X _⦋0⦌) _⦋0⦌} (p : SimplexCategoryᵒᵖ)
    {l a m : SimplexCategoryᵒᵖ} (e : (edgesBetween x y : SSet.{u}).obj l)
    (f : (Δ[1] : SSet.{u}).obj a) (t : (SSet.stdSimplex.{u}.obj p.unop).obj a)
    (s : (SSet.stdSimplex.{u}.obj l.unop).obj m) :
    ((((constFamily x y p).app l e).1).app a).app m
        (show ((Δ[1] : SSet.{u}).obj a × (SSet.stdSimplex.{u}.obj p.unop).obj a) ×
            (SSet.stdSimplex.{u}.obj l.unop).obj m from ((f, t), s)) =
      (X.map (SSet.stdSimplex.objEquiv f).op).app m
        ((X _⦋1⦌).map (SSet.stdSimplex.objEquiv s).op e.1) :=
  rfl

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)

/-- The morphisms as edges of the line in the first direction. -/
noncomputable def homEdges (k : (MultiSimplex n)ᵒᵖ) :
    (Hom x y).obj k ⟶ (SimplicialSpace.edgesBetween (X := X.slice.flip.obj k)
      (objectSimplex x k.unop) (objectSimplex y k.unop) : SSet.{u}) :=
  SSet.Subcomplex.lift (homSubcomplex x y k.unop).ι (by rintro l _ ⟨σ, rfl⟩; exact σ.2)

instance (k : (MultiSimplex n)ᵒᵖ) : IsIso (homEdges x y k) :=
  ⟨SSet.Subcomplex.lift (SimplicialSpace.edgesBetween (X := X.slice.flip.obj k)
      (objectSimplex x k.unop) (objectSimplex y k.unop)).ι (by rintro l _ ⟨σ, rfl⟩; exact σ.2),
    rfl, rfl⟩

/-- The morphisms, constant in the first index, carried to the constant families. -/
private noncomputable def constantFamilies :
    CategoryTheory.Prod.snd SimplexCategoryᵒᵖ (MultiSimplex n)ᵒᵖ ⋙ Hom x y ⟶
      Functor.uncurry.obj (edgeFamilies x y).flip where
  app q := homEdges x y q.2 ≫ SimplicialSpace.constFamily (X := X.slice.flip.obj q.2) _ _ q.1
  naturality q r f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun σ : ((Hom x y).obj q.2).obj l ↦ by
      refine Subtype.ext (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ ?_))
      rintro ⟨⟨g, t⟩, s⟩
      let s' := (SSet.stdSimplex.objEquiv s).op
      refine (SimplicialSpace.constFamily_app (X := X.slice.flip.obj r.2) r.1
        ((homEdges x y r.2).app l (((Hom x y).map f.2).app l σ)) g t s).trans ?_
      change ((X.slice.map (SSet.stdSimplex.objEquiv g).op).app r.2).app m
          (((X.slice.obj (op ⦋1⦌)).obj r.2).map s'
            (((X.slice.obj (op ⦋1⦌)).map f.2).app l σ.1)) =
        (((X.slice.obj a).map f.2)).app m
          (((X.slice.map (SSet.stdSimplex.objEquiv g).op).app q.2).app m
            (((X.slice.obj (op ⦋1⦌)).obj q.2).map s' σ.1))
      rw [← NatTrans.naturality_apply ((X.slice.obj (op ⦋1⦌)).map f.2)]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((X.slice.map (SSet.stdSimplex.objEquiv g).op).naturality f.2) m) _

variable (hX : IsInjectivelyFibrant X)

include hX in
private theorem exists_homToFamilies :
    ∃ ζ : Hom x y ⟶ edgeFamilies x y ⋙ SimplicialSpace.verticesFunctor,
      (∀ (k : (MultiSimplex n)ᵒᵖ) (σ : ((Hom x y).obj k) _⦋0⦌),
        (ζ.app k).app (op ⦋0⦌) σ =
          ((constantFamilies x y).app (op ⦋0⦌, k)).app (op ⦋0⦌) σ) ∧
      ∀ k, (∀ p, IsWeakEquivalence ((constantFamilies x y).app (p, k))) →
        IsWeakEquivalence (ζ.app k) :=
  SimplicialSpace.exists_map_vertices
    (isInjectivelyFibrant_hom x y hX).kanComplex_obj (isInjectivelyFibrant_edgeFamilies hX)
    (constantFamilies x y)

/-- Morphisms as families of edges, naturally. -/
noncomputable def homToFamilies :
    Hom x y ⟶ edgeFamilies x y ⋙ SimplicialSpace.verticesFunctor :=
  (exists_homToFamilies x y hX).choose

/-- A morphism goes to the constant family at it. -/
theorem homToFamilies_app_zero (k : (MultiSimplex n)ᵒᵖ) (σ : ((Hom x y).obj k) _⦋0⦌) :
    ((homToFamilies x y hX).app k).app (op ⦋0⦌) σ =
      (SimplicialSpace.constFamily (X := X.slice.flip.obj k) (objectSimplex x k.unop)
        (objectSimplex y k.unop) (op ⦋0⦌)).app (op ⦋0⦌) ((homEdges x y k).app _ σ) :=
  (exists_homToFamilies x y hX).choose_spec.1 k σ

/-- Morphisms are weakly equivalent to families of edges. -/
theorem isLevelwiseWeakEquivalence_homToFamilies
    (hS : ∀ k, SimplicialSpace.IsSegalSpace (X.slice.flip.obj k)) :
    IsLevelwiseWeakEquivalence (homToFamilies x y hX) := fun k ↦
  (exists_homToFamilies x y hX).choose_spec.2 k fun p ↦
    (IsWeakEquivalence.of_isIso (homEdges x y k)).comp
    (SimplicialSpace.isWeakEquivalence_constFamily
      (isDiscretelyFibrant_slice hX k) (hS k) _ _ p)

end MultiSimplicialSpace

end Canon
