import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Transformations of functors between simplicial categories

Natural transformations between functors of simplicial categories, one on each level and compatible
with restriction, give a homotopy between the maps of the diagonals of the nerves.

## Main results

* `HigherFusion.SimplicialTransformation.homotopyClass_eq`: this statement.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

variable {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}}

/-- The map of spaces of a functor of simplicial categories. -/
noncomputable abbrev spaceMap (F : V ⟶ W) :=
  (Superspace.diagonal.map (Functor.whiskerRight F InvolutiveCat.superspace)).hom

theorem spaceMap_comp {U : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (F : U ⟶ V) (G : V ⟶ W) :
    spaceMap (F ≫ G) = spaceMap F ≫ spaceMap G :=
  rfl

/-- A natural transformation between functors of simplicial categories. -/
structure SimplicialTransformation (F G : V ⟶ W) where
  /-- The transformation on a level. -/
  app (n : SimplexCategoryᵒᵖ) : (F.app n).1 ⟶ (G.app n).1
  /-- Restriction carries the transformations to each other. -/
  map {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (X : (V.obj m).carrier) :
    (W.map φ).1.map ((app m).app X) ≍ (app n).app ((V.map φ).1.obj X)

namespace SimplicialTransformation

variable {F G : V ⟶ W} (τ : SimplicialTransformation F G)

theorem naturality_functor (F : V ⟶ W) {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (V.map φ).1 ⋙ (F.app n).1 = (F.app m).1 ⋙ (W.map φ).1 :=
  congrArg Subtype.val (F.naturality φ)

theorem comp_heq {C : Type u} [Category.{u} C] {x y z x' y' z' : C} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hx : x = x') (hy : y = y') (hz : z = z') (hf : f ≍ f')
    (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hx hy hz
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The cylinders of the transformations are compatible with restriction. -/
theorem cylinder_naturality {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (𝟭 (Fin 2)).prod (V.map φ).1 ⋙ natTransCylinder (τ.app n) =
      natTransCylinder (τ.app m) ⋙ (W.map φ).1 := by
  have hF := naturality_functor F φ
  have hG := naturality_functor G φ
  have hobj (p : Fin 2 × (V.obj m).carrier) :
      ((𝟭 (Fin 2)).prod (V.map φ).1 ⋙ natTransCylinder (τ.app n)).obj p =
        (natTransCylinder (τ.app m) ⋙ (W.map φ).1).obj p := by
    obtain ⟨i, X⟩ := p
    fin_cases i
    · exact Functor.congr_obj hF X
    · exact Functor.congr_obj hG X
  refine Functor.hext hobj fun p q f => ?_
  obtain ⟨i, X⟩ := p
  obtain ⟨j, Y⟩ := q
  obtain ⟨h, f⟩ := f
  fin_cases i <;> fin_cases j
  · refine (heq_of_eq (natTransCylinder_map_zero (τ.app n) ((V.map φ).1.map f) h)).trans ?_
    refine (Functor.hcongr_hom hF f).trans (heq_of_eq ?_)
    exact congrArg (W.map φ).1.map (natTransCylinder_map_zero (τ.app m) f h).symm
  · refine HEq.trans ?_
      (heq_of_eq ((W.map φ).1.map_comp ((τ.app m).app X) ((G.app m).1.map f)).symm)
    exact comp_heq (Functor.congr_obj hF X) (Functor.congr_obj hG X) (Functor.congr_obj hG Y)
      (τ.map φ X).symm (Functor.hcongr_hom hG f)
  · exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  · refine (heq_of_eq (natTransCylinder_map_one (τ.app n) ((V.map φ).1.map f) h)).trans ?_
    refine (Functor.hcongr_hom hG f).trans (heq_of_eq ?_)
    exact congrArg (W.map φ).1.map (natTransCylinder_map_one (τ.app m) f h).symm

/-- The homotopy between the maps of the diagonals. -/
noncomputable def homotopyMap :
    (Superspace.diagonal.obj (V ⋙ InvolutiveCat.superspace)).X ⊗ Δ[1] ⟶
      (Superspace.diagonal.obj (W ⋙ InvolutiveCat.superspace)).X where
  app n := ↾fun p => nerveHomotopyApp (τ.app n) n p
  naturality n m φ := by
    ext p
    let t := (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor
    exact congrArg ((SimplexCategory.toCat.map φ.unop).toFunctor ⋙ Functor.prod' t p.1 ⋙ ·)
      (τ.cylinder_naturality φ)

/-- **Transformations of functors between simplicial categories give homotopies.** -/
theorem homotopyClass_eq (τ : SimplicialTransformation F G) :
    HomotopyClass.mk (spaceMap F) = HomotopyClass.mk (spaceMap G) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := τ.homotopyMap
      h₀ := by
        ext n x
        exact congrArg (fun f => f.app n x) (nerveHomotopyMap_ι₀ (τ.app n))
      h₁ := by
        ext n x
        exact congrArg (fun f => f.app n x) (nerveHomotopyMap_ι₁ (τ.app n))
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end SimplicialTransformation

end HigherFusion
