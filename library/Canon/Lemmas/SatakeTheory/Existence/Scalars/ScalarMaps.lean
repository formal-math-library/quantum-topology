import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledSections
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Scaling

/-!
# Multiplication by scalars in a family of modules on correspondences

In the homotopy category of the family of modules on the correspondences of spaces over operations
an object has multiples by scalars at its positions.  They commute with all maps of the category
when scalars are multiplied along the maps of positions.

## Main definitions and results

* `SatakeTheory.scalarMap x c`: multiplication by scalars at the positions of `x`.
* `SatakeTheory.scalarMap_comp`: it commutes with maps.
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]

/-- The pointed map below an arrow of the homotopy category of a family over operators. -/
theorem indexFunctor_comp_map {F : SSet.{u + 1}} (P : F ⟶ nerve O)
    {x y : ((truncation 2).obj F).HomotopyCategory} (f : x ⟶ y) :
    (indexFunctor (P ≫ nerveMap π)).map f = π.map ((indexFunctor P).map f) := by
  have h : indexFunctor (P ≫ nerveMap π) = indexFunctor P ⋙ π := by
    refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (indexFunctor_map _ (Edge.ofTruncated e)).trans (Eq.trans ?_
      (congrArg π.map (indexFunctor_map P (Edge.ofTruncated e))).symm)
    refine Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ?_)
    refine (mk₁_arrowBelow _ _).trans (Eq.trans ?_ (nerveMap_app_mk₁ π _))
    exact congrArg ((nerveMap π).app _) (mk₁_arrowBelow P _).symm
  exact (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))

variable {W : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k)

/-- **Multiples of the simplices** of a family of modules on correspondences. -/
def familyScaling :
    Scaling k (correspondenceFamily.proj ω β (moduleFamilyProj k) ≫ nerveMap π) where
  scale x G hG := scaledSimplex x G hG
  app_scale _ _ _ := rfl
  map_scale θ x G hG := map_scaledSimplex θ x G hG
  scale_eq_self x G hG h := scaledSimplex_of_forall x G hG h

variable {ω β} (x : ((truncation 2).obj (correspondenceFamily ω β
  (moduleFamilyProj k))).HomotopyCategory)

/-- **Multiplication by scalars** at the positions of an object. -/
def scalarMap (c : Fin (π.obj ((indexFunctor
      (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj x)).card → k) : x ⟶ x :=
  (familyScaling ω β).scalarMap x c

variable {x} {y : ((truncation 2).obj (correspondenceFamily ω β
  (moduleFamilyProj k))).HomotopyCategory}

/-- **Multiplication by scalars commutes with all maps.** -/
theorem scalarMap_comp (f : x ⟶ y) (c) : scalarMap x c ≫ f = f ≫ scalarMap y
    (pushScalars (positionMap π ((indexFunctor (correspondenceFamily.proj ω β
      (moduleFamilyProj k))).map f)) c) :=
  ((familyScaling ω β).scalarMap_comp f c).trans (congrArg (fun g : π.obj _ ⟶ π.obj _ =>
    f ≫ scalarMap y (pushScalars g c)) (indexFunctor_comp_map _ f))

variable (x)

/-- Multiplication by one. -/
theorem scalarMap_one : scalarMap x 1 = 𝟙 x :=
  (familyScaling ω β).scalarMap_one x

/-- Multiples of multiples. -/
theorem scalarMap_mul (c d) : scalarMap x c ≫ scalarMap x d = scalarMap x (c * d) :=
  (familyScaling ω β).scalarMap_mul x c d

/-- Multiplication by scalars lies over the identity. -/
theorem indexFunctor_map_scalarMap (c) : (indexFunctor (correspondenceFamily.proj ω β
    (moduleFamilyProj k))).map (scalarMap x c) = 𝟙 _ :=
  (familyScaling ω β).indexFunctor_map_scalarMap _ (fun _ _ _ => rfl) x c

end SatakeTheory

end
