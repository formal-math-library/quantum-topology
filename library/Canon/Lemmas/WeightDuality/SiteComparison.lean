import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ExactMaps
import Canon.Lemmas.WeightDuality.InducedSheaf
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Maps of complexes on a smaller site

Let `v` be a functor from a site `C` to a site `D`, which is flat over an object `v c`. A map from
the restriction of a complex `N` on `D` to `v c`, extended by zero, to a complex `M` gives a map of
this kind on `C`. If the cohomology sheaves of `N` come from `C` over `c`, then the second map
determines the first one.

## Main definitions

* `WeightDuality.restrictMap f`: the map on the smaller site.

## Main results

* `WeightDuality.injective_restrictMap`: it determines the given map.
* `WeightDuality.preservesFiniteLimits_sheafPullback`: for a flat functor the left adjoint of the
  restriction is exact, as `WeightDuality.injective_restrictMap` asks for.
-/

open CategoryTheory Limits Opposite DerivedCategory GrothendieckTopology WebsterWilliamson

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {L : B ⥤ A} {G : A ⥤ B} (adj : L ⊣ G) {T : A ⥤ A} {S : B ⥤ B}
  [L.Additive] [G.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (σ : G ⋙ S ⟶ T ⋙ G) {N M M' : Plus A}

/-- The map that a map of complexes from `T N` gives after the exact functor `G`. -/
def squareMap (f : T.mapDerivedPlus.obj N ⟶ M) :
    S.mapDerivedPlus.obj (G.mapDerivedPlus.obj N) ⟶ G.mapDerivedPlus.obj M :=
  ObjectProperty.homMk ((derivedSquare σ).app N.obj ≫ G.mapDerivedCategory.map f.hom)

theorem squareMap_comp (f : T.mapDerivedPlus.obj N ⟶ M) (g : M ⟶ M') :
    squareMap σ (f ≫ g) = squareMap σ f ≫ G.mapDerivedPlus.map g :=
  ObjectProperty.hom_ext _ ((congrArg (_ ≫ ·) (G.mapDerivedCategory.map_comp f.hom g.hom)).trans
    (Category.assoc _ _ _).symm)

theorem squareMap_sub (f g : T.mapDerivedPlus.obj N ⟶ M) :
    squareMap σ (f - g) = squareMap σ f - squareMap σ g :=
  ObjectProperty.hom_ext _ ((congrArg (_ ≫ ·) (G.mapDerivedCategory.map_sub)).trans
    (Preadditive.comp_sub ..))

/-- The map is natural in the functors. -/
theorem squareMap_naturality {T' : A ⥤ A} {S' : B ⥤ B} [T'.Additive] [S'.Additive]
    [PreservesFiniteLimits T'] [PreservesFiniteColimits T'] [PreservesFiniteLimits S']
    [PreservesFiniteColimits S'] {σ} {σ' : G ⋙ S' ⟶ T' ⋙ G} (α : S' ⟶ S) (β : T' ⟶ T)
    (h : ∀ X, α.app (G.obj X) ≫ σ.app X = σ'.app X ≫ G.map (β.app X))
    (f : T.mapDerivedPlus.obj N ⟶ M) :
    (NatTrans.mapDerivedPlus α).app (G.mapDerivedPlus.obj N) ≫ squareMap σ f =
      squareMap σ' ((NatTrans.mapDerivedPlus β).app N ≫ f) :=
  ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (derivedSquare_naturality α β h N.obj)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (G.mapDerivedCategory.map_comp _ f.hom).symm))))

include adj in
/-- A map from a bounded below complex is zero, if it is so after the exact functor `G`. -/
theorem eq_zero_of_squareMap {f : T.mapDerivedPlus.obj N ⟶ M}
    (h : ∀ n, IsIso ((counitSquare adj σ).app ((Plus.homologyFunctor A n).obj N)))
    (hf : squareMap σ f = 0) : f = 0 :=
  ObjectProperty.hom_ext _ (eq_zero_of_derivedSquare adj σ h congr(($hf).hom))

end

section Complexes

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D)
  [v.IsContinuous J K] {R : Type} [CommRing R]

instance isRightAdjoint_siteRestriction : (siteRestriction J K v R).IsRightAdjoint :=
  have (G : Cᵒᵖ ⥤ ModuleCat.{0} R) : v.op.HasPointwiseLeftKanExtension G := fun X ↦
    have : HasColimitsOfShape (CostructuredArrow v.op X) (ModuleCat.{0} R) :=
      hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _
    inferInstance
  (v.sheafAdjunctionContinuous _ _ _).isRightAdjoint

variable [v.IsCocontinuous J K]

instance : (siteRestriction J K v R).IsLeftAdjoint :=
  have (G : Cᵒᵖ ⥤ ModuleCat.{0} R) : v.op.HasPointwiseRightKanExtension G := fun X ↦
    have : HasLimitsOfShape (StructuredArrow X v.op) (ModuleCat.{0} R) :=
      hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
    inferInstance
  (v.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint

instance : (siteRestriction J K v R).Additive where

omit [v.IsCocontinuous J K] in
/-- The comparison of the restrictions to objects is natural in the object. -/
theorem extendedRestriction_map_comp_compareRestriction {c c' : C} (g : c' ⟶ c)
    (N : Sheaf K (ModuleCat.{0} R)) :
    ((extendedRestriction J R).map g).app ((siteRestriction J K v R).obj N) ≫
        (compareRestriction J v c).app N =
      (compareRestriction J v c').app N ≫ (siteRestriction J K v R).map
        (((extendedRestriction K R).map (v.map g)).app N) :=
  extendedRestriction_hom_ext fun {b} f s ↦ by
    have h₃ := restrictedApp_extendedRestriction_map_app (K := N) (v.map g) (𝟙 _) (v.map f) s
    rw [Category.comp_id, ← v.map_comp] at h₃
    exact (restrictedApp_extendedRestriction_map_app g (compareApp J v c N) f s).trans
      ((restrictedApp_compareApp J v c N (f ≫ g) s).trans (h₃.symm.trans
        (restrictedApp_compareApp_comp J v c' _ f s).symm))

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf K (ModuleCat.{0} R))] {v} {N M M' : Plus (Sheaf K (ModuleCat.{0} R))}
  {c : C} (f : ((extendedRestriction K R).obj (v.obj c)).mapDerivedPlus.obj N ⟶ M)

/-- The map on the smaller site that a map from the restriction of a complex to an object gives. -/
def restrictMap : ((extendedRestriction J R).obj c).mapDerivedPlus.obj
      ((siteRestriction J K v R).mapDerivedPlus.obj N) ⟶
    (siteRestriction J K v R).mapDerivedPlus.obj M :=
  squareMap (compareRestriction J v c) f

theorem restrictMap_comp (g : M ⟶ M') : restrictMap (J := J) (f ≫ g) =
    restrictMap f ≫ (siteRestriction J K v R).mapDerivedPlus.map g :=
  squareMap_comp (compareRestriction J v c) f g

theorem mapDerivedPlus_comp_restrictMap {c' : C} (g : c' ⟶ c) :
    (NatTrans.mapDerivedPlus ((extendedRestriction J R).map g)).app
        ((siteRestriction J K v R).mapDerivedPlus.obj N) ≫ restrictMap f =
      restrictMap ((NatTrans.mapDerivedPlus ((extendedRestriction K R).map (v.map g))).app N ≫ f) :=
  squareMap_naturality ((extendedRestriction J R).map g) ((extendedRestriction K R).map (v.map g))
    (extendedRestriction_map_comp_compareRestriction v g) f

section

variable [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{0} R) J K)]
  (hN : ∀ n, IsInducedOver v c ((Plus.homologyFunctor _ n).obj N))

include hN

/-- A map is zero, if it is so on the smaller site. -/
theorem eq_zero_of_restrictMap (hf : restrictMap (J := J) f = 0) : f = 0 :=
  have adj := v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K
  have := adj.left_adjoint_additive
  have := adj.leftAdjoint_preservesColimits
  eq_zero_of_squareMap adj (compareRestriction J v c) (fun n ↦ (hN n).isIso _) hf

/-- **Maps of complexes on a smaller site.** If the cohomology sheaves of a complex come from the
smaller site, then maps from it are equal, if they are so there. -/
theorem injective_restrictMap : Function.Injective (restrictMap (J := J) :
    (((extendedRestriction K R).obj (v.obj c)).mapDerivedPlus.obj N ⟶ M) → _) := fun f g h ↦ by
  refine sub_eq_zero.1 (eq_zero_of_restrictMap (J := J) _ hN ?_)
  exact (squareMap_sub (compareRestriction J v c) f g).trans (sub_eq_zero.2 h)

end

end Complexes

section Flat

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {X : D}
  (u : C ⥤ Over X) [RepresentablyFlat u] (hu : CoverPreserving J (K.over X) u)
  [(u ⋙ Over.forget X).IsContinuous J K] {R : Type} [CommRing R]
  {P : ObjectProperty (Point.{0} K)} (hP : P.IsConservativeFamilyOfPoints)

include hu hP

/-- The left adjoint of the restriction is exact. -/
theorem preservesFiniteLimits_sheafPullback :
    PreservesFiniteLimits ((u ⋙ Over.forget X).sheafPullback (ModuleCat.{0} R) J K) := by
  have adj := (u ⋙ Over.forget X).sheafAdjunctionContinuous (ModuleCat.{0} R) J K
  have : ((u ⋙ Over.forget X).sheafPushforwardContinuous (ModuleCat.{0} R) J K).Additive := ⟨rfl⟩
  have := adj.left_adjoint_additive
  have := adj.leftAdjoint_preservesColimits
  have := preservesMonomorphisms_sheafPullback u hu (R := R) hP
  exact EtaleDuality.preservesFiniteLimits_of_preservesMonomorphisms _

end Flat

end WeightDuality
