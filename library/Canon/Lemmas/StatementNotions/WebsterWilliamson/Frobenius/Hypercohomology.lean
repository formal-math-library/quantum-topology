import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Filtration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PointSheaf

/-!
# The operator on hypercohomology

The operator on the hypercohomology of a complex of sheaves with Frobenius maps comes from the map
of the inverse image to the complex. It fixes the class of the section `1` of the constant sheaf.

## Main results

* `WebsterWilliamson.FrobeniusSheaf.exists_hypercohomology_trans`
* `WebsterWilliamson.FrobeniusSheaf.exists_operator_constant_eq`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} (φ : X ⟶ X) (r : ℤ)

/-- The inverse image of the global sections of a sheaf. -/
def sectionsInverseImage : ClassicalLanglands.globalSections ℂ X ⟶
    TopCat.Sheaf.pullback _ φ ⋙ ClassicalLanglands.globalSections ℂ X :=
  Functor.whiskerRight (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ).unit
    (ClassicalLanglands.globalSections ℂ X)

/-- The operator on global sections takes the inverse image and applies the Frobenius map. -/
theorem globalSections_obj_str (F : FrobeniusSheaf φ) :
    ((globalSections φ).obj F).str = (sectionsInverseImage φ).app F.V ≫
      (ClassicalLanglands.globalSections ℂ X).map ((inverseStr φ).app F) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ
  have h : F.str =
      adj.unit.app F.V ≫ (TopCat.Sheaf.pushforward _ φ).map ((inverseStr φ).app F) :=
    ((adj.homEquiv _ _).eq_symm_apply.1 (adj.homEquiv_counit _ _ _).symm).symm.trans
      (adj.homEquiv_unit _ _ _)
  exact (Category.comp_id _).trans
    ((congrArg (ClassicalLanglands.globalSections ℂ X).map h).trans (Functor.map_comp _ _ _))

/-- The operator on hypercohomology is induced by the map from the inverse image. -/
theorem exists_hypercohomology_trans :
    ∃ (i : hypercohomology φ r ⋙ Endofunctor.Coalgebra.forget _ ≅
        forgetPlus φ ⋙ hypercohomologyPlus X r)
      (θ : hypercohomologyPlus X r ⟶ inverseImagePlus ℂ φ ⋙ hypercohomologyPlus X r), ∀ E,
        ((hypercohomology φ r).obj E).str ≫ i.hom.app E =
          i.hom.app E ≫ θ.app _ ≫ (hypercohomologyPlus X r).map ((inversePlus φ).app E) := by
  have := preservesInjectiveObjects_forget φ
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  let V := Endofunctor.Coalgebra.forget (𝟭 (ModuleCat.{0} ℂ))
  let i : globalSections φ ⋙ V ≅ U ⋙ ClassicalLanglands.globalSections ℂ X := Iso.refl _
  let σ : V ⟶ V := StatementNotions.EndofunctorCoalgebra.structureMap _
  have := comp_preservesFiniteLimits U (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteColimits U (TopCat.Sheaf.pullback _ φ)
  refine ⟨Functor.isoWhiskerLeft (globalSections φ).rightDerivedFunctorPlus
      (V.mapDerivedPlusHomologyIso r).symm ≪≫
    Functor.isoWhiskerRight (derivedSquareIso U V i) (DerivedCategory.Plus.homologyFunctor _ r),
    Functor.whiskerRight (derivedPrecomp (sectionsInverseImage φ))
      (DerivedCategory.Plus.homologyFunctor _ r), fun E ↦ ?_⟩
  have h₁ := map_mapDerivedPlus_comp_homologyIso V σ r
    ((globalSections φ).rightDerivedFunctorPlus.obj E)
  have h₂ := congrArg (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) r).map
    (mapDerivedPlus_comp_derivedSquareIso U V i (sectionsInverseImage φ) (inverseStr φ) σ
      (fun F ↦ (Category.comp_id _).trans
        ((globalSections_obj_str φ F).trans (Category.id_comp _).symm)) E)
  have key {W Y Z T : ModuleCat.{0} ℂ} (e : Y ≅ W) {s : W ⟶ W} {t : Y ⟶ Y} {q : Y ⟶ Z} {a : Z ⟶ T}
      {b : T ⟶ Z} (h₁ : t ≫ e.hom = e.hom ≫ s) (h₂ : t ≫ q = q ≫ a ≫ b) :
      s ≫ e.inv ≫ q = (e.inv ≫ q) ≫ a ≫ b := by
    rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₂
  exact key ((V.mapDerivedPlusHomologyIso r).app _) h₁ h₂

instance : PreservesFiniteLimits (globalSections φ) := by
  have : PreservesFiniteLimits (ClassicalLanglands.globalSections ℂ X) :=
    have := (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
      isTerminalTop).rightAdjoint_preservesLimits.{0, 0}
    inferInstanceAs (PreservesFiniteLimits ((sheafSections (Opens.grothendieckTopology X)
      (ModuleCat.{0} ℂ)).obj (.op ⊤)))
  have : PreservesFiniteLimits (globalSections φ ⋙ Endofunctor.Coalgebra.forget _) :=
    comp_preservesFiniteLimits (Endofunctor.Coalgebra.forget _)
      (ClassicalLanglands.globalSections ℂ X)
  exact ⟨fun J _ _ ↦
    have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := J)
      (G := Endofunctor.Coalgebra.forget (𝟭 (ModuleCat.{0} ℂ)))
    preservesLimitsOfShape_of_reflects_of_preserves _ (Endofunctor.Coalgebra.forget _)⟩

attribute [local instance] Functor.rightDerivedPlusCommShift

/-- In degree `r`, the hypercohomology of a sheaf placed in degree `r` is its global sections. -/
def hypercohomologySingleIso (F : FrobeniusSheaf φ) :
    (hypercohomology φ r).obj (((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦-r⟧) ≅
      (globalSections φ).obj F :=
  have := (globalSections φ).isIso_homology_map_toRightDerivedPlusSingle F
  (DerivedCategory.Plus.homologyFunctor _ r).mapIso
      (((globalSections φ).rightDerivedFunctorPlus.commShiftIso (-r)).app _) ≪≫
    ((DerivedCategory.Plus.homologyFunctor _ 0).shiftIso (-r) r 0 (neg_add_cancel r)).app _ ≪≫
    (asIso ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((globalSections φ).toRightDerivedPlusSingle.app F))).symm ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _

variable (X) in
/-- On a nonempty space, different constants are different sections of the constant sheaf. -/
theorem injective_constantSheafAdj_unit [Nonempty X] :
    Function.Injective ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
      isTerminalTop).unit.app (ModuleCat.of ℂ ℂ)) := by
  let x : TopCat.of PUnit.{1} ⟶ X := TopCat.ofHom (.const _ (Classical.arbitrary X))
  have : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) ⋙
      TopCat.Sheaf.pullback _ x).Faithful :=
    Functor.Faithful.of_iso (pullbackConstantSheafIso ℂ x).symm
  have := Functor.Faithful.of_comp
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)) (TopCat.Sheaf.pullback _ x)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The operator fixes the constant sections of the constant sheaf. -/
theorem operator_constantSheafAdj_unit (a : ℂ) :
    operator ((globalSections φ).obj (constant φ))
        ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
          isTerminalTop).unit.app (ModuleCat.of ℂ ℂ) a) =
      (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
        isTerminalTop).unit.app (ModuleCat.of ℂ ℂ) a := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop
  exact ConcreteCategory.congr_hom ((adj.homEquiv_unit (ModuleCat.of ℂ ℂ) _
    (constant φ).str).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)) a

/-- The operator on the hypercohomology of the constant sheaf fixes a class of degree zero. -/
theorem exists_operator_constant_eq [Nonempty X] :
    ∃ u : ((hypercohomology φ r).obj
      (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))⟦-r⟧)).V,
        u ≠ 0 ∧ operator _ u = u := by
  let e := (hypercohomologySingleIso φ r (constant φ)).symm
  have he : Function.Injective e.hom.f :=
    ((Endofunctor.Coalgebra.forget _).mapIso e).toLinearEquiv.injective
  refine ⟨_, fun h ↦ one_ne_zero (α := ℂ) (injective_constantSheafAdj_unit X
    ((he (h.trans (map_zero _).symm)).trans (map_zero _).symm)),
    (ConcreteCategory.congr_hom e.hom.h _).symm.trans
      (congrArg e.hom.f (operator_constantSheafAdj_unit φ 1))⟩

end WebsterWilliamson.FrobeniusSheaf
