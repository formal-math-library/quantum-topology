import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftTransformation

/-!
# The constant sheaf with its Frobenius map

Without its Frobenius map, the constant sheaf is the constant sheaf, and the Frobenius map is the
isomorphism between the inverse image of the constant sheaf and the constant sheaf.

## Main results

* `WebsterWilliamson.FrobeniusSheaf.exists_forgetPlus_constant_iso`
* `WebsterWilliamson.FrobeniusSheaf.exists_forgetPlus_constant_shift_iso`: the same for the shifts.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

/-- The isomorphism between a composite of left adjoints and a left adjoint of the composite of the
right adjoints. -/
theorem leftAdjointUniq_comp_hom_app {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D} {H : C ⥤ E} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (adj'' : H ⊣ G' ⋙ G) (V : C) : ((adj.comp adj').leftAdjointUniq adj'').hom.app V =
      (adj'.homEquiv _ _).symm ((adj.homEquiv _ (G'.obj (H.obj V))).symm (adj''.unit.app V)) := by
  refine ((adj.comp adj').homEquiv _ _).injective
    ((Adjunction.homEquiv_leftAdjointUniq_hom_app ..).trans ?_)
  simp [Adjunction.comp_homEquiv]

section Sheaves

variable {k : Type} [CommRing k] {X Y Z : TopCat.{0}} (M : ModuleCat.{0} k)

/-- The isomorphisms between the inverse images of constant sheaves and constant sheaves compose. -/
theorem pullbackConstantSheafIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (TopCat.Sheaf.pullback _ f).map ((pullbackConstantSheafIso k g).hom.app M) ≫
        (pullbackConstantSheafIso k f).hom.app M =
      (pullbackCompIso k f g).hom.app _ ≫ (pullbackConstantSheafIso k (f ≫ g)).hom.app M := by
  have e := Adjunction.leftAdjointCompIso_assoc
    (constantSheafAdj (Opens.grothendieckTopology Z) (ModuleCat.{0} k) isTerminalTop)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f)
    (constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} k) isTerminalTop)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (f ≫ g))
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} k) isTerminalTop)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by ext; simp; rfl)
  exact ((congrArg (fun e ↦ e.hom.app M) e).trans (Category.id_comp _)).symm

end Sheaves

variable {X : TopCat.{0}} (φ : X ⟶ X)

/-- The Frobenius map of the constant sheaf identifies its inverse image with the constant sheaf. -/
theorem inverseStr_constant : (inverseStr φ).app (constant φ) =
    (pullbackConstantSheafIso ℂ φ).hom.app (ModuleCat.of ℂ ℂ) :=
  ((leftAdjointUniq_comp_hom_app
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) φ)
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop) _).trans
      (Adjunction.homEquiv_counit ..)).symm

/-- Without its Frobenius map the constant sheaf is the constant sheaf, and the Frobenius map is the
isomorphism with the inverse image. -/
theorem exists_forgetPlus_constant_iso :
    ∃ c : (forgetPlus φ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) ≅
        constantPlus ℂ X,
      (inversePlus φ).app _ ≫ c.hom =
        (inverseImagePlus ℂ φ).map c.hom ≫ (pullConstantIso φ).hom := by
  have := comp_preservesFiniteLimits
    (Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ))
    (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteColimits
    (Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ))
    (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) (toPoint X))
    (TopCat.Sheaf.pullback _ φ)
  have := comp_preservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) (toPoint X))
    (TopCat.Sheaf.pullback _ φ)
  have key (Φ : TopCat.Sheaf (ModuleCat.{0} ℂ) X ⥤ TopCat.Sheaf (ModuleCat.{0} ℂ) X)
      {E F : TopCat.Sheaf (ModuleCat.{0} ℂ) X} (e : E ≅ F) {a : Φ.obj F ⟶ F} {b : Φ.obj E ⟶ E}
      (h : Φ.map e.hom ≫ a = b ≫ e.hom) : a ≫ e.inv = Φ.map e.inv ≫ b := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, ← Φ.map_comp_assoc, e.inv_hom_id, Φ.map_id,
      Category.id_comp]
  exact exists_mapDerivedPlus_single_iso (inverseStr φ) (pullbackCompIso ℂ φ (toPoint X)).hom
    ((pullbackConstantSheafIso ℂ (toPoint X)).symm.app _)
    ((congrArg (· ≫ _) (inverseStr_constant φ)).trans
      (key _ ((pullbackConstantSheafIso ℂ (toPoint X)).app _)
        (pullbackConstantSheafIso_comp (ModuleCat.of ℂ ℂ) φ (toPoint X))))

instance : NatTrans.CommShift (inversePlus φ) ℤ := by
  unfold inversePlus
  infer_instance

/-- An isomorphism that is compatible with maps from the values of an endofunctor is so after a
shift. -/
theorem exists_shift_iso {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {U : C ⥤ D} [U.CommShift ℤ] {Φ : D ⥤ D} [Φ.CommShift ℤ] (τ : U ⋙ Φ ⟶ U)
    [NatTrans.CommShift τ ℤ] {E : C} {K : D} {e : Φ.obj K ⟶ K} (c : U.obj E ≅ K)
    (h : τ.app E ≫ c.hom = Φ.map c.hom ≫ e) (s : ℤ) :
    ∃ c' : U.obj (E⟦s⟧) ≅ K⟦s⟧, τ.app _ ≫ c'.hom = Φ.map c'.hom ≫ shiftBack e s := by
  refine ⟨(U.commShiftIso s).app E ≪≫ (shiftFunctor D s).mapIso c, ?_⟩
  have h₁ := congrArg (shiftFunctor D s).map h
  rw [Functor.map_comp, Functor.map_comp] at h₁
  simp [NatTrans.app_shift τ s E, Functor.commShiftIso_comp_hom_app, shiftBack, h₁]

/-- The Frobenius maps of the shifts of the constant sheaf are the isomorphisms with the inverse
images. -/
theorem exists_forgetPlus_constant_shift_iso (s : ℤ) :
    ∃ c : (forgetPlus φ).obj (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))⟦s⟧) ≅
        (constantPlus ℂ X)⟦s⟧,
      (inversePlus φ).app _ ≫ c.hom =
        (inverseImagePlus ℂ φ).map c.hom ≫ shiftBack (pullConstantIso φ).hom s := by
  obtain ⟨c, hc⟩ := exists_forgetPlus_constant_iso φ
  exact exists_shift_iso (inversePlus φ) c hc s

end WebsterWilliamson.FrobeniusSheaf
