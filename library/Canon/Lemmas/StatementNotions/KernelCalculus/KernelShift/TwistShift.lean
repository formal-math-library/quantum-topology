/-
Twists of the first object of external products and shifts of the second.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionShiftTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.ShiftRight

/-!
# A twist of the first object and a shift of the second

A twist of the first object and a shift of the second come out of a derived bifunctor in either
order when they do on total complexes.  Everything is proved for a bifunctor of abelian categories;
at the external product only the statement about derived categories is compared.

## Main results

* `KernelCalculus.KhovanovStudies.KernelShift.transportLeftIso`
* `KernelCalculus.KhovanovStudies.KernelShift.externalTwistLeftIso`
* `KernelCalculus.KhovanovStudies.KernelShift.externalTwistShift_exchange`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelShift

universe w₁ w₂ w₃

section Total

open Functor KernelCalculus.CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {G₁ : C₁ ⥤ C₁} [G₁.Additive] {G₂ : C₂ ⥤ C₂} [G₂.Additive] {H : D ⥤ D} [H.Additive]
  (e : G₁ ⋙ F ⋙ (whiskeringLeft _ _ _).obj G₂ ≅ F ⋙ (whiskeringRight _ _ _).obj H)
  (z : G₂ ≅ 𝟭 C₂) [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

/-- The transport of total complexes in the first variable, the functor of the second being the
identity up to `z`. -/
def transportLeftIso :
    G₁.mapHomologicalComplex (up ℤ) ⋙
        (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ)) :=
  (isoWhiskerLeft (G₁.mapHomologicalComplex (up ℤ) ⋙
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))))
    ((whiskeringLeft _ _ _).mapIso (NatIso.mapHomologicalComplex z (up ℤ) ≪≫
      mapHomologicalComplexIdIso C₂ (up ℤ)))).symm ≪≫
    mapBifunctorTotalTransportIso e

set_option backward.isDefEq.respectTransparency false in
/-- On the summands the transport is `e` after the inverse of `z`. -/
@[reassoc]
theorem ι_transportLeftIso_hom (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    (p q n : ℤ) (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) :
    HomologicalComplex₂.ιTotal
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
          ((G₁.mapHomologicalComplex (up ℤ)).obj K)).obj L) (up ℤ) p q n h ≫
        (((transportLeftIso e z).hom.app K).app L).f n =
      (F.obj (G₁.obj (K.X p))).map (z.inv.app (L.X q)) ≫ (e.hom.app (K.X p)).app (L.X q) ≫
        H.map (HomologicalComplex₂.ιTotal
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) (up ℤ) p q n h) := by
  rw [show ((transportLeftIso e z).hom.app K).app L =
    HomologicalComplex₂.total.map
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
          ((G₁.mapHomologicalComplex (up ℤ)).obj K)).map
            ((mapHomologicalComplexIdIso C₂ (up ℤ)).inv.app L ≫
              (NatTrans.mapHomologicalComplex z.inv (up ℤ)).app L)) (up ℤ) ≫
      HomologicalComplex₂.total.map
        (((mapBifunctorHomologicalComplexTransportIso e).hom.app K).app L) (up ℤ) ≫
      HomologicalComplex₂.totalMapComparison H
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) from rfl]
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map_assoc]
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) rfl
    (HomologicalComplex₂.ι_totalMapComparison_f H
      (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) p q n h))
  simp
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- A transport of the first complex and a shift of the second come out in either order. -/
theorem transportLeftIso_exchange (y : ℤ) :
    ExchangesCommute (transportLeftIso e z) (mapBifunctorTotalShiftRightIso F y)
      ((H.mapHomologicalComplex (up ℤ)).commShiftIso y) := by
  intro K L
  refine HomologicalComplex.hom_ext _ _ fun n => HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  simp only [mapBifunctorTotalShiftRightIso, NatIso.ofComponents_hom_app]
  simp [ι_transportLeftIso_hom_assoc, ι_transportLeftIso_hom,
    Functor.mapHomologicalComplex_commShiftIso_eq,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
    HomologicalComplex.XIsoOfEq]
  erw [Category.comp_id, ← H.map_comp,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl]
  simp [HomologicalComplex.XIsoOfEq]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Total

section Derived

open CochainComplex Functor KernelCalculus.CategoryTheory.Functor

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  (T : CochainComplex A ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex C ℤ)
  (E : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E]
  (H₁ : A ⥤ A) [H₁.Additive] [PreservesFiniteLimits H₁] [PreservesFiniteColimits H₁]
  (H₂ : B ⥤ B) [H₂.Additive] [PreservesFiniteLimits H₂] [PreservesFiniteColimits H₂]
  (H₃ : C ⥤ C) [H₃.Additive] [PreservesFiniteLimits H₃] [PreservesFiniteColimits H₃]
  (e : H₁.mapHomologicalComplex (up ℤ) ⋙ T ⋙
      (whiskeringLeft _ _ _).obj (H₂.mapHomologicalComplex (up ℤ)) ≅
    T ⋙ (whiskeringRight _ _ _).obj (H₃.mapHomologicalComplex (up ℤ)))
  (z : H₂.mapHomologicalComplex (up ℤ) ≅ 𝟭 (CochainComplex B ℤ))
  {y : ℤ} (e₂ : T ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex B ℤ) y) ≅
    T ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex C ℤ) y))

/-- An exchange of exact functors with the total complexes, on the classes of complexes. -/
def liftTransportIso :
    (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (H₁.mapDerivedCategory ⋙ E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory) ≅
      (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory) :=
  isoWhiskerRight H₁.mapDerivedCategoryFactors
      (E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory ⋙
        (whiskeringLeft _ _ _).obj DerivedCategory.Q) ≪≫
    isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⋙ E)
      ((whiskeringLeft _ _ _).mapIso H₂.mapDerivedCategoryFactors) ≪≫
    isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ))
      (isoWhiskerRight (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ))
        (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
        ((whiskeringLeft _ _ _).obj (H₂.mapHomologicalComplex (up ℤ)))) ≪≫
    isoWhiskerRight e ((whiskeringRight _ _ _).obj DerivedCategory.Q) ≪≫
    isoWhiskerLeft T ((whiskeringRight _ _ _).mapIso H₃.mapDerivedCategoryFactors.symm) ≪≫
    isoWhiskerRight (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso A (up ℤ))
        (HomologicalComplex.quasiIso B (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E).symm
      ((whiskeringRight _ _ _).obj H₃.mapDerivedCategory)

/-- An exchange of exact functors with a derived bifunctor. -/
def derivedTransportIso :
    H₁.mapDerivedCategory ⋙ E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory ≅
      E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory :=
  let F := (((whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory)
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (H₁.mapDerivedCategory ⋙ E ⋙ (whiskeringLeft _ _ _).obj H₂.mapDerivedCategory) :=
    ⟨liftTransportIso T E H₁ H₂ H₃ e⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      F (E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    F F _ _ (Iso.refl F)

/-- The functor of the second variable is the identity on derived categories. -/
def derivedIdentityIso : H₂.mapDerivedCategory ≅ 𝟭 (DerivedCategory B) :=
  (descendMapIso H₂).symm ≪≫ descendNatIso z ≪≫ descendId

/-- The exchange with a functor of the first variable alone. -/
def derivedTransportLeftIso :
    H₁.mapDerivedCategory ⋙ E ≅ E ⋙ (whiskeringRight _ _ _).obj H₃.mapDerivedCategory :=
  (isoWhiskerLeft (H₁.mapDerivedCategory ⋙ E)
    ((whiskeringLeft _ _ _).mapIso (derivedIdentityIso H₂ z))).symm ≪≫
    derivedTransportIso T E H₁ H₂ H₃ e

omit [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₃} C] in
set_option backward.isDefEq.respectTransparency false in
/-- The identification with the identity on the class of a complex. -/
theorem derivedIdentityIso_inv_app (L : CochainComplex B ℤ) :
    (derivedIdentityIso H₂ z).inv.app (DerivedCategory.Q.obj L) ≫
        H₂.mapDerivedCategoryFactors.hom.app L =
      DerivedCategory.Q.map (z.inv.app L) := by
  simp [derivedIdentityIso, descendMapIso, descendNatIso, descendId, Localization.Lifting.iso]

set_option backward.isDefEq.respectTransparency false in
/-- On the classes of complexes the exchange is that of the total complexes. -/
theorem derivedTransportLeftIso_hom_app_app (K : CochainComplex A ℤ) (L : CochainComplex B ℤ) :
    ((derivedTransportLeftIso T E H₁ H₂ H₃ e z).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((whiskeringLeft₂CommIso H₁.mapDerivedCategoryFactors.symm
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
          (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
        ((isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ) ⋙ T)
          ((whiskeringLeft _ _ _).mapIso z)).symm ≪≫ e)
        H₃.mapDerivedCategoryFactors.symm).hom.app K).app L := by
  rw [derivedTransportLeftIso, derivedTransportIso]
  dsimp only [Localization.lift₂NatIso, Iso.refl_hom, Iso.trans_hom, NatTrans.comp_app]
  rw [Localization.lift₂NatTrans_app_app]
  dsimp [Localization.Lifting₂.iso, liftTransportIso, whiskeringLeft₂CommIso]
  simp only [Functor.map_comp, Category.assoc, Category.comp_id]
  have hn := (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E).hom.app
      ((H₁.mapHomologicalComplex (up ℤ)).obj K) |>.naturality (z.inv.app L)
  dsimp [Localization.Lifting₂.iso] at hn
  erw [reassoc_of% (E.map (H₁.mapDerivedCategoryFactors.hom.app K)).naturality]
  rw [← Functor.map_comp_assoc, derivedIdentityIso_inv_app]
  dsimp
  erw [reassoc_of% hn]

set_option backward.isDefEq.respectTransparency false in
/-- A functor of the first object and a shift of the second come out of a derived bifunctor in
either order when they do on complexes. -/
theorem derivedTransportLeftIso_exchange
    (he : ExchangesCommute ((isoWhiskerLeft (H₁.mapHomologicalComplex (up ℤ) ⋙ T)
        ((whiskeringLeft _ _ _).mapIso z)).symm ≪≫ e) e₂
      ((H₃.mapHomologicalComplex (up ℤ)).commShiftIso y))
    (M : DerivedCategory A) (N : DerivedCategory B) :
    ((derivedTransportLeftIso T E H₁ H₂ H₃ e z).hom.app M).app (N⟦y⟧) ≫
        H₃.mapDerivedCategory.map (((derivedShiftRightIso T E e₂).hom.app M).app N) ≫
          (H₃.mapDerivedCategory.commShiftIso y).hom.app ((E.obj M).obj N) =
      ((derivedShiftRightIso T E e₂).hom.app (H₁.mapDerivedCategory.obj M)).app N ≫
        (((derivedTransportLeftIso T E H₁ H₂ H₃ e z).hom.app M).app N)⟦y⟧' :=
  whiskeringLeft₂_exchange H₁.mapDerivedCategoryFactors.symm
    ((DerivedCategory.Q (C := B)).commShiftIso y) H₃.mapDerivedCategoryFactors.symm
    ((DerivedCategory.Q (C := C)).commShiftIso y)
    (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
    _ e₂ _ _ ((H₃.mapHomologicalComplex (up ℤ)).commShiftIso y)
    (H₃.mapDerivedCategory.commShiftIso y).hom
    (derivedTransportLeftIso_hom_app_app T E H₁ H₂ H₃ e z)
    (derivedShiftRightIso_hom_app_app T E e₂)
    (fun Z => by
      have h := NatTrans.shift_app_comm H₃.mapDerivedCategoryFactors.inv y Z
      simp [commShiftIso_comp_hom_app] at h ⊢
      exact h.symm)
    he M N

end Derived

section External

open _root_.KernelCalculus.AlgebraicGeometry _root_.AlgebraicGeometry GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (m y : ℤ)

/-- **The derived external product of a twisted first object.** -/
def externalTwistLeftIso :
    X.derivedTwist m ⋙ derivedExternalProduct X Y ≅
      derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist m) :=
  (Functor.isoWhiskerLeft (X.derivedTwist m ⋙ derivedExternalProduct X Y)
    ((Functor.whiskeringLeft _ _ _).mapIso (derivedTwistZeroIso Y))).symm ≪≫
    derivedExternalProductTwistIso X Y (add_zero m)

/-- **A twist of the first object and a shift of the second come out in either order.** -/
theorem externalTwistShift_exchange (M : DerivedCategory X.Modules)
    (N : DerivedCategory Y.Modules) :
    ((externalTwistLeftIso X Y m).hom.app M).app (N⟦y⟧) ≫
        ((X.prod Y).derivedTwist m).map
          (((externalShiftRightIso X Y y).hom.app M).app N) ≫
          (((X.prod Y).derivedTwist m).commShiftIso y).hom.app
            (((derivedExternalProduct X Y).obj M).obj N) =
      ((externalShiftRightIso X Y y).hom.app ((X.derivedTwist m).obj M)).app N ≫
        (((externalTwistLeftIso X Y m).hom.app M).app N)⟦y⟧' :=
  derivedTransportLeftIso_exchange (externalTotal X Y) (derivedExternalProduct X Y) (X.twist m)
    (Y.twist 0) ((X.prod Y).twist m) (externalTotalTwistIso X Y (add_zero m))
    (NatIso.mapHomologicalComplex (twistZeroFunctorIso (X := Y)) (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso Y.Modules (up ℤ))
    (totalShiftRightIso X Y y)
    (transportLeftIso_exchange (externalProductTwistIso X Y (add_zero m))
      (twistZeroFunctorIso (X := Y)) y)
    M N

end External

end KernelCalculus.KhovanovStudies.KernelShift

end
