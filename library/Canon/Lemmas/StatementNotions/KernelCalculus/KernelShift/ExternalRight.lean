/-
The shift of external products with a fixed object, natural in both variables.
-/
import Canon.Lemmas.CategoryTheory.LocalizationShiftBifunctor
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftNatural

/-!
# The shift of external products with a fixed object is natural in both variables

A localised bifunctor with its second variable fixed takes its shift structure from a functor of
complexes.  If the bifunctor has a shift isomorphism natural in both variables, induced by one of
complexes that agrees with the former, the two shift isomorphisms agree.  This is proved for
arbitrary categories, then for bifunctors induced by total complexes, and applied once to external
products, so that complexes of sheaves are never compared by unfolding.

## Main results

* `KernelCalculus.KhovanovStudies.KernelShift.flip_commShiftIso_hom_app`
* `KernelCalculus.KhovanovStudies.KernelShift.derivedExternalProduct_flip_commShiftIso_hom_app`
-/

open CategoryTheory KernelCalculus.CategoryTheory Category Limits ComplexShape

noncomputable section

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

namespace KernelCalculus.KhovanovStudies.KernelShift

section Lifted

variable {C₁ C₂ C D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* C] [Category* D₁]
  [Category* D₂] [Category* E] (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁)
  (W₂ : MorphismProperty C₂) [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]

/-- An isomorphism of localised bifunctors, given on the objects before localisation. -/
def liftedIso {H : D₁ ⥤ D₂ ⥤ E} {K : D₁ ⥤ D₂ ⥤ E}
    (m : (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj H ≅
      (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj K) : H ≅ K :=
  let F := (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj K
  letI : Localization.Lifting₂ L₁ L₂ W₁ W₂ F H := ⟨m⟩
  letI : Localization.Lifting₂ L₁ L₂ W₁ W₂ F K := ⟨Iso.refl _⟩
  Localization.lift₂NatIso L₁ L₂ W₁ W₂ F F _ _ (Iso.refl F)

/-- It is the given isomorphism on the objects before localisation. -/
theorem liftedIso_hom_app_app {H K : D₁ ⥤ D₂ ⥤ E}
    (m : (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj H ≅
      (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj K) (X : C₁) (Y : C₂) :
    ((liftedIso L₁ L₂ W₁ W₂ m).hom.app (L₁.obj X)).app (L₂.obj Y) = (m.hom.app X).app Y := by
  let F := (((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj K
  let _ : Localization.Lifting₂ L₁ L₂ W₁ W₂ F H := ⟨m⟩
  let _ : Localization.Lifting₂ L₁ L₂ W₁ W₂ F K := ⟨Iso.refl _⟩
  refine (Localization.lift₂NatTrans_app_app L₁ L₂ W₁ W₂ F F H K (𝟙 F) X Y).trans ?_
  exact (congrArg (_ ≫ ·) (id_comp _)).trans (comp_id _)

variable {A : Type*} [AddMonoid A] [HasShift C₁ A] [HasShift C A]
  [HasShift D₁ A] [HasShift E A] {L₁ L₂} {L : C ⥤ E} [L₁.CommShift A]
  [L.CommShift A] {T : C₁ ⥤ C} [T.CommShift A] {Fd : D₁ ⥤ E} [Fd.CommShift A]
  {G : C₁ ⥤ C₂ ⥤ C} {G' : D₁ ⥤ D₂ ⥤ E}

/-- The shift structure of a localised bifunctor with one object fixed, carried along the comparison
with a functor commuting with shifts, is the one natural in both variables. -/
theorem flip_commShiftIso_hom_app (fac : L₁ ⋙ Fd ≅ T ⋙ L) [NatTrans.CommShift fac.hom A]
    {X : C₂} {Y : D₂} (i : L₂.obj X ≅ Y) (e : T ≅ G.flip.obj X) {s : A}
    (τ : shiftFunctor C₁ s ⋙ G ≅ G ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor C s))
    (hτ : ∀ K, (T.commShiftIso s).hom.app K ≫ (e.hom.app K)⟦s⟧' =
      e.hom.app (K⟦s⟧) ≫ (τ.hom.app K).app X)
    [Localization.Lifting₂ L₁ L₂ W₁ W₂ (G ⋙ (Functor.whiskeringRight _ _ _).obj L) G']
    {ρ : Fd ≅ G'.flip.obj Y}
    (hρ : letI : Localization.Lifting L₁ W₁ (T ⋙ L) Fd := ⟨fac⟩
      letI : Localization.Lifting L₁ W₁ (G.flip.obj X ⋙ L) (G'.flip.obj (L₂.obj X)) :=
        Localization.Lifting₂.snd L₁ L₂ W₁ W₂ (G ⋙ (Functor.whiskeringRight _ _ _).obj L) G' X
      ρ = Localization.liftNatIso L₁ W₁ (T ⋙ L) (G.flip.obj X ⋙ L) Fd (G'.flip.obj (L₂.obj X))
        (Functor.isoWhiskerRight e L) ≪≫ G'.flip.mapIso i)
    {σ : shiftFunctor D₁ s ⋙ G' ≅
      G' ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor E s)}
    (hσ : σ = liftedIso L₁ L₂ W₁ W₂ (Functor.whiskeringLeft₂CommIso (L₁.commShiftIso s)
      (Localization.Lifting₂.iso L₁ L₂ W₁ W₂ (G ⋙ (Functor.whiskeringRight _ _ _).obj L) G')
      τ (L.commShiftIso s))) (M : D₁) :
    letI := Functor.CommShift.ofIso ρ A
    ((G'.flip.obj Y).commShiftIso s).hom.app M = (σ.hom.app M).app Y := by
  subst hρ hσ
  let _ : Localization.Lifting L₁ W₁ (T ⋙ L) Fd := ⟨fac⟩
  let _ : Localization.Lifting L₁ W₁ (G.flip.obj X ⋙ L) (G'.flip.obj (L₂.obj X)) :=
    Localization.Lifting₂.snd L₁ L₂ W₁ W₂ (G ⋙ (Functor.whiskeringRight _ _ _).obj L) G' X
  refine Functor.ofIso_commShiftIso_hom_app_eq (Localization.liftNatIso L₁ W₁ (T ⋙ L)
    (G.flip.obj X ⋙ L) Fd (G'.flip.obj (L₂.obj X)) (Functor.isoWhiskerRight e L)) i _
    (Functor.localisedShift_compatibility W₁ fac e.hom τ.hom
      (Localization.Lifting₂.iso L₁ L₂ W₁ W₂ (G ⋙ (Functor.whiskeringRight _ _ _).obj L) G')
      hτ _ (fun K => ?_) _ fun K => Localization.liftNatTrans_app ..) M
  refine (liftedIso_hom_app_app ..).trans ?_
  simp [Functor.whiskeringLeft₂CommIso]

end Lifted

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive]
  [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  (Φ : C₁ ⥤ CochainComplex D ℤ) [Φ.Additive] (L : CochainComplex C₂ ℤ)

/-- The shift isomorphism of the total complexes of a bifunctor at two complexes. -/
theorem mapBifunctorTotalShiftLeftIso_hom_app_app (K : CochainComplex C₁ ℤ) (s : ℤ) :
    ((Functor.mapBifunctorTotalShiftLeftIso F s).hom.app K).app L =
      HomologicalComplex₂.total.map
          (((Functor.mapBifunctorHomologicalComplexShiftLeftIso F s).hom.app K).app L) (up ℤ) ≫
        (HomologicalComplex₂.totalFunctorShiftIso s).hom.app
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A totalisation isomorphic to the bicomplexes of a bifunctor with one complex fixed carries
shifts to the shift isomorphism of their total complexes. -/
theorem totalisation_shift_bifunctor
    (e : Φ.mapHomologicalComplex (up ℤ) ⟶
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).flip.obj L)
    (K : CochainComplex C₁ ℤ) (s : ℤ)
    (he : ∀ p q, ((e.app (K⟦s⟧)).f p).f q = ((e.app K).f (p + s)).f q) :
    ((HomologicalComplex₂.totalisation Φ).commShiftIso s).hom.app K ≫
        (HomologicalComplex₂.total.map (e.app K) (up ℤ))⟦s⟧' =
      HomologicalComplex₂.total.map (e.app (K⟦s⟧)) (up ℤ) ≫
        ((Functor.mapBifunctorTotalShiftLeftIso F s).hom.app K).app L := by
  rw [mapBifunctorTotalShiftLeftIso_hom_app_app]
  refine HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  simp [Functor.commShiftIso_comp_hom_app,
    Functor.mapBifunctorHomologicalComplexShiftLeftIso, HomologicalComplex₂.totalFunctorShiftIso]
  erw [HomologicalComplex₂.ι_totalShift₁Iso_hom_f_assoc _ s p q n h (p + s) rfl (n + s) rfl,
    HomologicalComplex₂.ι_totalShift₁Iso_hom_f _ s p q n h (p + s) rfl (n + s) rfl]
  simp [HomologicalComplex₂.shiftFunctor₁XXIso, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, he]
  exact congrArg (_ ≫ ·) (id_comp _).symm

end

section Derived

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] {A₂ : Type u₂} [Category.{v₂} A₂]
  [Abelian A₂] {B : Type u₃} [Category.{v₃} B] [Abelian B]
  [HasDerivedCategory.{w₁} A₁] [HasDerivedCategory.{w₂} A₂] [HasDerivedCategory.{w₃} B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (F : A₁ ⥤ A₂ ⥤ B) [F.Additive] [∀ M : A₁, (F.obj M).Additive]
  (G' : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory B)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
    ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) G']
  (Φ : A₁ ⥤ CochainComplex B ℤ) [Φ.Additive]
  (h : (HomologicalComplex.quasiIso A₁ (up ℤ)).IsInvertedBy
    (HomologicalComplex₂.totalisation Φ ⋙ DerivedCategory.Q))
  {L : CochainComplex A₂ ℤ}

/-- The shift structure of a bifunctor induced by total complexes, with one object fixed. -/
theorem total_flip_commShiftIso_hom_app
    {c : ∀ M j, (Φ.obj M).X j ≅ (F.obj M).obj (L.X j)}
    {hd : ∀ M i j, (c M i).hom ≫ (F.obj M).map (L.d i j) = (Φ.obj M).d i j ≫ (c M j).hom}
    {hc : ∀ {M M' : A₁} (f : M ⟶ M') (j : ℤ),
      (Φ.map f).f j ≫ (c M' j).hom = (c M j).hom ≫ (F.map f).app (L.X j)}
    {M : DerivedCategory A₂} (i : DerivedCategory.Q.obj L ≅ M)
    {ρ : HomologicalComplex₂.derivedTotalisation Φ h ≅ G'.flip.obj M}
    (hρ :
      letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
          ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))).flip.obj L ⋙
              DerivedCategory.Q) (G'.flip.obj (DerivedCategory.Q.obj L)) :=
        Localization.Lifting₂.snd DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
          ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))) ⋙
              (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) G' L
      ρ = Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A₁ (up ℤ))
          (HomologicalComplex₂.totalisation Φ ⋙ DerivedCategory.Q)
          ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))).flip.obj L ⋙
              DerivedCategory.Q) _ _
          (Functor.isoWhiskerRight (HomologicalComplex₂.totalisationRightIso c hd hc)
            DerivedCategory.Q) ≪≫
        G'.flip.mapIso i) {s : ℤ}
    {σ : shiftFunctor (DerivedCategory A₁) s ⋙ G' ≅
      G' ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory B) s)}
    (hσ : σ = liftedIso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
      (Functor.whiskeringLeft₂CommIso (DerivedCategory.Q.commShiftIso s)
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
          ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
            (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))) ⋙
              (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) G')
        (Functor.mapBifunctorTotalShiftLeftIso F s) (DerivedCategory.Q.commShiftIso s)))
    (A : DerivedCategory A₁) :
    letI := Functor.CommShift.ofIso ρ ℤ
    ((G'.flip.obj M).commShiftIso s).hom.app A = (σ.hom.app A).app M :=
  flip_commShiftIso_hom_app (HomologicalComplex.quasiIso A₁ (up ℤ))
    (HomologicalComplex.quasiIso A₂ (up ℤ)) (HomologicalComplex₂.derivedTotalisationFactors Φ h)
    (G := F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))) i
    (HomologicalComplex₂.totalisationRightIso c hd hc) (Functor.mapBifunctorTotalShiftLeftIso F s)
    (fun K => totalisation_shift_bifunctor F Φ L _ K s fun _ _ => rfl) hρ hσ A

end Derived

open _root_.KernelCalculus.AlgebraicGeometry _root_.AlgebraicGeometry GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- **The shift isomorphism with a fixed object is the one natural in both variables.** -/
theorem derivedExternalProduct_flip_commShiftIso_hom_app (B : DerivedCategory Y.Modules)
    (A : DerivedCategory X.Modules) (s : ℤ) :
    (((derivedExternalProduct X Y).flip.obj B).commShiftIso s).hom.app A =
      ((derivedExternalProductShiftLeftIso X Y s).hom.app A).app B :=
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (((externalProduct X Y).mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor (X.prod Y).Modules (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y) :=
    Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
      DerivedCategory.Q
  total_flip_commShiftIso_hom_app (externalProduct X Y) (derivedExternalProduct X Y)
    (externalRight (X := X) (DerivedCategory.Q.objPreimage B))
    (isInvertedBy_externalRight X Y (DerivedCategory.Q.objPreimage B))
    (hc := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (DerivedCategory.Q.objObjPreimageIso B)
    (ρ := derivedExternalProductRightIso X Y B) rfl
    (σ := derivedExternalProductShiftLeftIso X Y s) rfl A

end KernelCalculus.KhovanovStudies.KernelShift

end
