/-
The derived external product with a sheaf in one degree.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.BifunctorRows
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.TotalisationShift

/-!
# The derived external product with a sheaf in one degree

As a functor of the first variable, the derived external product with a sheaf `N` in degree `n` is
the exact functor `(-) ⊠ N` applied termwise, shifted by `-n`.

## Main results

* `GradedRingDiagram.derivedExternalProductSingleIso`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] {D : Type*} [Category D]
  [Abelian D] [HasDerivedCategory D] {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The derived functor of a composite of exact functors is the composite of theirs. -/
def mapDerivedCategoryCompIso :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory :=
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
      ((F ⋙ G).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    ((F ⋙ G).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
    ((F ⋙ G).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

/-- Naturally isomorphic exact functors have naturally isomorphic derived functors. -/
def mapDerivedCategoryIso {F' : C ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (e : F ≅ F') : F.mapDerivedCategory ≅ F'.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    (F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
    (F'.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (up ℤ)) _)

section Bifunctor

variable {C' : Type*} [Category C'] [Abelian C'] [HasDerivedCategory C']
  (T : CochainComplex C ℤ ⥤ CochainComplex C' ℤ ⥤ CochainComplex E ℤ)
  (T' : DerivedCategory C ⥤ DerivedCategory C' ⥤ DerivedCategory E)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso C (up ℤ)) (HomologicalComplex.quasiIso C' (up ℤ))
    (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) T']

/-- A derived bifunctor with a fixed complex is induced by the bifunctor of complexes. -/
def derivedFlipIso (L : CochainComplex C' ℤ) :
    DerivedCategory.Q ⋙ T'.flip.obj (DerivedCategory.Q.obj L) ≅ T.flip.obj L ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun K => ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso C (up ℤ)) (HomologicalComplex.quasiIso C' (up ℤ))
      (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) T').app K).app L)
    fun f => NatTrans.congr_app
      ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso C (up ℤ)) (HomologicalComplex.quasiIso C' (up ℤ))
        (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) T').hom.naturality f) L

/-- A derived bifunctor with an object in one degree, if on complexes it is an exact functor
applied termwise and shifted. -/
def derivedFlipSingleIso {H : C ⥤ E} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] {S : C' ⥤ CochainComplex C' ℤ} {S' : C' ⥤ DerivedCategory C'}
    (s : S' ≅ S ⋙ DerivedCategory.Q) {N : C'} {n : ℤ}
    (t : T.flip.obj (S.obj N) ≅ H.mapHomologicalComplex (up ℤ) ⋙ shiftFunctor _ n) :
    T'.flip.obj (S'.obj N) ≅ H.mapDerivedCategory ⋙ shiftFunctor _ n :=
  T'.flip.mapIso (s.app N) ≪≫
    (have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
        (T.flip.obj (S.obj N) ⋙ DerivedCategory.Q)
        (T'.flip.obj (DerivedCategory.Q.obj (S.obj N))) := ⟨derivedFlipIso T T' _⟩
    have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
        ((H.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙ shiftFunctor _ n)
        (H.mapDerivedCategory ⋙ shiftFunctor _ n) :=
      ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight H.mapDerivedCategoryFactors _⟩
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (up ℤ))
      (T.flip.obj (S.obj N) ⋙ DerivedCategory.Q)
      ((H.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙ shiftFunctor _ n)
      (T'.flip.obj (DerivedCategory.Q.obj (S.obj N))) (H.mapDerivedCategory ⋙ shiftFunctor _ n)
      (Functor.isoWhiskerRight t _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (DerivedCategory.Q.commShiftIso n) ≪≫
        (Functor.associator _ _ _).symm))

end Bifunctor

end KernelCalculus.CategoryTheory.Functor

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The external products of a module with the terms of a complex, in the module. -/
def externalRow (L : CochainComplex Y.Modules ℤ) :
    X.Modules ⥤ CochainComplex (X.prod Y).Modules ℤ where
  obj M := (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).obj L
  map f := (NatTrans.mapHomologicalComplex ((externalProduct X Y).map f) (up ℤ)).app L
  map_id M := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    simp
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    simp

instance (L : CochainComplex Y.Modules ℤ) : (externalRow (X := X) L).Additive where
  map_add {_ _ f g} := HomologicalComplex.hom_ext _ _ fun q =>
    (NatTrans.congr_app ((externalProduct X Y).map_add (f := f) (g := g)) (L.X q)).trans rfl

instance (N : Y.Modules) : PreservesFiniteLimits ((externalProduct X Y).flip.obj N) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance (N : Y.Modules) : PreservesFiniteColimits ((externalProduct X Y).flip.obj N) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The row of a sheaf in degree `n` is the external product in degree `n`. -/
def externalRowSingleIso (N : Y.Modules) (n : ℤ) :
    externalRow (X := X) ((HomologicalComplex.single Y.Modules (up ℤ) n).obj N) ≅
      (externalProduct X Y).flip.obj N ⋙ HomologicalComplex.single _ (up ℤ) n :=
  NatIso.ofComponents
    (fun M => (HomologicalComplex.singleMapHomologicalComplex
      ((externalProduct X Y).obj M) (up ℤ) n).app N)
    fun f => HomologicalComplex.to_single_hom_ext (by
      simp [externalRow, HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      exact ((NatTrans.naturality_assoc ((externalProduct X Y).map f) _ _).symm))

/-- The external product with a complex is the totalisation of its rows. -/
def externalTotalRowIso (L : CochainComplex Y.Modules ℤ) :
    (externalTotal X Y).flip.obj L ≅ HomologicalComplex₂.totalisation (externalRow L) :=
  Functor.mapBifunctorRowsIso (externalProduct X Y) L

/-- The total external product with a sheaf in degree `n`. -/
def externalTotalSingleIsoShift (N : Y.Modules) (n : ℤ) :
    (externalTotal X Y).flip.obj ((HomologicalComplex.single Y.Modules (up ℤ) n).obj N) ≅
      ((externalProduct X Y).flip.obj N).mapHomologicalComplex (up ℤ) ⋙ shiftFunctor _ (-n) :=
  externalTotalRowIso _ ≪≫
    HomologicalComplex₂.totalisationIso (externalRowSingleIso N n ≪≫
      Functor.isoWhiskerLeft _
        ((CochainComplex.singleFunctors (X.prod Y).Modules).shiftIso (-n) n 0 (by omega)).symm ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    HomologicalComplex₂.totalisationShiftIso
      ((externalProduct X Y).flip.obj N ⋙ HomologicalComplex.single _ (up ℤ) 0) (-n) ≪≫
    Functor.isoWhiskerRight (HomologicalComplex₂.totalisationSingleIso _) _

/-- The total external product of complexes induces the derived one. -/
@[implicit_reducible]
def externalLifting : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (derivedExternalProduct X Y) :=
  Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
    DerivedCategory.Q

attribute [local instance] externalLifting

variable (X) in
/-- On complexes the derived external product with a fixed complex is the total one. -/
def derivedExternalProductFlipIso (L : CochainComplex Y.Modules ℤ) :
    DerivedCategory.Q ⋙ (derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L) ≅
      (externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q :=
  CategoryTheory.Functor.derivedFlipIso (externalTotal X Y) (derivedExternalProduct X Y) L

/-- **The derived external product with a sheaf in degree `n`.** -/
def derivedExternalProductSingleIso (N : Y.Modules) (n : ℤ) :
    (derivedExternalProduct X Y).flip.obj ((DerivedCategory.singleFunctor Y.Modules n).obj N) ≅
      ((externalProduct X Y).flip.obj N).mapDerivedCategory ⋙ shiftFunctor _ (-n) :=
  CategoryTheory.Functor.derivedFlipSingleIso (externalTotal X Y) (derivedExternalProduct X Y)
    (DerivedCategory.singleFunctorIsoCompQ Y.Modules n) (externalTotalSingleIsoShift N n)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
