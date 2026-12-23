/-
The twists of the steps of a transform correspond to those of the derived steps.
-/
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelShift.Exchange
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.Exchange
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.ModuleTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelTransform.Transform

/-!
# The twists of the steps of a transform and of the derived steps

A pullback and an external product with a fixed complex are induced by functors of complexes, and
the twists of these correspond to the twists of the derived functors.  The general statements come
first; each concrete one only names the definitions it compares.

## Main results

* `KernelCalculus.KhovanovStudies.KernelCut.corresponds_pullback`
* `KernelCalculus.KhovanovStudies.KernelCut.corresponds_external`
-/

noncomputable section

open CategoryTheory KernelCalculus.CategoryTheory Category Limits ComplexShape AlgebraicGeometry
  GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open KhovanovStudies.KernelTransform KernelCalculus.KhovanovStudies.KernelTransform

namespace KernelCalculus.KhovanovStudies.KernelCut

open _root_.KhovanovStudies

/-- An identity of composites with isomorphisms, solved for the last. -/
private theorem inv_comp_comp {C : Type*} [Category* C] {a b c d : C} {f : a ≅ b} {g : a ⟶ c}
    {h : c ⟶ d} {k : b ≅ d} (w : f.hom = g ≫ h ≫ k.inv) : f.inv ≫ g ≫ h = k.hom := by
  rw [← cancel_epi f.hom, Iso.hom_inv_id_assoc, w, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

section Totalisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ n, HasColimitsOfShape (Discrete (HomologicalComplex₂.totalDegree n)) B]
  [∀ n, HasExactColimitsOfShape (Discrete (HomologicalComplex₂.totalDegree n)) B]
  (H : A ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (H' : B ⥤ B) [H'.Additive] [PreservesFiniteLimits H'] [PreservesFiniteColimits H']
  (Γ : A ⥤ CochainComplex B ℤ) [Γ.Additive]

/-- A square of a totalisation corresponds to the one it induces, at the induced functor. -/
theorem corresponds_ofTotalisation (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (@HomologicalComplex₂.totalisation A _ _ B _ _ _ Γ
        (Functor.preservesZeroMorphisms_of_additive Γ) ⋙ DerivedCategory.Q)) (hl) (hr)
    (d : H.mapHomologicalComplex (up ℤ) ⋙ HomologicalComplex₂.totalisation Γ ≅
      HomologicalComplex₂.totalisation Γ ⋙ H'.mapHomologicalComplex (up ℤ)) :
    haveI := KernelShift.mapsQuasiIsos_of_isInvertedBy (HomologicalComplex₂.totalisation Γ) h
    Corresponds H.mapDerivedCategoryFactors H'.mapDerivedCategoryFactors
      (Induced.ofTotalisation Γ h hl hr).iso.hom d.hom
      (Iso.hom (X := H.mapDerivedCategory ⋙ HomologicalComplex₂.derivedTotalisation Γ h)
        (Y := HomologicalComplex₂.derivedTotalisation Γ h ⋙ H'.mapDerivedCategory)
        (Functor.isoWhiskerRight (CochainComplex.descendMapIso H).symm _ ≪≫
          (CochainComplex.descendComp _ (HomologicalComplex₂.totalisation Γ)).symm ≪≫
          CochainComplex.descendNatIso d ≪≫
          CochainComplex.descendComp (HomologicalComplex₂.totalisation Γ) _ ≪≫
          Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso H'))) := by
  have := KernelShift.mapsQuasiIsos_of_isInvertedBy (HomologicalComplex₂.totalisation Γ) h
  exact corresponds_descend (HomologicalComplex₂.totalisation Γ) H H' d

end Totalisation

section TotalTransport

open Functor

variable {A B C : Type*} [Category A] [Category B] [Category C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  (T : CochainComplex A ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex C ℤ)
  (E : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory C)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E]
  (G₁ : A ⥤ A) [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  (G₂ : B ⥤ B) [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (H : C ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (e : G₁.mapHomologicalComplex (up ℤ) ⋙ T ⋙
      (whiskeringLeft _ _ _).obj (G₂.mapHomologicalComplex (up ℤ)) ≅
    T ⋙ (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ)))
  (z : G₂.mapHomologicalComplex (up ℤ) ≅ 𝟭 (CochainComplex B ℤ))

/-- On classes of complexes an exchange in the first variable is induced by any equal one of total
complexes. -/
theorem derivedTransportLeftIso_app_of_eq
    {d : G₁.mapHomologicalComplex (up ℤ) ⋙ T ≅
      T ⋙ (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ))}
    (hd : d = Iso.trans (X := G₁.mapHomologicalComplex (up ℤ) ⋙ T)
      (isoWhiskerLeft (G₁.mapHomologicalComplex (up ℤ) ⋙ T)
        ((whiskeringLeft _ _ _).mapIso z)).symm e) (K : CochainComplex A ℤ)
    (L : CochainComplex B ℤ) :
    ((KernelShift.derivedTransportLeftIso T E G₁ G₂ H e z).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((whiskeringLeft₂CommIso G₁.mapDerivedCategoryFactors.symm
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
          (T ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) E)
        d H.mapDerivedCategoryFactors.symm).hom.app K).app L :=
  hd ▸ KernelShift.derivedTransportLeftIso_hom_app_app T E G₁ G₂ H e z K L

end TotalTransport

section Steps

variable {P₁ Q₁ : Type} [Preorder P₁] [Preorder Q₁] {X₁ : GradedRingDiagram P₁}
  {Y₁ : GradedRingDiagram Q₁}

/-- The twist of a pullback corresponds to that of the derived pullback. -/
theorem corresponds_pullback (φ : Map X₁ Y₁) (m : ℤ) :
    Corresponds (Y₁.twist m).mapDerivedCategoryFactors (X₁.twist m).mapDerivedCategoryFactors
      (pullbackInduced φ).iso.hom (twistTotalisationBarIso φ m).hom
      (derivedTwistPullbackIso φ m).hom :=
  corresponds_ofTotalisation (Y₁.twist m) (X₁.twist m) _
    (Linear.RightModule.isInvertedBy_totalisation_bar _) _ _ (twistTotalisationBarIso φ m)

/-- On classes of complexes the derived twist of the external product is that of total complexes. -/
theorem externalTwistLeft_hom_app_app (Z : GradedRingDiagram P₁) (m : ℤ)
    (K L : CochainComplex Z.Modules ℤ) :
    ((KernelShift.externalTwistLeftIso Z Z m).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((Functor.whiskeringLeft₂CommIso (Z.twist m).mapDerivedCategoryFactors.symm
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso Z.Modules (up ℤ))
          (HomologicalComplex.quasiIso Z.Modules (up ℤ))
          (externalTotal Z Z ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
          (derivedExternalProduct Z Z))
        (externalTotalTwistLeft (Z := Z) m)
        ((Z.prod Z).twist m).mapDerivedCategoryFactors.symm).hom.app K).app L :=
  derivedTransportLeftIso_app_of_eq (externalTotal Z Z) (derivedExternalProduct Z Z)
    (Z.twist m) (Z.twist 0) ((Z.prod Z).twist m) (externalTotalTwistIso Z Z (add_zero m))
    (NatIso.mapHomologicalComplex (twistZeroFunctorIso (X := Z)) (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso Z.Modules (up ℤ))
    (d := externalTotalTwistLeft (Z := Z) m) rfl K L

/-- The twist of the external product with a fixed complex corresponds to the derived one. -/
theorem corresponds_external (Z : GradedRingDiagram P₁) (a : CochainComplex Z.Modules ℤ) (m : ℤ) :
    Corresponds (Z.twist m).mapDerivedCategoryFactors ((Z.prod Z).twist m).mapDerivedCategoryFactors
      (derivedExternalProductFlipIso Z a).hom
      (atSecond (externalTotalTwistLeft (Z := Z) m).hom a)
      (((flipFunctor _ _ _).map (KernelShift.externalTwistLeftIso Z Z m).hom).app
        (DerivedCategory.Q.obj a)) :=
  corresponds_bifunctor (Z.twist m).mapDerivedCategoryFactors
      ((Z.prod Z).twist m).mapDerivedCategoryFactors
      (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso Z.Modules (up ℤ))
        (HomologicalComplex.quasiIso Z.Modules (up ℤ))
        (externalTotal Z Z ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
        (derivedExternalProduct Z Z))
      (externalTotalTwistLeft (Z := Z) m) (KernelShift.externalTwistLeftIso Z Z m) _
      (fun _ => externalTwistLeft_hom_app_app Z m _ _) _ fun _ => rfl

/-- The induced external product is compared with the external product at a fixed complex. -/
theorem externalInduced_comp (Z : GradedRingDiagram P₁) (a : CochainComplex Z.Modules ℤ)
    (x : CochainComplex Z.Modules ℤ) :
    (externalInduced Z a).iso.hom.app x ≫ DerivedCategory.Q.map ((externalRightIso a).hom.app x) =
      (derivedExternalProductFlipIso Z a).hom.app x := by
  refine (Category.assoc _ _ _).trans ?_
  exact inv_comp_comp (f := (externalIso Z _).app (DerivedCategory.Q.obj x))
    (k := (derivedExternalProductFlipIso Z _).app x) (externalIso_hom_app _ x)

/-- The twist of a derived tensor product is that of its two steps. -/
theorem tensorTwist_hom_app (Z : GradedRingDiagram P₁) (m : ℤ) (x y : DerivedCategory Z.Modules) :
    ((derivedTensorTwistLeftIso Z m).hom.app x).app y =
      (derivedPullback (Map.diagonal Z)).map
          (((KernelShift.externalTwistLeftIso Z Z m).hom.app x).app y) ≫
        (derivedTwistPullbackIso (Map.diagonal Z) m).hom.app
          (((derivedExternalProduct Z Z).obj x).obj y) := by
  simp [derivedTensorTwistLeftIso, derivedTensorTwistIso, KernelShift.externalTwistLeftIso,
    derivedTensor]

end Steps

end KernelCalculus.KhovanovStudies.KernelCut

end
