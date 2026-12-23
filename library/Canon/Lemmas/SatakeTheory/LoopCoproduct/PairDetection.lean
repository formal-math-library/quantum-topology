/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.LoopCoproduct.AnnihilatedProducts
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseDetection

/-!
# Classes on a product detected by external products, with a third factor

Let `Z₁ ⊆ Z₁'` and `Z₂ ⊆ Z₂'` be closed in smooth proper varieties `X₁` and `X₂`, and let modules on
`X₁` and `X₂` detect classes there. A class over `Z₁' × Z₂'` on `(X₁ × J) × X₂` that annihilates the
external products of the inverse images of the classes of these modules restricts to zero over
`Z₁ × Z₂`.

## Main definitions

* `SatakeTheory.middleLocus`: the part of `(X₁ × J) × X₂` over a product of closed subsets.

## Main results

* `SatakeTheory.isClassCup_inverseImageClass`
* `SatakeTheory.eq_zero_of_externalClass`
-/

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  TopologicalSpace DerivedCategory

noncomputable section

namespace SatakeTheory

/-- A product with an isomorphic factor is one with the factor. -/
theorem isIso_middle_lift {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X₁ X₂ J G : C}
    (g : G ⟶ X₂) [IsIso g] : IsIso (prod.lift (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g)
      (prod.fst ≫ prod.snd) : (X₁ ⨯ J) ⨯ G ⟶ (X₁ ⨯ X₂) ⨯ J) :=
  ⟨prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd ≫ inv g),
    by ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc],
    by ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]⟩

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod
  SheafOfModules.isGrothendieckAbelian preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback HasDerivedCategory.standard

section Annihilated

variable {k : Type u} [Field k] [CharZero k] {X Y X' Y' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth X'.hom] [Smooth Y'.hom] (f : X' ⟶ X) (g : Y' ⟶ Y)
  {F : X' ⨯ Y' ⟶ X ⨯ Y} (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)
  [Smooth f.left] [Smooth g.left] [Smooth F.left] [QuasiCompact X.hom] [QuasiCompact Y.hom]
  [IsSeparated X.hom] [IsSeparated Y.hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : isQuasicoherentDModule X A)
  (hB : isQuasicoherentDModule Y B)
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (X' ⨯ Y')))}
  {t : (singleFunctor _ 0).obj (structureModule (X' ⨯ Y')) ⟶ K} {a : ℤ}
  {w : ShiftedHom ((singleFunctor _ 0).obj (structureModule (X' ⨯ Y'))) K a}
  (hw : ∀ (p q : ℕ) (x : Ext.{u} (structureModule X) A p) (y : Ext.{u} (structureModule Y) B q),
    IsClassCup t w (externalClass rfl (inverseImageClass f x) (inverseImageClass g y)).hom 0 rfl)

include hf hg hA hB hw in
/-- A class that annihilates the external products of the inverse images of classes of two modules
annihilates the inverse images of all classes of their external product. -/
theorem isClassCup_inverseImageClass {n : ℕ}
    (u : Ext.{u} (structureModule (X ⨯ Y)) (((externalProduct X Y).obj A).obj B) n) :
    IsClassCup t w (inverseImageClass F u).hom 0 rfl := by
  have h₁ := (Category.assoc _ _ _).trans (map_structureProductIso f g hf hg)
  have h₂ := inv_comp_eq_of_bifunctor (externalProduct X' Y') (transferPullbackEvalIso f)
    (transferPullbackEvalIso g) h₁
  have : IsIso (((externalPullback f g hf hg).app A).app B) :=
    isIso_externalPullbackHom f g hf hg A B
  exact isClassCup_of_pairing (k := k) (externalProduct X Y) (externalProduct X' Y')
    (externalPullback f g hf hg) h₂ (bijective_product_externalProduct hA hB n).2 hw u

end Annihilated

section Detection

variable {k : Type u} [Field k]

/-- The projection from a product with a smooth scheme is smooth. -/
theorem smooth_fst_left {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] :
    Smooth (prod.fst : X ⨯ Y ⟶ X).left :=
  MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left X Y).flip ‹_›

/-- The projection of a product along its middle factor is smooth. -/
theorem smooth_prodMap_fst {X₁ X₂ J G : Over (Spec (CommRingCat.of k))} [Smooth J.hom] (g : G ⟶ X₂)
    [IsIso g] : Smooth (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g).left := by
  have := isIso_middle_lift (X₁ := X₁) (J := J) g
  have h : IsIso (prod.lift (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g) (prod.fst ≫ prod.snd)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (prod.lift _ _)))
  rw [← prod.lift_fst (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g) (prod.fst ≫ prod.snd), Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance smooth_fst_left

variable [CharZero k] {X₁ X₂ J G : Over (Spec (CommRingCat.of k))} [Smooth X₁.hom] [Smooth X₂.hom]
  [Smooth J.hom] [Smooth G.hom] [QuasiCompact J.hom] [IsSeparated J.hom]

/-- The projection of a product along its middle factor. -/
theorem isLerayHirsch_prodMap [QuasiCompact X₁.hom] [QuasiCompact X₂.hom] [IsSeparated X₁.hom]
    [IsSeparated X₂.hom] (g : G ⟶ X₂) [IsIso g]
    [Smooth (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g).left] :
    IsLerayHirsch (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g) := by
  have := isIso_middle_lift (X₁ := X₁) (J := J) g
  have h₁ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
  have h₂ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
  have : QuasiCompact (X₁ ⨯ X₂).hom :=
    ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) _ _ ‹_› ‹_›
  have : IsSeparated (X₁ ⨯ X₂).hom :=
    ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated.{u}) _ _ ‹_› ‹_›
  have := smooth_fst_left (X := X₁ ⨯ X₂) (Y := J)
  have : ∀ f, prod.lift (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g) (prod.fst ≫ prod.snd) ≫ prod.fst = f →
      ∀ [Smooth f.left], IsLerayHirsch f := by
    rintro _ rfl _
    have : IsIso (prod.lift (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g) (prod.fst ≫ prod.snd)).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (prod.lift _ _)))
    exact isLerayHirsch_fst.iso_comp _
  exact this _ (prod.lift_fst _ _)

/-- The part of the product over a product of closed subsets. -/
def middleLocus (g : G ⟶ X₂) (Z₁ : Closeds X₁.left) (Z₂ : Closeds X₂.left) :
    Closeds ((X₁ ⨯ J) ⨯ G).left :=
  Z₁.preimage (prod.fst ≫ prod.fst : (X₁ ⨯ J) ⨯ G ⟶ X₁).left.continuous ⊓
    Z₂.preimage (prod.snd ≫ g : (X₁ ⨯ J) ⨯ G ⟶ X₂).left.continuous

variable [IsAlgClosed k] [IsProper X₁.hom] [IsProper X₂.hom] (g : G ⟶ X₂) [IsIso g]
  [Smooth (prod.fst : X₁ ⨯ J ⟶ X₁).left] [Smooth g.left] {Z₁ Z₁' : Closeds X₁.left}
  {Z₂ Z₂' : Closeds X₂.left} (h₁ : Z₁ ≤ Z₁') (h₂ : Z₂ ≤ Z₂')
  {P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X₁))}
  {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X₂))}
  (hP : ∀ A, P A → IsHolonomicDModule A ∧ ∀ x, x ∉ Z₁' →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X₁) x).obj A))
  (hQ : ∀ B, Q B → IsHolonomicDModule B ∧ ∀ x, x ∉ Z₂' →
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X₂) x).obj B))
  (hPZ : ExtensionsFactor P Z₁ Z₁') (hQZ : ExtensionsFactor Q Z₂ Z₂')

include hP hQ hPZ hQZ h₁ h₂ in
/-- **Classes on a product detected by external products**: when the extensions by `O` with supports
in `Z₁` factor over `Z₁'` through the modules in `P`, and likewise for `Z₂` and `Q`, a class over
`Z₁' × Z₂'` that annihilates the external products of the classes of these modules restricts to zero
over `Z₁ × Z₂`. -/
theorem eq_zero_of_externalClass
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf ((X₁ ⨯ J) ⨯ G)))}
    {t' : (singleFunctor _ 0).obj (structureModule ((X₁ ⨯ J) ⨯ G)) ⟶ K'}
    {t : (singleFunctor _ 0).obj (structureModule ((X₁ ⨯ J) ⨯ G)) ⟶ K}
    (ht' : IsConstantComplex (middleLocus g Z₁' Z₂') t')
    (ht : IsConstantComplex (middleLocus g Z₁ Z₂) t) {r : K' ⟶ K} (hr : t' ≫ r = t) {a : ℤ}
    {w : ShiftedHom ((singleFunctor _ 0).obj (structureModule ((X₁ ⨯ J) ⨯ G))) K' a}
    (hw : ∀ A B, P A → Q B → ∀ (p q : ℕ) (x : Ext.{u} (structureModule X₁) A p)
      (y : Ext.{u} (structureModule X₂) B q), IsClassCup t' w (externalClass rfl
        (inverseImageClass (prod.fst : X₁ ⨯ J ⟶ X₁) x) (inverseImageClass g y)).hom 0 rfl) :
    w ≫ r⟦a⟧' = 0 := by
  have hq := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
  have hs := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
  have hp := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsProper.{u}
  have : IsProper (X₁ ⨯ X₂).hom :=
    ObjectProperty.prop_prod (MorphismProperty.overObj @IsProper.{u}) _ _ ‹_› ‹_›
  let R : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (X₁ ⨯ X₂))) := fun M =>
    ∃ A B, P A ∧ Q B ∧ M = ((externalProduct X₁ X₂).obj A).obj B
  have hR : ExtensionsFactor R _ _ := hPZ.externalProduct
    (fun A B hA hB => ⟨A, B, hA, hB, rfl⟩) Z₁.isClosed Z₂.isClosed hQZ
  have hpre : ∀ (W₁ : Closeds X₁.left) (W₂ : Closeds X₂.left),
      middleLocus g W₁ W₂ = Closeds.preimage ⟨(prod.fst : X₁ ⨯ X₂ ⟶ X₁).left ⁻¹' W₁ ∩
        (prod.snd : X₁ ⨯ X₂ ⟶ X₂).left ⁻¹' W₂,
          (W₁.isClosed.preimage (prod.fst : X₁ ⨯ X₂ ⟶ X₁).left.continuous).inter
            (W₂.isClosed.preimage (prod.snd : X₁ ⨯ X₂ ⟶ X₂).left.continuous)⟩
              (prod.map (prod.fst : X₁ ⨯ J ⟶ X₁) g).left.continuous := fun W₁ W₂ => by
    have e₁ := congrArg (fun f => f.left ⁻¹' (W₁ : Set X₁.left))
      (prod.map_fst (prod.fst : X₁ ⨯ J ⟶ X₁) g)
    have e₂ := congrArg (fun f => f.left ⁻¹' (W₂ : Set X₂.left))
      (prod.map_snd (prod.fst : X₁ ⨯ J ⟶ X₁) g)
    exact SetLike.coe_injective (congrArg₂ (· ∩ ·) e₁.symm e₂.symm)
  rw [hpre] at ht ht'
  have := smooth_prodMap_fst (X₁ := X₁) (J := J) g
  refine (isLerayHirsch_prodMap g).eq_zero_of_isClassCup _ _ ?_ (P := R) ?_ hR ?_ ?_ ?_ ht' ht hr ?_
  · exact Set.inter_subset_inter (Set.preimage_mono h₁) (Set.preimage_mono h₂)
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    exact isHolonomicDModule_externalProduct inferInstance (hP A hA).1 (hQ B hB).1
  · have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
    have hc : QuasiCompact G.hom := by
      rw [← Over.w g]
      infer_instance
    have hc' : IsSeparated G.hom := by
      rw [← Over.w g]
      infer_instance
    have h₃ : QuasiCompact (X₁ ⨯ J).hom :=
      ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) X₁ J
        (inferInstanceAs (QuasiCompact X₁.hom)) ‹_›
    have h₄ : IsSeparated (X₁ ⨯ J).hom :=
      ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated.{u}) X₁ J
        (inferInstanceAs (IsSeparated X₁.hom)) ‹_›
    exact ⟨inferInstance, ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated.{u}) _ _
      h₄ hc', ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) _ _ h₃ hc⟩
  · exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩ x hx
    exact isZero_stalkAb_externalProduct_apply A B ((not_and_or.1 hx).imp ((hP A hA).2 _)
      ((hQ B hB).2 _))
  · rintro _ ⟨A, B, hA, hB, rfl⟩ i u
    have key := fun n => isClassCup_inverseImageClass (n := n) (prod.fst : X₁ ⨯ J ⟶ X₁) g
      (F := prod.map prod.fst g) (prod.map_fst _ _).symm (prod.map_snd _ _).symm (hP A hA).1.1.1
        (hQ B hB).1.1.1 (hw A B hA hB)
    exact isClassCup_pullbackClass (modulePullback _) key i u

end Detection

end SatakeTheory

end
