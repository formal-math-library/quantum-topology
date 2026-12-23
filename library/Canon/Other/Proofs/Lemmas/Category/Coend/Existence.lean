import Canon.Other.Proofs.Lemmas.Category.Coend.Product
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseGenerator
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Existence of coend algebras

In a cocomplete category tensored cocontinuously, whose unit is compact and whose compact objects
form an essentially small class, the objects with right duals are compact, so a small family of
them meets every isomorphism class. The coend over this family is a quotient of the sum of its
pairs, and it is the coend algebra.

## Main statements

* `Canon.exists_rightDualFamily`: a small family of all objects with right duals.
* `Canon.nonempty_coendAlgebra`: the coend algebra exists.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A small family of objects with chosen right duals which meets every isomorphism class of
objects with right duals. -/
structure RightDualFamily (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The indices. -/
  J : Type v
  /-- The objects. -/
  obj : J → C
  /-- Their duals. -/
  dual : ∀ i, HasRightDual (obj i)
  exists_iso : ∀ (V : C) [HasRightDual V], ∃ i, Nonempty (V ≅ obj i)

instance (S : RightDualFamily C) (i : S.J) : HasRightDual (S.obj i) :=
  S.dual i

namespace CoendCowedge

/-- A component at one object gives the component at every isomorphic one. -/
theorem ι_eq_of_iso (c : CoendCowedge C) {V W : C} [HasRightDual V]
    [HasRightDual W] (e : V ≅ W) :
    c.ι V = (e.invᘁ ▷ V) ≫ (Wᘁ : C) ◁ e.hom ≫ c.ι W := by
  rw [c.dinatural e.hom, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id, id_whiskerRight, Category.id_comp]

end CoendCowedge

variable [HasColimitsOfSize.{v, v} C]

/-- A universal family on the pairs exists once a small family meets every isomorphism class of
objects with right duals. -/
theorem RightDualFamily.exists_isUniversal (S : RightDualFamily C) :
    ∃ c : CoendCowedge C, c.IsUniversal := by
  let p : S.J → C := fun i => (S.obj i)ᘁ ⊗ S.obj i
  let R : (Σ i j, S.obj i ⟶ S.obj j) → C := fun x => (S.obj x.2.1)ᘁ ⊗ S.obj x.1
  let a : ∐ R ⟶ ∐ p := Sigma.desc fun x => _ ◁ x.2.2 ≫ Sigma.ι p x.2.1
  let b : ∐ R ⟶ ∐ p := Sigma.desc fun x => x.2.2ᘁ ▷ _ ≫ Sigma.ι p x.1
  let q : ∐ p ⟶ coequalizer a b := coequalizer.π a b
  choose idx he using fun (V : C) (_ : HasRightDual V) => S.exists_iso V
  have hq (i j : S.J) (f : S.obj i ⟶ S.obj j) :
      _ ◁ f ≫ Sigma.ι p j ≫ q = fᘁ ▷ _ ≫ Sigma.ι p i ≫ q := by
    have := Sigma.ι R ⟨i, j, f⟩ ≫= coequalizer.condition a b
    simpa [a, b, Sigma.ι_desc_assoc] using this
  let c : CoendCowedge C :=
    { pt := coequalizer a b
      ι := fun V h => ((he V h).some.invᘁ ▷ V) ≫ _ ◁ (he V h).some.hom ≫
        Sigma.ι p (idx V h) ≫ q
      dinatural := fun {V W} hV hW f => by
        let eV := (he V hV).some
        let eW := (he W hW).some
        change _ ◁ f ≫ eW.invᘁ ▷ W ≫ _ ◁ eW.hom ≫ Sigma.ι p _ ≫ q =
          fᘁ ▷ V ≫ eV.invᘁ ▷ V ≫ _ ◁ eV.hom ≫ Sigma.ι p _ ≫ q
        have h := hq _ _ (eV.inv ≫ f ≫ eW.hom)
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
          show f ≫ eW.hom = eV.hom ≫ eV.inv ≫ f ≫ eW.hom by simp, whiskerLeft_comp_assoc, h,
          whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate,
          ← comp_whiskerRight_assoc (fᘁ), ← comp_rightAdjointMate, Category.assoc,
          Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  have hι (i : S.J) : c.ι (S.obj i) = Sigma.ι p i ≫ q := by
    let e := (he (S.obj i) (S.dual i)).some
    change e.invᘁ ▷ _ ≫ _ ◁ e.hom ≫ Sigma.ι p _ ≫ q = _
    rw [hq _ _ e.hom, ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, id_whiskerRight, Category.id_comp]
  refine ⟨c, fun d => ⟨coequalizer.desc (Sigma.desc fun i => d.ι (S.obj i)) ?_, ?_, ?_⟩⟩
  · exact Sigma.hom_ext _ _ fun x => by simp [a, b, d.dinatural]
  · intro V hV
    change (_ ≫ _ ≫ _ ≫ q) ≫ _ = _
    rw [CoendCowedge.ι_eq_of_iso d (he V hV).some]
    simp [q]
  · intro φ hφ
    refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun i => ?_)
    rw [coequalizer.π_desc, Sigma.ι_desc, ← hφ (S.obj i), hι, Category.assoc]

omit [HasColimitsOfSize.{v, v} C] in
/-- Tensoring cocontinuously in a locally finitely presentable category is a left adjoint. -/
theorem isLeftAdjoint_tensorLeft [IsLocallyFinitelyPresentable.{v} C] (X : C)
    [PreservesColimitsOfSize.{v, v} (tensorLeft X)] : (tensorLeft X).IsLeftAdjoint := by
  have : IsLocallyPresentable.{v} C := ⟨⟨Cardinal.aleph0, inferInstance, inferInstance⟩⟩
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, -⟩ := exists_dense_generator C
  exact isLeftAdjoint_of_isDense j (tensorLeft X)

variable [BraidedCategory C] [IsLocallyFinitelyPresentable.{v} C]
  [∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

omit [HasColimitsOfSize.{v, v} C] [IsLocallyFinitelyPresentable.{v} C] in
/-- Objects with right duals are compact when the unit is. -/
theorem isFinitelyPresentable_of_hasRightDual (hunit : IsFinitelyPresentable.{v} (𝟙_ C)) (V : C)
    [HasRightDual V] : IsFinitelyPresentable.{v} V := by
  have : PreservesColimitsOfSize.{v, v} (tensorRight (Vᘁ : C)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (Vᘁ : C))
  have : (tensorRight (Vᘁ : C)).IsCardinalAccessible Cardinal.aleph0.{v} :=
    ⟨fun J _ _ => inferInstance⟩
  have : IsFinitelyPresentable.{v} (𝟙_ C ⊗ V) :=
    (tensorRightAdjunction V (Vᘁ : C)).isCardinalPresentable_leftAdjoint_obj _ (𝟙_ C)
  exact isCardinalPresentable_of_iso (λ_ V) _

omit [HasColimitsOfSize.{v, v} C] in
/-- A small family meets every isomorphism class of objects with right duals. -/
theorem exists_rightDualFamily (hunit : IsFinitelyPresentable.{v} (𝟙_ C)) :
    Nonempty (RightDualFamily C) := by
  have : ObjectProperty.EssentiallySmall.{v}
      (fun V : C => Nonempty (HasRightDual V)) :=
    ObjectProperty.EssentiallySmall.of_le
      (Q := ObjectProperty.isFinitelyPresentable.{v} C) fun V ⟨_⟩ =>
        isFinitelyPresentable_of_hasRightDual hunit V
  obtain ⟨Q, _, hQ, hP⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{v}
    (fun V : C => Nonempty (HasRightDual V))
  refine ⟨{
    J := Shrink.{v} (Subtype Q)
    obj := fun i => ((equivShrink _).symm i).1
    dual := fun i => (hQ _ ((equivShrink _).symm i).2).some
    exists_iso := fun V h => ?_ }⟩
  obtain ⟨W, hW, ⟨e⟩⟩ := hP V ⟨h⟩
  exact ⟨equivShrink _ ⟨W, hW⟩, ⟨e ≪≫ eqToIso (by simp)⟩⟩

omit [HasColimitsOfSize.{v, v} C] in
/-- The coend algebra exists. -/
theorem nonempty_coendAlgebra (hunit : IsFinitelyPresentable.{v} (𝟙_ C)) :
    Nonempty (CoendAlgebra C) := by
  obtain ⟨S⟩ := exists_rightDualFamily hunit
  obtain ⟨c, hc⟩ := S.exists_isUniversal
  have := fun X : C => isLeftAdjoint_tensorLeft X
  exact hc.exists_coendAlgebra

end Canon

end
