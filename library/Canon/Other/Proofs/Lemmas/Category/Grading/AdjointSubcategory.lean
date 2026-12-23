import Canon.Other.Proofs.Category.Fusion.Nilpotent
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SimpleDuals
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The adjoint subcategory and the universal grading

The simple objects of a tensor subcategory `S` form a group modulo the adjoint subcategory of
`S`, which grades `S` faithfully with the adjoint subcategory as trivial component. So a category
is nilpotent exactly when it has a series of faithful gradings starting from the trivial category.
-/

universe g v u

open CategoryTheory MonoidalCategory Limits

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [IsSemisimpleCategory C]

/-- The dual of a simple object has the inverse degree. -/
theorem Grading.component_simple_rightDual {G : Type g} [Group G] (Γ : Grading C G) (X : C)
    [Simple X] : Γ.component (Γ.degree (SimpleClass.mk X))⁻¹ Xᘁ := by
  intro W _ f hf
  have hne : f ▷ X ≫ ε_ X Xᘁ ≠ 0 := fun e => hf <| by
    have h := (tensorRightHomEquiv W X Xᘁ (𝟙_ C)).symm.injective
      (a₁ := f ≫ (λ_ Xᘁ).inv) (a₂ := 0) ?_
    · simpa using congrArg (· ≫ (λ_ Xᘁ).hom) h
    · simpa [tensorRightHomEquiv, unitors_equal, unitors_inv_equal] using e
  obtain ⟨U, _, r, hr⟩ := exists_simple_retract_of_comp_ne_zero hne
  have := epi_of_nonzero_to_simple hr
  obtain ⟨t, ht⟩ := exists_section_of_simple ((f ▷ X ≫ ε_ X Xᘁ) ≫ r.r)
  have h := Γ.degree_tensor W X U t fun e => id_nonzero U (by rw [← ht, e, zero_comp])
  rw [Γ.degree_eq_of_component r Γ.component_one_unit] at h
  exact eq_inv_of_mul_eq_one_left h.symm

namespace TensorSubcategory

omit [IsSemisimpleCategory C] in
/-- The product of a simple object with its dual lies in the adjoint subcategory. -/
theorem adjoint_tensor_rightDual (S : TensorSubcategory C) (X : C) [Simple X] (hX : S.prop X) :
    S.adjoint.prop (X ⊗ Xᘁ) :=
  fun _ h => h X hX

omit [IsSemisimpleCategory C] in
/-- The adjoint subcategory is the least one containing these products. -/
theorem adjoint_le {S T : TensorSubcategory C}
    (h : ∀ (X : C) [Simple X], S.prop X → T.prop (X ⊗ Xᘁ)) : S.adjoint ≤ T :=
  le_def.2 fun _ hA => hA T h

omit [IsSemisimpleCategory C] in
/-- The adjoint subcategory lies in the subcategory. -/
theorem adjoint_le_self (S : TensorSubcategory C) : S.adjoint ≤ S :=
  adjoint_le fun _ _ hX => S.prop_tensor _ _ hX (S.prop_rightDual _ hX)

omit [IsSemisimpleCategory C] in
/-- A smaller subcategory has a smaller adjoint subcategory. -/
theorem adjoint_mono {S S' : TensorSubcategory C} (h : S ≤ S') : S.adjoint ≤ S'.adjoint :=
  adjoint_le fun X _ hX => S'.adjoint_tensor_rightDual X (le_def.1 h X hX)

/-- An object all whose simple constituents lie in a tensor subcategory lies in it. -/
theorem prop_of_forall_simple (T : TensorSubcategory C) {A : C}
    (h : ∀ (Z : C) [Simple Z], Nonempty (Retract Z A) → T.prop Z) : T.prop A := by
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨n, Z, p, s, hZ, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject A).exists_total
  refine T.prop.prop_of_retract (⟨biproduct.lift p, biproduct.desc s, by
    rw [biproduct.lift_desc, htot]⟩ : Retract A (⨁ Z)) ?_
  exact T.prop.prop_of_isLimit (biproduct.isLimit Z) fun j =>
    @h _ (hZ j.as) ⟨⟨s j.as, p j.as, hsp j.as⟩⟩

/-- If the products of the simple constituents of `A` with the duals of its simple constituents
lie in a tensor subcategory, so does `A ⊗ Aᘁ`. -/
theorem prop_tensor_rightDual_of_simple (T : TensorSubcategory C) {A : C}
    (h : ∀ (P Q : C) [Simple P] [Simple Q], Nonempty (Retract P A) → Nonempty (Retract Q A) →
      T.prop (P ⊗ Qᘁ)) :
    T.prop (A ⊗ Aᘁ) := by
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨n, Z, p, s, hZ, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject A).exists_total
  let π : ∀ ij : Fin n × Fin n, A ⊗ (Aᘁ : C) ⟶ Z ij.1 ⊗ ((Z ij.2)ᘁ : C) :=
    fun ij => p ij.1 ⊗ₘ (s ij.2)ᘁ
  let ι : ∀ ij : Fin n × Fin n, Z ij.1 ⊗ ((Z ij.2)ᘁ : C) ⟶ A ⊗ (Aᘁ : C) :=
    fun ij => s ij.1 ⊗ₘ (p ij.2)ᘁ
  have hdual : ∑ j, (s j)ᘁ ≫ (p j)ᘁ = 𝟙 (Aᘁ : C) := by
    simp only [← comp_rightAdjointMate]
    rw [← rightAdjointMate_id, ← htot]
    simp [rightAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp,
      Preadditive.comp_sum]
  refine T.prop.prop_of_retract (⟨biproduct.lift π, biproduct.desc ι, by
    rw [biproduct.lift_desc, Fintype.sum_prod_type]
    simp only [π, ι, tensorHom_comp_tensorHom]
    simp only [← tensor_sum, hdual, ← sum_tensor, htot, id_tensorHom_id]⟩ :
      Retract (A ⊗ (Aᘁ : C)) (⨁ fun ij : Fin n × Fin n => Z ij.1 ⊗ ((Z ij.2)ᘁ : C))) ?_
  exact T.prop.prop_of_isLimit (biproduct.isLimit _) fun j =>
    @h _ _ (hZ j.as.1) (hZ j.as.2) ⟨⟨s _, p _, hsp _⟩⟩ ⟨⟨s _, p _, hsp _⟩⟩

variable [Simple (𝟙_ C)] (S : TensorSubcategory C)

/-- Conjugation by a simple object of `S` preserves the adjoint subcategory of `S`. -/
theorem adjoint_conj (X : C) [Simple X] (hX : S.prop X) {A : C} (hA : S.adjoint.prop A) :
    S.adjoint.prop (X ⊗ A ⊗ Xᘁ) := by
  let P : ObjectProperty C := fun A =>
    ∀ (Y : C) [Simple Y], S.prop Y → S.adjoint.prop (Y ⊗ A ⊗ Yᘁ)
  have : P.IsStableUnderRetracts :=
    ⟨fun r hB Y _ hY => S.adjoint.prop.prop_of_retract
      ((r.map (tensorRight (Yᘁ : C))).map (tensorLeft Y)) (hB Y hY)⟩
  have : P.IsClosedUnderFiniteProducts := ⟨fun _ _ => ⟨fun M ⟨p⟩ Y _ hY => by
    refine S.adjoint.prop_of_forall_simple fun Z _ ⟨r⟩ => ?_
    let E : C ⥤ C := tensorRight (Yᘁ : C) ⋙ tensorLeft Y
    have : E.IsRightAdjoint := ((tensorLeftAdjunction Y (Yᘁ : C)).comp
      (tensorRightAdjunction (ᘁ(Yᘁ : C)) (Yᘁ : C))).isRightAdjoint
    exact S.adjoint.prop.prop_of_retract r (S.adjoint.prop.prop_of_isLimit
      (isLimitOfPreserves E p.isLimit) fun j => p.prop_diag_obj j Y hY)⟩⟩
  have : P.IsMonoidal :=
    { prop_unit := fun Y _ hY =>
        S.adjoint.prop.prop_of_iso (whiskerLeftIso Y (λ_ _).symm) (S.adjoint_tensor_rightDual Y hY)
      prop_tensor := fun A B hA hB Y _ hY => by
        obtain ⟨r⟩ := SimpleDuals.nonempty_retract_unit' Y
        let ρ : Retract (Y ⊗ (A ⊗ B) ⊗ (Yᘁ : C))
            (Y ⊗ (A ⊗ ((Yᘁ : C) ⊗ Y) ⊗ B) ⊗ (Yᘁ : C)) :=
          (((Retract.ofIso (whiskerLeftIso A (λ_ B).symm)).trans
            ((r.map (tensorRight B)).map (tensorLeft A))).map
              (tensorRight (Yᘁ : C))).map (tensorLeft Y)
        refine S.adjoint.prop.prop_of_retract ρ (S.adjoint.prop.prop_of_iso ?_
          (S.adjoint.prop_tensor _ _ (hA Y hY) (hB Y hY)))
        exact α_ _ _ _ ≪≫ whiskerLeftIso Y (α_ _ _ _ ≪≫
          whiskerLeftIso A ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) }
  let T : TensorSubcategory C := TensorSubcategory.ofRetracts P
    (fun A hA Y _ hY => by
      obtain ⟨e⟩ := SimpleDuals.nonempty_doubleDual_iso Y
      refine S.adjoint.prop.prop_of_iso ?_ (S.adjoint.prop_rightDual _ (hA Y hY))
      exact SimpleDuals.tensorIso _ _ ≪≫ whiskerRightIso (SimpleDuals.tensorIso _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerRightIso e _)
    (fun A hA Y _ hY => by
      obtain ⟨e⟩ := SimpleDuals.nonempty_leftDual_iso Y
      refine S.adjoint.prop.prop_of_iso ?_ (S.adjoint.prop_leftDual _ (hA Y hY))
      exact SimpleDuals.leftTensorIso _ _ ≪≫
        whiskerRightIso (SimpleDuals.leftTensorIso _ _) _ ≪≫ α_ _ _ _ ≪≫
        whiskerRightIso (SimpleDuals.leftDualRightDualIso Y) _ ≪≫
        whiskerLeftIso Y (whiskerLeftIso _ e.symm))
  refine le_def.1 (adjoint_le (T := T) fun W _ hW Y _ hY => ?_) A hA X hX
  refine S.adjoint.prop.prop_of_iso
    (whiskerLeftIso _ (SimpleDuals.tensorIso Y W) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso Y (α_ _ _ _).symm)
    (S.adjoint.prop_tensor_rightDual_of_simple fun P Q _ _ ⟨rP⟩ ⟨rQ⟩ => ?_)
  obtain ⟨rW⟩ := SimpleDuals.nonempty_retract_of_retract_tensor rQ
  have hQ : S.prop Q := S.prop.prop_of_retract rQ (S.prop_tensor _ _ hY hW)
  refine S.adjoint.prop.prop_of_retract
    ((rP.trans (rW.map (tensorLeft Y))).map (tensorRight (Qᘁ : C))) ?_
  exact S.adjoint.prop.prop_of_iso
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ Y (Yᘁ : C) Q) _)
    (S.adjoint.prop_tensor _ _ (S.adjoint_tensor_rightDual Y hY)
      (S.adjoint_tensor_rightDual Q hQ))

/-- A tensor product of a simple object of `S` with an object `M` such that `M ⊗ Mᘁ` lies in the
adjoint subcategory has the same property. -/
theorem adjoint_tensor_simple (X M : C) [Simple X] (hX : S.prop X)
    (hM : S.adjoint.prop (M ⊗ Mᘁ)) : S.adjoint.prop ((X ⊗ M) ⊗ (X ⊗ M)ᘁ) :=
  S.adjoint.prop.prop_of_iso (whiskerLeftIso X (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso (X ⊗ M) (SimpleDuals.tensorIso X M).symm) (S.adjoint_conj X hX hM)

omit [IsSemisimpleCategory C] [Simple (𝟙_ C)] in
/-- Two direct summands of an object with that property are congruent. -/
theorem adjoint_of_retracts {V W M : C} (hM : S.adjoint.prop (M ⊗ Mᘁ)) (v : Retract V M)
    (w : Retract W M) : S.adjoint.prop (W ⊗ Vᘁ) :=
  S.adjoint.prop.prop_of_retract ((w.map (tensorRight (Vᘁ : C))).trans
    ((SimpleDuals.retractRightDual v).map (tensorLeft M))) hM

/-- Congruence modulo the adjoint subcategory is symmetric. -/
theorem adjoint_symm {X Y : C} [Simple X] (h : S.adjoint.prop (Y ⊗ Xᘁ)) :
    S.adjoint.prop (X ⊗ Yᘁ) := by
  obtain ⟨e⟩ := SimpleDuals.nonempty_doubleDual_iso X
  exact S.adjoint.prop.prop_of_iso (SimpleDuals.tensorIso _ _ ≪≫ whiskerRightIso e _)
    (S.adjoint.prop_rightDual _ h)

/-- Congruence modulo the adjoint subcategory is transitive. -/
theorem adjoint_trans {X Y Z : C} [Simple Y] (h : S.adjoint.prop (Y ⊗ Xᘁ))
    (h' : S.adjoint.prop (Z ⊗ Yᘁ)) : S.adjoint.prop (Z ⊗ Xᘁ) := by
  obtain ⟨r⟩ := SimpleDuals.nonempty_retract_unit' Y
  exact S.adjoint.prop.prop_of_retract
    ((Retract.ofIso (whiskerLeftIso Z (λ_ (Xᘁ : C)).symm)).trans
      ((r.map (tensorRight (Xᘁ : C))).map (tensorLeft Z)))
    (S.adjoint.prop.prop_of_iso
      (α_ _ _ _ ≪≫ whiskerLeftIso Z (α_ _ _ _).symm) (S.adjoint.prop_tensor _ _ h' h))

/-- Products of congruent simple objects are congruent. -/
theorem adjoint_congr_mul {X X' Y Y' Z Z' : C} [Simple X] [Simple Y] [Simple X'] [Simple Y']
    (hX' : S.prop X')
    (hX : S.adjoint.prop (X' ⊗ Xᘁ)) (hY : S.adjoint.prop (Y' ⊗ Yᘁ))
    (z : Retract Z (X ⊗ Y)) (z' : Retract Z' (X' ⊗ Y')) : S.adjoint.prop (Z' ⊗ Zᘁ) := by
  refine S.adjoint.prop.prop_of_retract ((z'.map (tensorRight (Zᘁ : C))).trans
    (((SimpleDuals.retractRightDual z).trans (Retract.ofIso (SimpleDuals.tensorIso X Y))).map
      (tensorLeft (X' ⊗ Y')))) ?_
  obtain ⟨r⟩ := SimpleDuals.nonempty_retract_unit' X'
  let W : C := X' ⊗ (Y' ⊗ (Yᘁ : C))
  refine S.adjoint.prop.prop_of_retract
    (((Retract.ofIso (((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ X' Y' (Yᘁ : C)) _ ≪≫
      whiskerLeftIso W (λ_ (Xᘁ : C)).symm))).trans
      ((r.map (tensorRight (Xᘁ : C))).map (tensorLeft W)))) ?_
  exact S.adjoint.prop.prop_of_iso
    (α_ _ _ _ ≪≫ whiskerLeftIso X' (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso W (α_ _ _ _).symm)
    (S.adjoint.prop_tensor _ _ (S.adjoint_conj X' hX' hY) hX)

/-- The product of two simple objects has a simple direct summand. -/
theorem exists_retract_tensor (X Y : C) [Simple X] [Simple Y] :
    ∃ (Z : C) (_ : Simple Z), Nonempty (Retract Z (X ⊗ Y)) := by
  have hne : 𝟙 (X ⊗ Y) ≠ 0 := fun h => by
    obtain ⟨r⟩ := SimpleDuals.nonempty_retract_unit' X
    let r' : Retract (𝟙_ C ⊗ Y) (((Xᘁ : C) ⊗ X) ⊗ Y) := r.map (tensorRight Y)
    have h' : 𝟙 (((Xᘁ : C) ⊗ X) ⊗ Y) = 0 := by
      rw [← cancel_epi (α_ (Xᘁ : C) X Y).inv, ← cancel_mono (α_ (Xᘁ : C) X Y).hom]
      simp only [Category.comp_id, Iso.inv_hom_id, comp_zero, zero_comp]
      rw [← whiskerLeft_id, h, MonoidalPreadditive.whiskerLeft_zero]
    refine id_nonzero Y ?_
    have h'' : 𝟙 (𝟙_ C ⊗ Y) = 0 := by
      rw [← r'.retract, ← Category.comp_id r'.i, h', comp_zero, zero_comp]
    rw [← cancel_epi (λ_ Y).hom, Category.comp_id, ← Category.id_comp (λ_ Y).hom, h'', zero_comp]
    simp
  obtain ⟨Z, hZ, r, -⟩ := exists_simple_retract_comp_ne_zero hne
  exact ⟨Z, hZ, ⟨r⟩⟩

/-- A tensor subcategory has a faithful grading whose trivial component is its adjoint
subcategory: the universal grading. -/
theorem exists_grading_adjoint :
    ∃ (G : Type u) (_ : Group G) (Γ : Grading S.prop.FullSubcategory G),
      Γ.IsFaithful ∧ ∀ X, Γ.component 1 X ↔ S.adjoint.prop X.obj := by
  let K := {X : C // Simple X ∧ S.prop X}
  have hK : ∀ X : K, Simple X.1 := fun X => X.2.1
  let σ : Setoid K :=
    { r := fun X Y => S.adjoint.prop (Y.1 ⊗ X.1ᘁ)
      iseqv := ⟨fun X => have := hK X; S.adjoint_tensor_rightDual X.1 X.2.2,
        fun {X Y} h => have := hK X; S.adjoint_symm h,
        fun {X Y Z} h h' => have := hK Y; S.adjoint_trans h h'⟩ }
  have hex : ∀ X Y : K, ∃ Z : K, Nonempty (Retract Z.1 (X.1 ⊗ Y.1)) := fun X Y => by
    have := hK X
    have := hK Y
    obtain ⟨Z, hZ, ⟨r⟩⟩ := exists_retract_tensor X.1 Y.1
    exact ⟨⟨Z, hZ, S.prop.prop_of_retract r (S.prop_tensor _ _ X.2.2 Y.2.2)⟩, ⟨r⟩⟩
  choose m hm using hex
  let _ : Mul (Quotient σ) := ⟨Quotient.map₂ m fun X X' hX Y Y' hY => by
    have := hK X
    have := hK X'
    have := hK Y
    have := hK Y'
    exact S.adjoint_congr_mul X'.2.2 hX hY (hm X Y).some (hm X' Y').some⟩
  have mk_mul : ∀ X Y : K,
      (Quotient.mk σ X * Quotient.mk σ Y) = Quotient.mk σ (m X Y) := fun _ _ => rfl
  have mk_eq : ∀ {V W : K} {M : C}, S.adjoint.prop (M ⊗ Mᘁ) → Retract V.1 M → Retract W.1 M →
      Quotient.mk σ V = Quotient.mk σ W := fun hM v w =>
    Quotient.sound (S.adjoint_of_retracts hM v w)
  let one : K := ⟨𝟙_ C, inferInstance, S.prop_unit⟩
  have dual : ∀ X : K, Simple (X.1ᘁ : C) := fun X => have := hK X; SimpleDuals.simple_rightDual _
  let inv : K → K := fun X => ⟨X.1ᘁ, dual X, S.prop_rightDual _ X.2.2⟩
  let _ : One (Quotient σ) := ⟨Quotient.mk σ one⟩
  let _ : Inv (Quotient σ) := ⟨fun q => Quotient.mk σ (inv q.out)⟩
  have hself : ∀ X : K, S.adjoint.prop (X.1 ⊗ X.1ᘁ) := fun X =>
    have := hK X; S.adjoint_tensor_rightDual X.1 X.2.2
  have hpair : ∀ X Y : K, S.adjoint.prop ((X.1 ⊗ Y.1) ⊗ (X.1 ⊗ Y.1)ᘁ) := fun X Y =>
    have := hK X; S.adjoint_tensor_simple X.1 Y.1 X.2.2 (hself Y)
  let _ : Group (Quotient σ) := Group.ofLeftAxioms
    (fun a b c => by
      induction a using Quotient.inductionOn with | _ X => ?_
      induction b using Quotient.inductionOn with | _ Y => ?_
      induction c using Quotient.inductionOn with | _ Z => ?_
      have := hK X
      simp only [mk_mul]
      exact mk_eq (S.adjoint_tensor_simple X.1 (Y.1 ⊗ Z.1) X.2.2 (hpair Y Z))
        ((hm _ _).some.trans (((hm X Y).some.map (tensorRight Z.1)).trans
          (Retract.ofIso (α_ _ _ _))))
        ((hm _ _).some.trans ((hm Y Z).some.map (tensorLeft X.1))))
    (fun a => by
      induction a using Quotient.inductionOn with | _ X => ?_
      exact mk_eq (hself X) ((hm one X).some.trans (Retract.ofIso (λ_ X.1))) (Retract.refl _))
    (fun a => by
      conv_lhs => arg 2; rw [← Quotient.out_eq a]
      have := hK a.out
      exact mk_eq (hpair (inv a.out) a.out) (hm _ _).some
        (SimpleDuals.nonempty_retract_unit' a.out.1).some)
  have hobj : ∀ (W : S.prop.FullSubcategory), Simple W → Simple W.obj := fun W hW =>
    S.simple_iff.1 hW
  let cls : ∀ (W : S.prop.FullSubcategory), Simple W → Quotient σ := fun W hW =>
    Quotient.mk σ ⟨W.obj, hobj W hW, W.property⟩
  have hrep : ∀ (W : S.prop.FullSubcategory) (hW : Simple W),
      cls (@SimpleClass.mk _ _ _ W hW).rep inferInstance = cls W hW := fun W hW => by
    obtain ⟨e⟩ := SimpleClass.rep_mk W
    exact mk_eq (hself ⟨W.obj, hobj W hW, W.property⟩)
      (Retract.ofIso (S.prop.ι.mapIso e)) (Retract.refl _)
  let Γ : Grading S.prop.FullSubcategory (Quotient σ) :=
    { degree := fun s => cls s.rep inferInstance
      degree_tensor := fun X Y Z hX hY hZ f hf => by
        rw [hrep X hX, hrep Y hY, hrep Z hZ, mk_mul]
        have : Simple Z.obj := hobj Z hZ
        exact mk_eq (hpair ⟨X.obj, hobj X hX, X.property⟩ ⟨Y.obj, hobj Y hY, Y.property⟩)
          (SimpleDuals.nonempty_retract_of_ne_zero (f := f.hom)
            fun e => hf (ObjectProperty.hom_ext _ e)).some (hm _ _).some }
  have hdeg : ∀ (W : S.prop.FullSubcategory) [hW : Simple W],
      Γ.degree (SimpleClass.mk W) = 1 ↔ S.adjoint.prop W.obj := fun W hW => by
    show cls (SimpleClass.mk W).rep inferInstance = 1 ↔ _
    rw [hrep W hW, eq_comm]
    let e : W.obj ⊗ (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≅ W.obj :=
      whiskerLeftIso _ SimpleDuals.unitIso ≪≫ ρ_ _
    exact ⟨fun h => S.adjoint.prop.prop_of_iso e (Quotient.exact h),
      fun h => Quotient.sound (S.adjoint.prop.prop_of_iso e.symm h)⟩
  refine ⟨Quotient σ, inferInstance, Γ, fun q => ?_, fun X => ⟨fun h => ?_, fun h => ?_⟩⟩
  · induction q using Quotient.inductionOn with | _ X => ?_
    have hW : Simple (⟨X.1, X.2.2⟩ : S.prop.FullSubcategory) := S.simple_iff.2 (hK X)
    exact ⟨@SimpleClass.mk _ _ _ _ hW, hrep _ hW⟩
  · refine S.adjoint.prop_of_forall_simple fun Z hZ ⟨r⟩ => ?_
    let W : S.prop.FullSubcategory := ⟨Z, S.prop.prop_of_retract r X.property⟩
    have : Simple W := S.simple_iff.2 hZ
    exact (hdeg W).1 (h W (ObjectProperty.homMk r.i) fun e => id_nonzero Z (by
      rw [← r.retract, show r.i = 0 from congrArg InducedCategory.Hom.hom e, zero_comp]))
  · intro W _ f hf
    have hf' : f.hom ≠ 0 := fun e => hf (ObjectProperty.hom_ext _ e)
    have := hobj W inferInstance
    exact (hdeg W).2 (S.adjoint.prop.prop_of_retract
      (SimpleDuals.nonempty_retract_of_ne_zero hf').some h)

omit [Simple (𝟙_ C)] in
/-- The adjoint subcategory lies in the trivial component of every grading. -/
theorem adjoint_le_of_grading {G : Type g} [Group G] (Γ : Grading S.prop.FullSubcategory G)
    {T : TensorSubcategory C} (h : ∀ X, Γ.component 1 X → T.prop X.obj) : S.adjoint ≤ T :=
  adjoint_le fun X hX' hX => by
    let W : S.prop.FullSubcategory := ⟨X, hX⟩
    have hW : Simple W := S.simple_iff.2 hX'
    refine h (W ⊗ Wᘁ) ?_
    simpa using
      Γ.component_tensor ((Γ.component_simple_iff _ W).2 rfl) (Γ.component_simple_rightDual W)

end TensorSubcategory

omit [IsSemisimpleCategory C] in
/-- Every term of the upper central series contains the next. -/
theorem tensorUpperCentralSeries_antitone : Antitone (tensorUpperCentralSeries C) :=
  antitone_nat_of_succ_le fun _ => TensorSubcategory.adjoint_le_self _

/-- A tensor subcategory of a trivial one is trivial. -/
theorem isTrivialTensorCategory_of_le {S T : TensorSubcategory C} (h : T ≤ S)
    (hS : IsTrivialTensorCategory S.prop.FullSubcategory) :
    IsTrivialTensorCategory T.prop.FullSubcategory := by
  refine ⟨T.simple_iff.2 (show Simple (𝟙_ C) from S.simple_iff.1 hS.1), fun X hX => ?_⟩
  let Y : S.prop.FullSubcategory := ⟨X.obj, TensorSubcategory.le_def.1 h _ X.property⟩
  obtain ⟨e⟩ := hS.2 Y (S.simple_iff.2 (T.simple_iff.1 hX))
  exact ⟨T.prop.isoMk (S.prop.ι.mapIso e)⟩

/-- A category is nilpotent exactly when it has a sequence of tensor subcategories from the trivial
one to the whole category, each faithfully graded by a group with the previous one as trivial
component. -/
theorem isNilpotentTensorCategory_iff_hasGradingSeries :
    IsNilpotentTensorCategory C ↔ HasGradingSeries C fun _ _ => True := by
  constructor
  · rintro ⟨n, hn⟩
    have : Simple (𝟙_ C) := (tensorUpperCentralSeries C n).simple_iff.1 hn.1
    refine ⟨n, fun i => tensorUpperCentralSeries C (n - i), by simpa using hn, by
      simp [tensorUpperCentralSeries], fun i => ?_⟩
    have e : n - (i.castSucc : ℕ) = n - (i.succ : ℕ) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    dsimp only
    rw [e]
    obtain ⟨G, hG, Γ, hΓ, hc⟩ :=
      (tensorUpperCentralSeries C (n - i.succ)).exists_grading_adjoint
    exact ⟨TensorSubcategory.adjoint_le_self _, G, hG, trivial, Γ, hΓ, hc⟩
  · rintro ⟨n, S, h0, hn, hs⟩
    suffices key : ∀ i : Fin (n + 1), tensorUpperCentralSeries C (n - i) ≤ S i from
      ⟨n, isTrivialTensorCategory_of_le (by simpa using key 0) h0⟩
    intro i
    induction i using Fin.reverseInduction with
    | last => simp [tensorUpperCentralSeries, hn]
    | cast i ih =>
      obtain ⟨-, G, _, -, Γ, -, hc⟩ := hs i
      rw [show n - (i.castSucc : ℕ) = n - (i.succ : ℕ) + 1 by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega]
      exact (TensorSubcategory.adjoint_mono ih).trans
        ((S i.succ).adjoint_le_of_grading Γ fun X => (hc X).1)

/-- A cyclically nilpotent category is nilpotent. -/
theorem IsCyclicallyNilpotent.isNilpotentTensorCategory (h : IsCyclicallyNilpotent C) :
    IsNilpotentTensorCategory C := by
  obtain ⟨n, S, h0, hn, hs⟩ := h
  refine isNilpotentTensorCategory_iff_hasGradingSeries.2 ⟨n, S, h0, hn, fun i => ?_⟩
  obtain ⟨hle, G, hG, -, hΓ⟩ := hs i
  exact ⟨hle, G, hG, trivial, hΓ⟩

end Canon
