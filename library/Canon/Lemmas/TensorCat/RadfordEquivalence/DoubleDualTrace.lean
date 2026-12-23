/-
Traces that contain the double dual of a morphism `M ⟶ N ⊗ A`.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualSwap

/-!
# Traces and double duals

In a monoidal category with right duals, a morphism `c : M ⟶ N ⊗ A` and a morphism `q : Q ⟶ Aᘁ`
define a morphism `Mᘁᘁ ⊗ Q ⟶ Nᘁᘁ`: the second factor of `cᘁᘁ : Mᘁᘁ ⟶ Nᘁᘁ ⊗ Aᘁᘁ` is evaluated at `q`.
A trace that contains this morphism is a trace in which `c` is paired with `q`.

For an algebra `A` and an isomorphism `u : X ⊗ A ≅ Aᘁ` of right modules, the double dual of a
morphism `f : M ⊗ A ⟶ N ⊗ A` descends to a morphism `Mᘁᘁ ⊗ (X ⊗ A) ⟶ Nᘁᘁ ⊗ (X ⊗ A)`. The value of
this morphism under the form `X ⊗ A ⟶ 𝟙` that `u` gives is the morphism above for `q = u` and the
restriction `c : M ⟶ N ⊗ A` of `f` to the unit of `A`.

## Main results

* `CategoryTheory.MonoidalCategory.doubleDualContract`: the morphism `Mᘁᘁ ⊗ Q ⟶ Nᘁᘁ`.
* `CategoryTheory.MonoidalCategory.trace_comp_doubleDualContract`: a trace that contains it.
* `CategoryTheory.MonoidalCategory.conjugationDescend_comp_form`: the descended double dual.
* `CategoryTheory.MonoidalCategory.trace_eq_of_doubleDualContract_eq`: an equality of two traces
  for a morphism `L' ⊗ A ⟶ R' ⊗ A` to which a double dual descends.
-/

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The evaluation of the double dual of `N ⊗ A`, read as `Nᘁᘁ ⊗ Aᘁᘁ`, against `Aᘁ ⊗ Nᘁ`. -/
theorem doubleDualTensorIso_hom_evaluation (N A : C) :
    (((N ⊗ A)ᘁ : C)ᘁ : C) ◁ (rightDualTensorIso N A).inv ≫ ε_ ((N ⊗ A)ᘁ : C) _ =
      (doubleDualTensorIso N A).hom ▷ ((Aᘁ : C) ⊗ (Nᘁ : C)) ≫
        𝟙 _ ⊗≫ ((Nᘁ : C)ᘁ : C) ◁ (ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Nᘁ : C)) ⊗≫
          ε_ (Nᘁ : C) ((Nᘁ : C)ᘁ : C) := by
  rw [← rightDualTensorIso_inv_evaluation, doubleDualTensorIso_hom, comp_whiskerRight,
    Category.assoc, hom_inv_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

variable {M N A Q : C}

/-- The morphism `Mᘁᘁ ⊗ Q ⟶ Nᘁᘁ` that the double dual of `c : M ⟶ N ⊗ A` and `q : Q ⟶ Aᘁ`
define: the second factor of `cᘁᘁ : Mᘁᘁ ⟶ Nᘁᘁ ⊗ Aᘁᘁ` is evaluated at `q`. -/
noncomputable def doubleDualContract (c : M ⟶ N ⊗ A) (q : Q ⟶ (Aᘁ : C)) :
    ((Mᘁ : C)ᘁ : C) ⊗ Q ⟶ ((Nᘁ : C)ᘁ : C) :=
  ((cᘁ)ᘁ ≫ (doubleDualTensorIso N A).hom) ▷ Q ≫ (α_ _ _ _).hom ≫
    _ ◁ (_ ◁ q ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ≫ (ρ_ _).hom

/-- The evaluation of the morphism `Mᘁᘁ ⊗ Q ⟶ Nᘁᘁ` is that of `Mᘁᘁ` at the dual of `c`. -/
theorem doubleDualContract_evaluation (c : M ⟶ N ⊗ A) (q : Q ⟶ (Aᘁ : C)) :
    doubleDualContract c q ▷ (Nᘁ : C) ≫ ε_ (Nᘁ : C) ((Nᘁ : C)ᘁ : C) =
      (α_ _ _ _).hom ≫ ((Mᘁ : C)ᘁ : C) ◁ (q ▷ (Nᘁ : C) ≫ (rightDualTensorIso N A).inv ≫ cᘁ) ≫
        ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) := by
  have h : ((Mᘁ : C)ᘁ : C) ◁ cᘁ ≫ ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) =
      (cᘁ)ᘁ ▷ ((N ⊗ A)ᘁ : C) ≫ ε_ ((N ⊗ A)ᘁ : C) (((N ⊗ A)ᘁ : C)ᘁ : C) :=
    (rightAdjointMate_comp_evaluation _).symm
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, h, whisker_exchange_assoc, doubleDualTensorIso_hom_evaluation,
    ← comp_whiskerRight_assoc, whisker_exchange_assoc, doubleDualContract]
  monoidal

variable {K : C}

/-- The morphism `K ⟶ Mᘁ` that corresponds to `K ⊗ M ⟶ K ⊗ (N ⊗ A) ⟶ Q ⊗ A ⟶ 𝟙`. -/
theorem bendContract_evaluation (c : M ⟶ N ⊗ A) (q : Q ⟶ (Aᘁ : C)) (y : K ⊗ N ⟶ Q) :
    ((ρ_ K).inv ≫ K ◁ η_ N (Nᘁ : C) ≫ (α_ _ _ _).inv ≫ (y ≫ q) ▷ (Nᘁ : C) ≫
        (rightDualTensorIso N A).inv ≫ cᘁ) ▷ M ≫ ε_ M (Mᘁ : C) =
      K ◁ c ≫ (α_ _ _ _).inv ≫ (y ≫ q) ▷ A ≫ ε_ A (Aᘁ : C) := by
  generalize y ≫ q = y'
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_evaluation]
  have h1 := whisker_exchange (y' ▷ (Nᘁ : C)) c
  have h2 := whisker_exchange (K ◁ η_ N (Nᘁ : C)) c
  have h3 := whisker_exchange y' (ε_ N (Nᘁ : C))
  calc _ = (ρ_ K).inv ▷ M ≫ (K ◁ η_ N (Nᘁ : C)) ▷ M ⊗≫
        ((y' ▷ (Nᘁ : C)) ▷ M ≫ ((Aᘁ : C) ⊗ (Nᘁ : C)) ◁ c) ⊗≫
        (Aᘁ : C) ◁ (ε_ N (Nᘁ : C) ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by monoidal
    _ = (ρ_ K).inv ▷ M ≫ ((K ◁ η_ N (Nᘁ : C)) ▷ M ≫ (K ⊗ (N ⊗ (Nᘁ : C))) ◁ c) ⊗≫
        (y' ▷ ((Nᘁ : C) ⊗ N) ≫ (Aᘁ : C) ◁ ε_ N (Nᘁ : C)) ▷ A ⊗≫ ε_ A (Aᘁ : C) := by
        rw [← h1]; monoidal
    _ = K ◁ c ⊗≫ K ◁ (η_ N (Nᘁ : C) ▷ N ⊗≫ N ◁ ε_ N (Nᘁ : C)) ▷ A ⊗≫ y' ▷ A ⊗≫
        ε_ A (Aᘁ : C) := by
        rw [← h2, ← h3]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The trace of `t : N ⟶ Nᘁᘁ` followed by the endomorphism of `Nᘁᘁ` that `z : 𝟙 ⟶ Mᘁᘁ ⊗ K`,
`y : K ⊗ Nᘁᘁ ⟶ Q` and `doubleDualContract c q : Mᘁᘁ ⊗ Q ⟶ Nᘁᘁ` define is the evaluation of `z` at the
morphism `h : K ⟶ Mᘁ` in which `c` is paired with `q`. -/
theorem trace_comp_doubleDualContract (c : M ⟶ N ⊗ A) (q : Q ⟶ (Aᘁ : C))
    (t : N ⟶ ((Nᘁ : C)ᘁ : C)) (z : 𝟙_ C ⟶ ((Mᘁ : C)ᘁ : C) ⊗ K)
    (y : K ⊗ ((Nᘁ : C)ᘁ : C) ⟶ Q) (h : K ⟶ (Mᘁ : C))
    (hh : h ▷ M ≫ ε_ M (Mᘁ : C) =
      K ◁ c ≫ (α_ _ _ _).inv ≫ ((K ◁ t ≫ y) ≫ q) ▷ A ≫ ε_ A (Aᘁ : C)) :
    η_ N (Nᘁ : C) ≫ (t ≫ (λ_ _).inv ≫ z ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ y ≫
        doubleDualContract c q) ▷ (Nᘁ : C) ≫ ε_ (Nᘁ : C) ((Nᘁ : C)ᘁ : C) =
      z ≫ ((Mᘁ : C)ᘁ : C) ◁ h ≫ ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) := by
  have h' : h = (ρ_ K).inv ≫ K ◁ η_ N (Nᘁ : C) ≫ (α_ _ _ _).inv ≫
      ((K ◁ t ≫ y) ≫ q) ▷ (Nᘁ : C) ≫ (rightDualTensorIso N A).inv ≫ cᘁ :=
    eq_of_whiskerRight_evaluation (hh.trans (bendContract_evaluation c q (K ◁ t ≫ y)).symm)
  rw [h']
  simp only [comp_whiskerRight, Category.assoc]
  rw [doubleDualContract_evaluation]
  generalize q ▷ (Nᘁ : C) ≫ (rightDualTensorIso N A).inv ≫ cᘁ = p
  have h1 := whisker_exchange z (η_ N (Nᘁ : C))
  have h2 := whisker_exchange z t
  calc _ = 𝟙 _ ⊗≫ η_ N (Nᘁ : C) ⊗≫ (𝟙_ C ◁ t ≫ z ▷ ((Nᘁ : C)ᘁ : C)) ▷ (Nᘁ : C) ⊗≫
        ((Mᘁ : C)ᘁ : C) ◁ (y ▷ (Nᘁ : C) ≫ p) ⊗≫ ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ N (Nᘁ : C) ≫ z ▷ (N ⊗ (Nᘁ : C))) ⊗≫
        ((Mᘁ : C)ᘁ : C) ◁ ((K ◁ t ≫ y) ▷ (Nᘁ : C) ≫ p) ⊗≫
        ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) := by
        rw [h2]; monoidal
    _ = _ := by rw [h1]; monoidal

section Unit

variable [MonObj A]

/-- The dual of `M ⟶ M ⊗ A` by the unit of an algebra `A`, read on `Aᘁ ⊗ Mᘁ`, evaluates `Aᘁ` at
the unit. -/
theorem rightDualTensorIso_inv_comp_unit_mate :
    (rightDualTensorIso M A).inv ≫ ((ρ_ M).inv ≫ M ◁ (MonObj.one : 𝟙_ C ⟶ A))ᘁ =
      ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ ε_ A (Aᘁ : C)) ▷ (Mᘁ : C) ≫
        (λ_ _).hom := by
  apply eq_of_whiskerRight_evaluation
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation]
  have h := whisker_exchange (ε_ M (Mᘁ : C)) (MonObj.one : 𝟙_ C ⟶ A)
  have h' := whisker_exchange ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
    ε_ A (Aᘁ : C)) (ε_ M (Mᘁ : C))
  calc _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (((Mᘁ : C) ⊗ M) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
        ε_ M (Mᘁ : C) ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ ε_ M (Mᘁ : C) ≫ ((ρ_ (Aᘁ : C)).inv ≫
        (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ ε_ A (Aᘁ : C)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = _ := by rw [h']; monoidal

/-- The double dual of `M ⟶ M ⊗ A` by the unit of an algebra `A` is `Mᘁᘁ ⟶ Mᘁᘁ ⊗ Aᘁᘁ` by the double
dual of the unit. -/
theorem whiskerLeft_doubleDualOne :
    (ρ_ ((Mᘁ : C)ᘁ : C)).inv ≫ ((Mᘁ : C)ᘁ : C) ◁ doubleDualOne A ≫
        (doubleDualTensorIso M A).inv =
      (((ρ_ M).inv ≫ M ◁ (MonObj.one : 𝟙_ C ⟶ A))ᘁ)ᘁ := by
  apply eq_of_whiskerRight_evaluation
  rw [← cancel_epi (((Mᘁ : C)ᘁ : C) ◁ (rightDualTensorIso M A).inv), whisker_exchange_assoc,
    doubleDualTensorIso_hom_evaluation, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    rightDualTensorIso_inv_comp_unit_mate]
  have h := doubleDualOne_evaluation A
  calc _ = 𝟙 _ ⊗≫ ((Mᘁ : C)ᘁ : C) ◁ ((doubleDualOne A ▷ (Aᘁ : C) ≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ▷ (Mᘁ : C)) ⊗≫ ε_ (Mᘁ : C) ((Mᘁ : C)ᘁ : C) := by monoidal
    _ = _ := by rw [h]; monoidal

end Unit

section Descend

variable {X : C} [MonObj A] (u : X ⊗ A ≅ (Aᘁ : C))
  (hu : u.hom ▷ A ≫ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) =
    (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom)

/-- The form on `X ⊗ A` that an isomorphism `X ⊗ A ≅ Aᘁ` defines: the value at the unit. -/
def formOfDualIso : X ⊗ A ⟶ 𝟙_ C :=
  (ρ_ (X ⊗ A)).inv ≫ (X ⊗ A) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C)

include hu in
/-- An isomorphism `X ⊗ A ≅ Aᘁ` of right modules is the multiplication followed by its form. -/
theorem dualIso_evaluation :
    u.hom ▷ A ≫ ε_ A (Aᘁ : C) =
      (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ formOfDualIso u := by
  have h := dualIso_mul_evaluation u hu
  have h1 := whisker_exchange (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) (MonObj.one : 𝟙_ C ⟶ A)
  have h2 := whisker_exchange ((α_ X A A).inv ≫ u.hom ▷ A) (MonObj.one : 𝟙_ C ⟶ A)
  symm
  calc _ = 𝟙 _ ⊗≫ ((X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ 𝟙_ C ≫
        (X ⊗ A) ◁ (MonObj.one : 𝟙_ C ⟶ A)) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        simp only [formOfDualIso]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ (A ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C)) := by
        rw [← h1]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (A ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ ((α_ X A A).inv ≫ u.hom ▷ A) ▷ A) ⊗≫
        (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by
        rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ u.hom ▷ A ⊗≫ (Aᘁ : C) ◁ (A ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
        (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫ ε_ A (Aᘁ : C) := by
        rw [h2]; monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

include hu in
/-- The action of `X ⊗ A ⊗ Xᘁ` on `X ⊗ A` followed by the form is the pairing that `u` gives. -/
theorem conjugationAct_formOfDualIso :
    conjugationAct X A ≫ formOfDualIso u = dualIsoPairing u := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ formOfDualIso u) := by
        simp only [conjugationAct]; monoidal
    _ = _ := by rw [← dualIso_evaluation u hu, dualIsoPairing]

include hu in
/-- The morphism `Mᘁᘁ ⊗ (X ⊗ A) ⟶ Nᘁᘁ ⊗ (X ⊗ A)` to which the double dual of `f : M ⊗ A ⟶ N ⊗ A`
descends, followed by the form on `X ⊗ A`. -/
theorem conjugationDescend_comp_form (f : M ⊗ A ⟶ N ⊗ A) :
    conjugationDescend X A (((Mᘁ : C)ᘁ : C) ◁ (doubleDualIsoOfDualIso u).inv ≫
        (doubleDualTensorIso M A).inv ≫ (fᘁ)ᘁ ≫ (doubleDualTensorIso N A).hom ≫
        ((Nᘁ : C)ᘁ : C) ◁ (doubleDualIsoOfDualIso u).hom) ≫
        ((Nᘁ : C)ᘁ : C) ◁ formOfDualIso u ≫ (ρ_ _).hom =
      doubleDualContract ((ρ_ M).inv ≫ M ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ f) u.hom := by
  have h1 := conjugationOne_doubleDualIsoOfDualIso_inv u hu
  have h2 := whiskerLeft_doubleDualOne (M := M) (A := A)
  have h3 : (doubleDualIsoOfDualIso u).hom ▷ (X ⊗ A) ≫ conjugationAct X A ≫ formOfDualIso u =
      ((Aᘁ : C)ᘁ : C) ◁ u.hom ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
    rw [conjugationAct_formOfDualIso u hu, dualIsoPairing,
      ← doubleDualIsoOfDualIso_inv_pairing u, ← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  have h4 : (ρ_ ((Mᘁ : C)ᘁ : C)).inv ≫
      ((Mᘁ : C)ᘁ : C) ◁ ExactPairing.conjugationOne X (Xᘁ : C) A ≫
      ((Mᘁ : C)ᘁ : C) ◁ (doubleDualIsoOfDualIso u).inv ≫ (doubleDualTensorIso M A).inv ≫ (fᘁ)ᘁ =
      (((ρ_ M).inv ≫ M ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ f)ᘁ)ᘁ := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1, ← Category.assoc ((ρ_ M).inv),
      comp_rightAdjointMate, comp_rightAdjointMate, ← h2]
    simp only [Category.assoc]
  rw [doubleDualContract, ← h4, ← h3, conjugationDescend, conjugationExtend]
  monoidal

end Descend

section Assembly

variable {L R L' R' K X A : C} [MonObj A] [ExactPairing L' K] (u : X ⊗ A ≅ (Aᘁ : C))
  (hu : u.hom ▷ A ≫ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) =
    (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom)

include hu in
/-- Let the double dual of a morphism with restriction `c : L ⟶ R ⊗ A` to the unit of `A` descend to
`ρ' : L' ⊗ A ⟶ R' ⊗ A`, through isomorphisms `a : L' ≅ Lᘁᘁ`, `b : Rᘁᘁ ≅ R'` and `j : A ≅ X ⊗ A`, and
let `y : K ⊗ R' ⟶ A` be the mate of the inverse of `ρ'`, for a dual `K` of `L'`. If `r : R ⟶ R'` and
`l : L ⟶ L'` correspond to each other through `c` and `y`, then the trace of `r` followed by the
inverse of `b` is the trace of `a` and the mate `h : K ⟶ Lᘁ` of `l`. -/
theorem trace_eq_of_doubleDualContract_eq (c : L ⟶ R ⊗ A) (ρ' : L' ⊗ A ⟶ R' ⊗ A)
    (y : K ⊗ R' ⟶ A) (r : R ⟶ R') (l : L ⟶ L') (j : A ≅ X ⊗ A)
    (hj : j.hom ▷ A ≫ (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) = MonObj.mul ≫ j.hom)
    (a : L' ≅ ((Lᘁ : C)ᘁ : C)) (b : ((Rᘁ : C)ᘁ : C) ≅ R')
    (h₁ : doubleDualContract c u.hom = a.inv ▷ (X ⊗ A) ≫ L' ◁ j.inv ≫ ρ' ≫
      R' ◁ (j.hom ≫ formOfDualIso u) ≫ (ρ_ R').hom ≫ b.inv)
    (h₂ : (λ_ R').inv ≫ η_ L' K ▷ R' ≫ (α_ L' K R').hom ≫ L' ◁ y ≫ ρ' =
      (ρ_ R').inv ≫ R' ◁ (MonObj.one : 𝟙_ C ⟶ A))
    (h₃ : K ◁ c ≫ (α_ K R A).inv ≫ (K ◁ r ≫ y) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A) =
      K ◁ l ≫ ε_ L' K ≫ (MonObj.one : 𝟙_ C ⟶ A))
    (h : K ⟶ (Lᘁ : C)) (hh : h ▷ L ≫ ε_ L (Lᘁ : C) = K ◁ l ≫ ε_ L' K ≫
      (MonObj.one : 𝟙_ C ⟶ A) ≫ j.hom ≫ formOfDualIso u) :
    η_ R (Rᘁ : C) ≫ (r ≫ (ρ_ R').inv ≫ R' ◁ ((MonObj.one : 𝟙_ C ⟶ A) ≫ j.hom ≫
        formOfDualIso u) ≫ (ρ_ R').hom ≫ b.inv) ▷ (Rᘁ : C) ≫ ε_ (Rᘁ : C) ((Rᘁ : C)ᘁ : C) =
      η_ L' K ≫ a.hom ▷ K ≫ ((Lᘁ : C)ᘁ : C) ◁ h ≫ ε_ (Lᘁ : C) ((Lᘁ : C)ᘁ : C) := by
  have e₁ : h ▷ L ≫ ε_ L (Lᘁ : C) = K ◁ c ≫ (α_ _ _ _).inv ≫
      ((K ◁ (r ≫ b.inv) ≫ K ◁ b.hom ≫ y ≫ j.hom) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C) := by
    have e : (K ◁ (r ≫ b.inv) ≫ K ◁ b.hom ≫ y ≫ j.hom) ≫ u.hom =
        (K ◁ r ≫ y) ≫ j.hom ≫ u.hom := by simp
    have e' : ((K ◁ r ≫ y) ≫ j.hom ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C) =
        (K ◁ r ≫ y) ▷ A ≫ j.hom ▷ A ≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
      simp only [comp_whiskerRight, Category.assoc]
    rw [e, e', dualIso_evaluation u hu, reassoc_of% hj, reassoc_of% h₃, hh]
  have e₂ : (r ≫ b.inv) ≫ (λ_ _).inv ≫ (η_ L' K ≫ a.hom ▷ K) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (K ◁ b.hom ≫ y ≫ j.hom) ≫ doubleDualContract c u.hom =
      r ≫ (ρ_ R').inv ≫ R' ◁ ((MonObj.one : 𝟙_ C ⟶ A) ≫ j.hom ≫ formOfDualIso u) ≫
        (ρ_ R').hom ≫ b.inv := by
    have e : b.inv ≫ (λ_ _).inv ≫ (η_ L' K ≫ a.hom ▷ K) ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (K ◁ b.hom ≫ y ≫ j.hom) ≫ a.inv ▷ (X ⊗ A) ≫ L' ◁ j.inv =
        (λ_ R').inv ≫ η_ L' K ▷ R' ≫ (α_ L' K R').hom ≫ L' ◁ y := by
      have e₃ : b.inv ≫ (λ_ _).inv ≫ η_ L' K ▷ _ ≫ (α_ L' K _).hom ≫ L' ◁ K ◁ b.hom =
          (λ_ R').inv ≫ η_ L' K ▷ R' ≫ (α_ L' K R').hom := by
        rw [← associator_naturality_right, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
      rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
        associator_naturality_left_assoc, hom_inv_whiskerRight_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, MonoidalCategory.whiskerLeft_comp, reassoc_of% e₃]
    rw [h₁, Category.assoc, reassoc_of% e, reassoc_of% h₂,
      MonoidalCategory.whiskerLeft_comp _ (MonObj.one : 𝟙_ C ⟶ A), Category.assoc]
  rw [← e₂]
  exact (trace_comp_doubleDualContract c u.hom (r ≫ b.inv) (η_ L' K ≫ a.hom ▷ K)
    (K ◁ b.hom ≫ y ≫ j.hom) h e₁).trans (Category.assoc _ _ _)

end Assembly

end CategoryTheory.MonoidalCategory
