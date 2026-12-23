import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.Models.EnvelopingVecQ

namespace EnvelopingVecQDual

open CategoryTheory MonoidalCategory EnvelopingVecQ
open scoped EnvelopingVecQ

noncomputable section

section Dual

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- For a monoid whose unit is invertible, the transposed action (7.58) on `A∗` is
`A∗ ◁ η⁻¹ ≫ ρ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, formula (7.58), pdf p. 190.
-/
theorem dualRightAction_mul_of_isIso {A : C} [MonObj A] [HasRightDual A]
    [IsIso (MonObj.one : 𝟙_ C ⟶ A)] :
    dualRightAction (MonObj.mul : A ⊗ A ⟶ A) =
      (Aᘁ : C) ◁ inv (MonObj.one : 𝟙_ C ⟶ A) ≫ (ρ_ (Aᘁ : C)).hom := by
  set g := inv (MonObj.one : 𝟙_ C ⟶ A)
  have hmul : (MonObj.mul : A ⊗ A ⟶ A) = g ▷ A ≫ (λ_ A).hom := by
    rw [← MonObj.one_mul A, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have h1 : (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) =
      ((Aᘁ : C) ◁ g ≫ (ρ_ (Aᘁ : C)).hom) ▷ A ≫ ε_ A (Aᘁ : C) := by
    rw [hmul]
    monoidal
  rw [dualRightAction, h1]
  generalize ((Aᘁ : C) ◁ g ≫ (ρ_ (Aᘁ : C)).hom) = h
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc,
    reassoc_of% (ExactPairing.coevaluation_evaluation A (Aᘁ : C))]
  simp

end Dual

/-- `- ⊗ 1 ≅ id` on `Vec_ℚ` acting on itself.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12 (`A = Hom(1, 1)`),
pdf p. 166.
-/
def actionRightUnitIso : MonoidalLeftAction.actionRight V (𝟙_ V) ≅ 𝟭 V :=
  NatIso.ofComponents (fun X => ρ_ X) (fun f => rightUnitor_naturality f)

/-- `- ⊗ 1` is full on `Vec_ℚ` acting on itself.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem actionRight_unit_full : (MonoidalLeftAction.actionRight V (𝟙_ V)).Full :=
  Functor.Full.of_iso actionRightUnitIso.symm

/-- `- ⊗ 1` is faithful on `Vec_ℚ` acting on itself.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem actionRight_unit_faithful : (MonoidalLeftAction.actionRight V (𝟙_ V)).Faithful :=
  Functor.Faithful.of_iso actionRightUnitIso.symm

attribute [local instance] actionRight_unit_full actionRight_unit_faithful

/-- The unit `1 ⟶ A` of the canonical algebra of `Vec_ℚ` is an isomorphism.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem isIso_one : IsIso (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) := by
  have key : ∀ {L : V ⥤ V} {R : V ⥤ V} (adj : L ⊣ R) [IsIso adj.unit] {X Y : V}
      (f : L.obj X ≅ Y), IsIso (adj.homEquiv X Y f.hom) := by
    intro L R adj _ X Y f
    rw [adj.homEquiv_unit]
    infer_instance
  exact key (MonoidalLeftAction.internalHomAdjunction V (𝟙_ V))
    (MonoidalLeftActionStruct.actionUnitIso (𝟙_ V))

attribute [local instance] isIso_one

/-- The canonical algebra of `Vec_ℚ` is one-dimensional.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem finrank_A : Module.finrank ℚ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) = 1 := by
  rw [← (FGModuleCat.isoToLinearEquiv
    (asIso (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))))).finrank_eq]
  exact Module.finrank_self ℚ

/-- The dual of the canonical algebra of `Vec_ℚ` is one-dimensional.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem finrank_dual : Module.finrank ℚ ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) = 1 := by
  rw [← finrank_A]
  exact Subspace.dual_finrank_eq

/-- The multiplication of the canonical algebra of `Vec_ℚ` is the inverse unit and a unitor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.9.12, pdf p. 166.
-/
theorem mul_eq : (MonObj.mul : ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⟶ _) =
    ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ◁ inv (MonObj.one : 𝟙_ V ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) ≫
      (ρ_ _).hom := by
  rw [← MonObj.mul_one ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)), ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An isomorphism `A∗ ≅ A` for the canonical algebra of `Vec_ℚ` (both one-dimensional).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.20, formula (7.66), pdf p. 195.
-/
def dualIso : ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) ≅ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) :=
  (LinearEquiv.ofFinrankEq _ _ (finrank_dual.trans finrank_A.symm)).toFGModuleCatIso

/-- `dualIso` is a map of right `A`-modules, `A∗` with the action (7.58).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.20, formula (7.66), pdf p. 195.
-/
theorem dualIso_hom_act :
    dualIso.hom ▷ _ ≫ MonObj.mul = dualRightAction MonObj.mul ≫ dualIso.hom := by
  rw [dualRightAction_mul_of_isIso, mul_eq, ← whisker_exchange_assoc, rightUnitor_naturality,
    Category.assoc]

/-- The inverse of `dualIso` is a map of right `A`-modules too.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.20, formula (7.66), pdf p. 195.
-/
theorem dualIso_inv_act :
    dualIso.inv ▷ _ ≫ dualRightAction MonObj.mul = MonObj.mul ≫ dualIso.inv := by
  rw [← cancel_mono dualIso.hom, Category.assoc, ← dualIso_hom_act, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- Over any envelope `E` of `Vec_ℚ` acting on `Vec_ℚ` itself with `1 ⊠ 1 ≅ 1`: `D = 1` is the
dual distinguished object, with `(1 ⊠ 1) ⊗ A ≅ 1 ⊗ A ≅ A ≅ A∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, formula (7.59), pdf p. 190.
-/
def dualDistinguishedObjectOf (E : EnvelopingCategory ℚ V V)
    (hE : E.IsNaturalAction)
    (e : (E.tensor.obj (𝟙_ V)).obj (𝟙_ V) ≅ 𝟙_ V) :
    E.DualDistinguishedObject hE where
  obj := 𝟙_ V
  iso := whiskerRightIso e _ ≪≫ λ_ _ ≪≫ dualIso.symm
  iso_hom_act := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
      Category.assoc, dualIso_inv_act, leftUnitor_whiskerRight, associator_naturality_left_assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]

/-- The action of `Vec_ℚ` on itself is the tensoring on the two sides. -/
theorem isNaturalAction : envelopingV.IsNaturalAction :=
  ⟨fun W => isRightExactLinear_tensorRight W, bimIso,
    fun X Y X' Y' W => by rw [envelopingV_μ]; exact bim_assoc X Y X' Y' W,
    fun W => by rw [envelopingV_ε]; exact bim_unit W⟩

/-- For `C = Vec_ℚ` with `C ⊠ Cᵐᵒᵖ = Vec_ℚ` (`envelopingV`) acting by
`(X ⊠ Y) ⊙ V ≅ (X ⊗ V) ⊗ Y`: the dual distinguished object is `D = 1`, with
`(1 ⊠ 1) ⊗ A ≅ 1 ⊗ A ≅ A ≅ A∗` a map of right `A`-modules (EGNO Example 7.18.11: `D` is given by
the distinguished grouplike element of `H = ℚ`, here trivial).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, formula (7.59), pdf p. 190;
Example 7.18.11, pdf p. 192.
-/
def dualDistinguishedObjectVec :
    envelopingV.DualDistinguishedObject isNaturalAction :=
  dualDistinguishedObjectOf envelopingV isNaturalAction (λ_ (𝟙_ V))

end

end EnvelopingVecQDual
