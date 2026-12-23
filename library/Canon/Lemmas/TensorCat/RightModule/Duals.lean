/-
Duals of right modules over a commutative algebra that is its own dual.
-/
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of right modules

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved by
the tensor product, and let `μ ≫ e : A ⊗ A ⟶ 𝟙` be the evaluation of a duality of `A` with itself,
for some `e : A ⟶ 𝟙`.  If the product of its coevaluation is a non-zero multiple `d` of the unit of
`A`, then a right `A`-module `M` has a dual for the tensor product over `A` as soon as its
underlying object has a dual `Y` in `C` (Kirillov and Ostrik, Theorem 1.15):

* the algebra acts on `Y` by the transpose of its left action on `M`;
* the pairing `Y ⊗ M ⟶ A` is the transpose of `Y ⊗ M ⊗ A ⟶ Y ⊗ M ⟶ 𝟙`, the action followed by the
  evaluation of `C`; with `e` it is the evaluation of `C`;
* the copairing sends the unit of `A` to `d⁻¹` times the coevaluation of `C`.

One zigzag identity is a computation in `C`; the other one follows, because the pairing is
non-degenerate.

## Main definitions

* `Published5.RightMod.dual M Y`: the right module `Y`.
* `Published5.RightMod.exactPairingDual`: the duality of `M` and `dual M Y` over `A`.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat TensorCat.RightMod

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `W ⟶ Y` to a right dual `Y` of `X` that corresponds to `W ⊗ X ⟶ 𝟙`. -/
def toDual {W X Y : C} [ExactPairing X Y] (f : W ⊗ X ⟶ 𝟙_ C) : W ⟶ Y :=
  𝟙 _ ⊗≫ W ◁ η_ X Y ⊗≫ f ▷ Y ⊗≫ 𝟙 _

/-- Evaluating `toDual f` gives back `f`. -/
@[reassoc (attr := simp)]
theorem toDual_evaluation {W X Y : C} [ExactPairing X Y] (f : W ⊗ X ⟶ 𝟙_ C) :
    toDual f ▷ X ≫ ε_ X Y = f := by
  calc (𝟙 _ ⊗≫ W ◁ η_ X Y ⊗≫ f ▷ Y ⊗≫ 𝟙 _) ▷ X ≫ ε_ X Y
      = 𝟙 _ ⊗≫ W ◁ η_ X Y ▷ X ⊗≫ (f ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ f := by rw [← whisker_exchange]; monoidal
    _ = f := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A coevaluation and an evaluation that satisfy one zigzag identity form an exact pairing if the
evaluation detects the identity of the dual. -/
@[instance_reducible]
def exactPairingOfZigzag {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C)
    (h : c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv)
    (hY : ∀ g : Y ⟶ Y, g ▷ X ≫ e = e → g = 𝟙 Y) : ExactPairing X Y where
  coevaluation' := c
  evaluation' := e
  evaluation_coevaluation' := h
  coevaluation_evaluation' := by
    have hg : (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
      refine hY _ ?_
      calc _ = 𝟙 _ ⊗≫ Y ◁ c ▷ X ⊗≫ (e ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ Y ◁ (c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e) ⊗≫ e := by
          rw [← whisker_exchange]; monoidal
        _ = e := by rw [h]; monoidal
    rw [← cancel_epi (ρ_ Y).inv, Iso.inv_hom_id_assoc, ← cancel_mono (λ_ Y).hom]
    simpa only [Category.assoc, Iso.inv_hom_id] using hg

namespace RightMod

variable [BraidedCategory C] {A : C} [MonObj A]

section Dual

variable (M : RightMod A) (Y : C) [ExactPairing M.X Y]

/-- The right action on a dual `Y` of the underlying object of a right module `M`, the transpose of
the left action `A ⊗ M ⟶ M ⊗ A ⟶ M`. -/
def dualAct : Y ⊗ A ⟶ Y :=
  toDual ((α_ Y A M.X).hom ≫ Y ◁ ((β_ A M.X).hom ≫ M.act) ≫ ε_ M.X Y)

/-- The action on the dual is determined by the evaluation. -/
theorem dualAct_evaluation : dualAct M Y ▷ M.X ≫ ε_ M.X Y =
    (α_ Y A M.X).hom ≫ Y ◁ ((β_ A M.X).hom ≫ M.act) ≫ ε_ M.X Y :=
  toDual_evaluation _

/-- The unit of `A` acts trivially on the dual. -/
theorem dualAct_one : Y ◁ η[A] ≫ dualAct M Y = (ρ_ Y).hom := by
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := M.X) ?_
  rw [comp_whiskerRight, Category.assoc, dualAct_evaluation, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, lact_one]
  monoidal

variable [IsCommMonObj A]

/-- The action on the dual is associative. -/
theorem dualAct_mul :
    Y ◁ μ[A] ≫ dualAct M Y = (α_ Y A A).inv ≫ dualAct M Y ▷ A ≫ dualAct M Y := by
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := M.X) ?_
  simp only [comp_whiskerRight, Category.assoc, dualAct_evaluation]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, lact_mul,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, dualAct_evaluation]
  monoidal

/-- The dual of a right module. -/
def dual : RightMod A where
  X := Y
  act := dualAct M Y
  act_one := dualAct_one M Y
  act_mul := dualAct_mul M Y

/-! ### The evaluation -/

variable [ExactPairing A A]

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The pairing `Y ⊗ M ⟶ A` of a right module `M` with a dual `Y` in `C`, for an algebra `A` that is
its own dual. -/
def dualPairing : Y ⊗ M.X ⟶ A :=
  toDual ((α_ Y M.X A).hom ≫ Y ◁ M.act ≫ ε_ M.X Y)

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The pairing is determined by the evaluation of the duality of `A` with itself. -/
theorem dualPairing_evaluation :
    dualPairing M Y ▷ A ≫ ε_ A A = (α_ Y M.X A).hom ≫ Y ◁ M.act ≫ ε_ M.X Y :=
  toDual_evaluation _

/-- The pairing is balanced. -/
theorem dualAct_dualPairing : dualAct M Y ▷ M.X ≫ dualPairing M Y =
    (α_ Y A M.X).hom ≫ Y ◁ ((β_ A M.X).hom ≫ M.act) ≫ dualPairing M Y := by
  have h := lact_act M
  have hd := dualAct_evaluation M Y
  generalize (β_ A M.X).hom ≫ M.act = L at h hd ⊢
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) ?_
  simp only [comp_whiskerRight, Category.assoc, dualPairing_evaluation]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hd,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h]
  monoidal

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The pairing is a module map. -/
theorem whiskerLeft_act_dualPairing {e : A ⟶ 𝟙_ C} (he : ε_ A A = μ[A] ≫ e) :
    (α_ Y M.X A).hom ≫ Y ◁ M.act ≫ dualPairing M Y = dualPairing M Y ▷ A ≫ μ[A] := by
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) ?_
  have h1 : μ[A] ▷ A ≫ ε_ A A = (α_ A A A).hom ≫ A ◁ μ[A] ≫ ε_ A A := by
    rw [he, MonObj.mul_assoc_assoc]
  simp only [comp_whiskerRight, Category.assoc, dualPairing_evaluation]
  rw [h1, associator_naturality_left_assoc, ← whisker_exchange_assoc, dualPairing_evaluation,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    (Iso.inv_comp_eq (α_ M.X A A)).1 M.act_mul.symm]
  monoidal

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The counit of `A` turns the pairing into the evaluation of `C`. -/
theorem dualPairing_comp {e : A ⟶ 𝟙_ C} (he : ε_ A A = μ[A] ≫ e) :
    dualPairing M Y ≫ e = ε_ M.X Y := by
  have h : e = (ρ_ A).inv ≫ A ◁ η[A] ≫ ε_ A A := by
    rw [he, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  rw [h, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, dualPairing_evaluation,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, M.act_one]
  monoidal

omit [BraidedCategory C] [IsCommMonObj A] in
/-- Closing the pairing by the coevaluation of `C` is acting by the product of the copairing. -/
theorem coevaluation_dualPairing_act :
    η_ M.X Y ▷ M.X ≫ (α_ M.X Y M.X).hom ≫ M.X ◁ dualPairing M Y ≫ M.act =
      (λ_ M.X).hom ≫ (ρ_ M.X).inv ≫ M.X ◁ (η_ A A ≫ μ[A]) ≫ M.act := by
  rw [whiskerLeft_comp, Category.assoc, M.act_mul]
  simp only [dualPairing, toDual]
  calc _ = 𝟙 _ ⊗≫ (η_ M.X Y ▷ M.X ▷ 𝟙_ C ≫ ((M.X ⊗ Y) ⊗ M.X) ◁ η_ A A) ⊗≫
          M.X ◁ (Y ◁ M.act ≫ ε_ M.X Y) ▷ A ⊗≫ M.act := by monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ η_ A A ⊗≫ (η_ M.X Y ▷ (M.X ⊗ A) ≫ (M.X ⊗ Y) ◁ M.act) ▷ A ⊗≫
          M.X ◁ ε_ M.X Y ▷ A ⊗≫ M.act := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ η_ A A ⊗≫ M.act ▷ A ⊗≫ (η_ M.X Y ▷ M.X ⊗≫ M.X ◁ ε_ M.X Y) ▷ A ⊗≫
          M.act := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Dual

/-! ### The exact pairing over the algebra -/

section Pairing

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The module map `A ⟶ N` given by a morphism `𝟙 ⟶ N`. -/
noncomputable def ofUnit {N : RightMod A} (x : 𝟙_ C ⟶ N.X) : 𝟙_ (RightMod A) ⟶ N :=
  ⟨(λ_ A).inv ≫ x ▷ A ≫ N.act, by
    change μ[A] ≫ (λ_ A).inv ≫ x ▷ A ≫ N.act = ((λ_ A).inv ≫ x ▷ A ≫ N.act) ▷ A ≫ N.act
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      (Iso.inv_comp_eq (α_ N.X A A)).1 N.act_mul.symm, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc]
    monoidal⟩

/-- The module map `N ⊗_A M ⟶ A` given by a balanced pairing `N ⊗ M ⟶ A` that is a module map. -/
noncomputable def pairingDesc {N M : RightMod A} (f : N.X ⊗ M.X ⟶ A)
    (h : N.act ▷ M.X ≫ f = (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ f)
    (h' : (α_ N.X M.X A).hom ≫ N.X ◁ M.act ≫ f = f ▷ A ≫ μ[A]) : N ⊗ M ⟶ 𝟙_ (RightMod A) :=
  ⟨tensorDesc f h, by
    change (N ⊗ M).act ≫ tensorDesc f h = tensorDesc f h ▷ A ≫ μ[A]
    rw [← cancel_epi (tensorπ N M ▷ A), tensorπ_act_assoc, tensorπ_desc, h',
      ← comp_whiskerRight_assoc, tensorπ_desc]⟩

/-- The module map given by a balanced pairing, on the tensor product of the underlying objects. -/
@[reassoc (attr := simp)]
theorem tensorπ_pairingDesc {N M : RightMod A} (f : N.X ⊗ M.X ⟶ A)
    (h : N.act ▷ M.X ≫ f = (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ f)
    (h' : (α_ N.X M.X A).hom ≫ N.X ◁ M.act ≫ f = f ▷ A ≫ μ[A]) :
    tensorπ N M ≫ (pairingDesc f h h').1 = f :=
  tensorπ_desc f h

/-- The zigzag identity over `A` for a coevaluation and a balanced pairing in `C`. -/
theorem ofUnit_pairingDesc {N M : RightMod A} (c : 𝟙_ C ⟶ M.X ⊗ N.X) (f : N.X ⊗ M.X ⟶ A)
    (h : N.act ▷ M.X ≫ f = (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ f)
    (h' : (α_ N.X M.X A).hom ≫ N.X ◁ M.act ≫ f = f ▷ A ≫ μ[A])
    (hc : c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ f ≫ M.act = (λ_ M.X).hom) :
    ofUnit (c ≫ tensorπ M N) ▷ M ≫ (α_ M N M).hom ≫ M ◁ pairingDesc f h h' =
      (λ_ M).hom ≫ (ρ_ M).inv := by
  have key : ∀ G : (M ⊗ N).X ⊗ M.X ⟶ M.X,
      tensorπ M N ▷ M.X ≫ G = (α_ M.X N.X M.X).hom ≫ M.X ◁ f ≫ M.act →
      ((λ_ A).inv ≫ (c ≫ tensorπ M N) ▷ A ≫ (M ⊗ N).act) ▷ M.X ≫ G =
        (β_ A M.X).hom ≫ M.act := by
    intro G hG
    have hL : (M.X ◁ N.act) ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ f =
        𝟙 _ ⊗≫ M.X ◁ N.X ◁ ((β_ A M.X).hom ≫ M.act) ⊗≫ M.X ◁ f := by
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, h]
      monoidal
    rw [comp_whiskerRight c, Category.assoc, tensorπ_act]
    simp only [comp_whiskerRight, Category.assoc, hG]
    rw [reassoc_of% hL]
    generalize (β_ A M.X).hom ≫ M.act = L
    calc _ = 𝟙 _ ⊗≫ (c ▷ (A ⊗ M.X) ≫ (M.X ⊗ N.X) ◁ L) ⊗≫ M.X ◁ f ⊗≫ M.act := by monoidal
      _ = L ≫ (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ f ≫ M.act := by
        rw [← whisker_exchange]
        monoidal
      _ = L := by rw [hc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (ρ_ M).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine hom_ext ((cancel_epi (tensorπ (𝟙_ (RightMod A)) M)).1 ?_)
  simp only [comp_val]
  rw [reassoc_of% (tensorπ_whiskerRight (ofUnit (c ≫ tensorπ M N)) M), tensorπ_leftUnitor]
  refine key _ ?_
  rw [tensorπ_associator_assoc, reassoc_of% (tensorπ_whiskerLeft M (pairingDesc f h h')),
    tensorπ_rightUnitor]
  exact congrArg ((α_ M.X N.X M.X).hom ≫ ·) ((whiskerLeft_comp_assoc ..).symm.trans
    (congrArg (M.X ◁ · ≫ M.act) (tensorπ_pairingDesc f h h')))

/-- A module map that the evaluation over `A` does not see is the identity. -/
theorem eq_id_of_pairingDesc (M : RightMod A) (Y : C) [ExactPairing M.X Y] [ExactPairing A A]
    {e : A ⟶ 𝟙_ C} (he : ε_ A A = μ[A] ≫ e) (g : dual M Y ⟶ dual M Y)
    (hg : g ▷ M ≫ pairingDesc (dualPairing M Y) (dualAct_dualPairing M Y)
        (whiskerLeft_act_dualPairing M Y he) =
      pairingDesc (dualPairing M Y) (dualAct_dualPairing M Y)
        (whiskerLeft_act_dualPairing M Y he)) : g = 𝟙 _ := by
  have key : ∀ t : Y ⟶ Y, t ▷ M.X ≫ dualPairing M Y = dualPairing M Y → t = 𝟙 Y := by
    intro t ht
    refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := M.X) ?_
    rw [id_whiskerRight, Category.id_comp, ← dualPairing_comp M Y he, reassoc_of% ht]
  refine hom_ext (key g.1 ?_)
  have h2 := congrArg (fun t => tensorπ (dual M Y) M ≫ t.1) hg
  simp only [comp_val] at h2
  rw [reassoc_of% (tensorπ_whiskerRight g M)] at h2
  exact ((congrArg (g.1 ▷ M.X ≫ ·) (tensorπ_pairingDesc _ _ _)).symm.trans h2).trans
    (tensorπ_pairingDesc _ _ _)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A right module has a dual over `A`**: a dual `Y` in `C` of its underlying object, if `A` is a
commutative algebra for which `μ ≫ e` is the evaluation of a duality of `A` with itself and the
product of the coevaluation is `d ≠ 0` times the unit. -/
@[instance_reducible]
noncomputable def exactPairingDual (M : RightMod A) (Y : C) [ExactPairing M.X Y] [ExactPairing A A]
    {e : A ⟶ 𝟙_ C} (he : ε_ A A = μ[A] ≫ e) {d : k} (hd : d ≠ 0)
    (hc : η_ A A ≫ μ[A] = d • η[A]) : ExactPairing M (dual M Y) :=
  exactPairingOfZigzag (ofUnit ((d⁻¹ • η_ M.X Y) ≫ tensorπ M (dual M Y)))
    (pairingDesc (dualPairing M Y) (dualAct_dualPairing M Y) (whiskerLeft_act_dualPairing M Y he))
    (ofUnit_pairingDesc _ _ _ _ (by
      change (d⁻¹ • η_ M.X Y) ▷ M.X ≫ (α_ M.X Y M.X).hom ≫ M.X ◁ dualPairing M Y ≫ M.act = _
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, coevaluation_dualPairing_act, hc,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, M.act_one, Linear.comp_smul,
        Linear.comp_smul, smul_smul, inv_mul_cancel₀ hd, one_smul, Iso.inv_hom_id,
        Category.comp_id]))
    (eq_id_of_pairingDesc M Y he)

end Pairing

end RightMod

end Published5
