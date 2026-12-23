import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The transpose of the braiding

In a braided monoidal category with left duals, the transpose of the braiding
`c_{L,M} : L ⊗ M ⟶ M ⊗ L` is the braiding `c_{L∨,M∨}` of the duals, once `(L ⊗ M)∨` is
identified with `M∨ ⊗ L∨` (`TensorCat.leftDualTensorIso_inv_comp_leftAdjointMate_braiding`).

A consequence is the relation between the two braids of four strands `L, L∨, M, M∨` that
describe the product of the coend `∫ X ⊗ X∨`
(`TensorCat.coendBraid_comp_braiding_inv_comp_leftAdjointMate`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- A morphism into a left dual `X∨` is determined by its pairing with `X`. -/
theorem hom_ext_whiskerLeft_comp_evaluation {X A : C} {g h : A ⟶ (ᘁX : C)}
    (e : X ◁ g ≫ ε_ (ᘁX) X = X ◁ h ≫ ε_ (ᘁX) X) : g = h := by
  have := congrArg (tensorLeftHomEquiv A (ᘁX) X (𝟙_ C)) e
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at this
  exact (cancel_mono (ρ_ _).inv).1 this

/-- The evaluation of `L ⊗ M`, read through `(L ⊗ M)∨ ≅ M∨ ⊗ L∨`, is the nested evaluation:
that of `M` on the inner strands, then that of `L`. -/
theorem leftDualTensorIso_inv_comp_evaluation (L M : C) :
    (L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M)) (L ⊗ M) =
      𝟙 _ ⊗≫ L ◁ (ε_ (ᘁM) M ▷ (ᘁL)) ⊗≫ ε_ (ᘁL) L := by
  have := @leftAdjointMate_comp_evaluation C _ _ (L ⊗ M) (L ⊗ M) _ ⟨(ᘁM) ⊗ (ᘁL)⟩ (𝟙 _)
  simp only [id_whiskerRight, Category.id_comp] at this
  exact this

variable [BraidedCategory C]

/-- The braiding `c_{L,M}` followed by the evaluation of `L` is the inverse braiding
`c_{L∨,M}⁻¹` followed by it. -/
theorem braiding_whiskerRight_comp_evaluation (L M : C) :
    (β_ L M).hom ▷ (ᘁL) ≫ (α_ M L (ᘁL)).hom ≫ M ◁ ε_ (ᘁL) L =
      (α_ L M (ᘁL)).hom ≫ L ◁ (β_ (ᘁL) M).inv ≫ (α_ L (ᘁL) M).inv ≫ ε_ (ᘁL) L ▷ M ≫
        (λ_ M).hom ≫ (ρ_ M).inv := by
  have n := BraidedCategory.braiding_naturality_left (ε_ (ᘁL) L) M
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
  simp only [Category.assoc] at n
  rw [n]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]

/-- The braiding `c_{L∨,M∨}` followed by the evaluation of `M` is the inverse braiding
`c_{L∨,M}⁻¹` followed by it. -/
theorem whiskerLeft_braiding_comp_evaluation (L M : C) :
    M ◁ (β_ (ᘁL) (ᘁM)).hom ≫ (α_ M (ᘁM) (ᘁL)).inv ≫ ε_ (ᘁM) M ▷ (ᘁL) =
      (α_ M (ᘁL) (ᘁM)).inv ≫ (β_ (ᘁL) M).inv ▷ (ᘁM) ≫ (α_ (ᘁL) M (ᘁM)).hom ≫
        (ᘁL : C) ◁ ε_ (ᘁM) M ≫ (ρ_ (ᘁL : C)).hom ≫ (λ_ (ᘁL : C)).inv := by
  have n := BraidedCategory.braiding_naturality_right (ᘁL) (ε_ (ᘁM) M)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  simp only [Category.assoc] at n
  rw [n]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The two pairings of `L ⊗ M` with `L∨ ⊗ M∨` agree: cross `L` and `M` by `c_{L,M}`, or
cross `L∨` and `M∨` by `c_{L∨,M∨}`, and apply the nested evaluations. -/
theorem braiding_whiskerRight_comp_evaluation_tensor (L M : C) :
    (β_ L M).hom ▷ ((ᘁL) ⊗ (ᘁM)) ≫ (𝟙 _ ⊗≫ M ◁ (ε_ (ᘁL) L ▷ (ᘁM)) ⊗≫ ε_ (ᘁM) M) =
      (L ⊗ M) ◁ (β_ (ᘁL) (ᘁM)).hom ≫ (𝟙 _ ⊗≫ L ◁ (ε_ (ᘁM) M ▷ (ᘁL)) ⊗≫ ε_ (ᘁL) L) := by
  calc _ = 𝟙 _ ⊗≫ ((β_ L M).hom ▷ (ᘁL : C) ≫ (α_ M L (ᘁL : C)).hom ≫
          M ◁ ε_ (ᘁL : C) L) ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M := by monoidal
    _ = 𝟙 _ ⊗≫ ((α_ L M (ᘁL : C)).hom ≫ L ◁ (β_ (ᘁL : C) M).inv ≫ (α_ L (ᘁL : C) M).inv ≫
          ε_ (ᘁL : C) L ▷ M ≫ (λ_ M).hom ≫ (ρ_ M).inv) ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M := by
          rw [braiding_whiskerRight_comp_evaluation]
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) M).inv ▷ (ᘁM : C)) ⊗≫
          (ε_ (ᘁL : C) L ▷ (M ⊗ (ᘁM : C)) ≫ 𝟙_ C ◁ ε_ (ᘁM : C) M) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) M).inv ▷ (ᘁM : C)) ⊗≫
          ((L ⊗ (ᘁL : C)) ◁ ε_ (ᘁM : C) M ≫ ε_ (ᘁL : C) L ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ L ◁ ((α_ M (ᘁL : C) (ᘁM : C)).inv ≫ (β_ (ᘁL : C) M).inv ▷ (ᘁM : C) ≫
          (α_ (ᘁL : C) M (ᘁM : C)).hom ≫ (ᘁL : C) ◁ ε_ (ᘁM : C) M ≫ (ρ_ (ᘁL : C)).hom ≫
          (λ_ (ᘁL : C)).inv) ⊗≫ ε_ (ᘁL : C) L := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (M ◁ (β_ (ᘁL : C) (ᘁM : C)).hom ≫ (α_ M (ᘁM : C) (ᘁL : C)).inv ≫
          ε_ (ᘁM : C) M ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L := by
          rw [whiskerLeft_braiding_comp_evaluation]
    _ = _ := by monoidal

/-- The transpose `(c_{L,M})^t : (M ⊗ L)∨ ⟶ (L ⊗ M)∨` of the braiding is the braiding
`c_{L∨,M∨} : L∨ ⊗ M∨ ⟶ M∨ ⊗ L∨` of the duals, read through `(L ⊗ M)∨ ≅ M∨ ⊗ L∨`. -/
theorem leftDualTensorIso_inv_comp_leftAdjointMate_braiding (L M : C) :
    (leftDualTensorIso M L).inv ≫ leftAdjointMate (β_ L M).hom =
      (β_ (ᘁL) (ᘁM)).hom ≫ (leftDualTensorIso L M).inv := by
  apply hom_ext_whiskerLeft_comp_evaluation
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation,
    whisker_exchange_assoc, leftDualTensorIso_inv_comp_evaluation,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, leftDualTensorIso_inv_comp_evaluation]
  exact braiding_whiskerRight_comp_evaluation_tensor L M

/-- The braid of the strands `L, L∨, M, M∨` that carries the pair `L ⊗ L∨` across `M`, with
values in `(M ⊗ L) ⊗ (M ⊗ L)∨`: it is `c_{L∨,M}` on the inner strands, then `c_{L,M}` on the
first two. -/
theorem coendBraid_eq_comp_braiding_whiskerRight (L M : C) :
    (α_ (L ⊗ (ᘁL)) M (ᘁM)).inv ≫ (β_ (L ⊗ (ᘁL)) M).hom ▷ (ᘁM) ≫
        (α_ M L (ᘁL)).inv ▷ (ᘁM) ≫ (α_ (M ⊗ L) (ᘁL) (ᘁM)).hom ≫
        (M ⊗ L) ◁ (leftDualTensorIso M L).inv =
      (𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) M).hom ▷ (ᘁM : C)) ⊗≫ 𝟙 _) ≫
        (L ⊗ M) ◁ (leftDualTensorIso M L).inv ≫ (β_ L M).hom ▷ (ᘁ(M ⊗ L)) := by
  calc _ = (𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) M).hom ▷ (ᘁM : C)) ⊗≫ 𝟙 _) ≫
          (β_ L M).hom ▷ ((ᘁL : C) ⊗ (ᘁM : C)) ≫ (M ⊗ L) ◁ (leftDualTensorIso M L).inv := by
        rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [← whisker_exchange]

/-- The two braids of the strands `L, L∨, M, M∨` that describe the product of the coend
`∫ X ⊗ X∨`: the braid that carries the pair `L ⊗ L∨` across `M`, with values in
`(M ⊗ L) ⊗ (M ⊗ L)∨`, becomes the braid that carries `L∨` across `M ⊗ M∨`, with values in
`(L ⊗ M) ⊗ (L ⊗ M)∨`, when `c_{L,M}⁻¹` is applied to the first factor and the transpose of
`c_{L,M}` to the second. -/
theorem coendBraid_comp_braiding_inv_comp_leftAdjointMate (L M : C) :
    ((α_ (L ⊗ (ᘁL)) M (ᘁM)).inv ≫ (β_ (L ⊗ (ᘁL)) M).hom ▷ (ᘁM) ≫
        (α_ M L (ᘁL)).inv ▷ (ᘁM) ≫ (α_ (M ⊗ L) (ᘁL) (ᘁM)).hom ≫
        (M ⊗ L) ◁ (leftDualTensorIso M L).inv) ≫
      (β_ L M).inv ▷ (ᘁ(M ⊗ L)) ≫ (L ⊗ M) ◁ leftAdjointMate (β_ L M).hom =
    (α_ L (ᘁL) (M ⊗ (ᘁM))).hom ≫ L ◁ (β_ (ᘁL) (M ⊗ (ᘁM))).hom ≫
      L ◁ (α_ M (ᘁM) (ᘁL)).hom ≫ (α_ L M ((ᘁM) ⊗ (ᘁL))).inv ≫
      (L ⊗ M) ◁ (leftDualTensorIso L M).inv := by
  rw [coendBraid_eq_comp_braiding_whiskerRight]
  simp only [Category.assoc]
  rw [hom_inv_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
    leftDualTensorIso_inv_comp_leftAdjointMate_braiding,
    BraidedCategory.braiding_tensor_right_hom]
  monoidal

end TensorCat
