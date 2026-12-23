import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Lemmas.Category.Center.TensorObject
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases

/-!
# Loops as operations on morphisms into the centre

A family of morphisms `V ⊗ s l ⟶ s l ⊗ W`, one for each member of a splitting family, turns a
morphism from `W` to a central object into one from `V` by closing the loop through the inverse
half-braiding. Two families compose by fusing their loops over dual bases.

## Main statements

* `Canon.DrinfeldCenter.loopsAct_comp`: the operation of a composite is the composite of the
  operations.
-/

open CategoryTheory MonoidalCategory ExactPairing Module

noncomputable section

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] {ι : Type w} [Fintype ι] {s : ι → C} {V W X : C}

variable (s) in
/-- Families of loop components from `V` to `W`. -/
abbrev Loops (V W : C) : Type _ := ∀ l, V ⊗ s l ⟶ s l ⊗ W

/-- Closing the loops of a family around a morphism into a central object. -/
def loopsAct (Z : DrinfeldCenter C) (G : Loops s V W) (g : W ⟶ Z.1) : V ⟶ Z.1 :=
  ∑ l, rightPartialTrace (s l) (G l ≫ s l ◁ g ≫ (Z.2.β (s l)).inv)

/-- The fusion of two families of loops over dual bases. -/
def loopsComp (h : IsSplittingFamily k s) (G : Loops s V W) (H : Loops s W X) : Loops s V X :=
  fun l => ∑ i, ∑ j, ∑ b, V ◁ h.incl (s i ⊗ s j) l b ≫ (α_ V (s i) (s j)).inv ≫ G i ▷ s j ≫
    (α_ (s i) W (s j)).hom ≫ s i ◁ H j ≫ (α_ (s i) (s j) X).inv ≫
      h.proj (s i ⊗ s j) l b ▷ X

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Closing two nested loops is closing their tensor product. -/
theorem rightPartialTrace_nested {A B : C} (Z : DrinfeldCenter C) (G : V ⊗ A ⟶ A ⊗ W)
    (H : W ⊗ B ⟶ B ⊗ X) (g : X ⟶ Z.1) :
    rightPartialTrace A (G ≫ A ◁ rightPartialTrace B (H ≫ B ◁ g ≫ (Z.2.β B).inv) ≫
        (Z.2.β A).inv) =
      rightPartialTrace (A ⊗ B) (((α_ V A B).inv ≫ G ▷ B ≫ (α_ A W B).hom ≫ A ◁ H ≫
        (α_ A B X).inv ≫ (A ⊗ B) ◁ g) ≫ (Z.2.β (A ⊗ B)).inv) := by
  rw [rightPartialTrace_tensor, ← rightPartialTrace_whiskerLeft,
    ← rightPartialTrace_naturality (W := B) G _ (Z.2.β A).inv, β_inv_tensor]
  congr 2
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp]
  simp

omit [MonoidalLinear k C] in
/-- Closing a fused loop: the loop of a tensor product splits over dual bases. -/
theorem rightPartialTrace_eq_sum_incl (h : IsSplittingFamily k s) (Z : DrinfeldCenter C) (A : C)
    (N : V ⊗ A ⟶ A ⊗ Z.1) :
    rightPartialTrace A (N ≫ (Z.2.β A).inv) = ∑ l, ∑ b, rightPartialTrace (s l)
      (V ◁ h.incl A l b ≫ N ≫ h.proj A l b ▷ Z.1 ≫ (Z.2.β (s l)).inv) := by
  have hN : N ≫ (Z.2.β A).inv = ∑ l, ∑ b,
      (N ≫ h.proj A l b ▷ Z.1 ≫ (Z.2.β (s l)).inv) ≫ Z.1 ◁ h.incl A l b := by
    conv_lhs => rw [← Category.id_comp (Z.2.β A).inv, ← id_whiskerRight, ← h.total A]
    simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
    rw [comp_whiskerRight, Category.assoc, β_inv_naturality]
    simp only [Category.assoc]
  simp only [hN, ← loopVia_pivotalIso, loopVia_sum]
  simp only [loopVia_pivotalIso, rightPartialTrace_slide]

omit [MonoidalLinear k C] in
/-- The operation of a fused family is the composite of the operations. -/
theorem loopsAct_comp (h : IsSplittingFamily k s) (Z : DrinfeldCenter C) (G : Loops s V W)
    (H : Loops s W X) (g : X ⟶ Z.1) :
    loopsAct Z (loopsComp h G H) g = loopsAct Z G (loopsAct Z H g) := by
  symm
  simp only [loopsAct, loopsComp, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    ← loopVia_pivotalIso, loopVia_sum]
  simp only [loopVia_pivotalIso, rightPartialTrace_nested, rightPartialTrace_eq_sum_incl h]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Category.assoc, ← whisker_exchange_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The partial trace around a morphism of the centre after the loops is the loop around the
composite. -/
theorem rightPartialTrace_comp_hom {A : C} {Y Z : DrinfeldCenter C} (G : V ⊗ A ⟶ A ⊗ W)
    (g : W ⟶ Y.1) (f : Y ⟶ Z) :
    rightPartialTrace A (G ≫ A ◁ (g ≫ f.f) ≫ (Z.2.β A).inv) =
      rightPartialTrace A (G ≫ A ◁ g ≫ (Y.2.β A).inv) ≫ f.f := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, comm_inv]
  simpa using rightPartialTrace_naturality (𝟙 V) (G ≫ A ◁ g ≫ (Y.2.β A).inv) f.f

omit [MonoidalPreadditive C] in
/-- The operation of loops commutes with morphisms of the centre. -/
theorem loopsAct_comp_hom {Y Z : DrinfeldCenter C} (G : Loops s V W) (g : W ⟶ Y.1) (f : Y ⟶ Z) :
    loopsAct Z G (g ≫ f.f) = loopsAct Y G g ≫ f.f := by
  simp only [loopsAct, rightPartialTrace_comp_hom, Preadditive.sum_comp]

/-- The operation is additive in the loops. -/
theorem loopsAct_add (Z : DrinfeldCenter C) (G G' : Loops s V W) (g : W ⟶ Z.1) :
    loopsAct Z (G + G') g = loopsAct Z G g + loopsAct Z G' g := by
  simp [loopsAct, Preadditive.add_comp, rightPartialTrace_add, Finset.sum_add_distrib]

/-- The operation is homogeneous in the loops. -/
theorem loopsAct_smul (Z : DrinfeldCenter C) (c : k) (G : Loops s V W) (g : W ⟶ Z.1) :
    loopsAct Z (c • G) g = c • loopsAct Z G g := by
  simp [loopsAct, rightPartialTrace_smul, Finset.smul_sum]

end Canon.DrinfeldCenter
