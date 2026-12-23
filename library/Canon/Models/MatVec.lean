import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite


noncomputable section

namespace Canon.Models.MatVec

open CategoryTheory MonoidalCategory PivotalCategory Matrix

structure Obj : Type 1 where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]

attribute [scoped instance] Obj.fin Obj.dec

def pm {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix α β ℚ :=
  fun i j => if e i = j then 1 else 0

lemma pm_apply {α β : Type} [DecidableEq β] (e : α ≃ β) (i : α) (j : β) :
    pm e i j = if e i = j then 1 else 0 := rfl

scoped instance : Category Obj where
  Hom X Y := Matrix X.I Y.I ℚ
  id X := (1 : Matrix X.I X.I ℚ)
  comp f g := (f : Matrix _ _ ℚ) * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

def mat {X Y : Obj} (f : X ⟶ Y) : Matrix X.I Y.I ℚ := f

lemma hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : ∀ i j, mat f i j = mat g i j) : f = g :=
  Matrix.ext h

@[simp] lemma mat_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (i j) :
    mat (f ≫ g) i j = ∑ y, mat f i y * mat g y j := rfl
@[simp] lemma mat_id (X : Obj) (i j) : mat (𝟙 X) i j = if i = j then 1 else 0 := rfl

def permIso {X Y : Obj} (e : X.I ≃ Y.I) : X ≅ Y where
  hom := pm e
  inv := pm e.symm
  hom_inv_id := hom_ext fun i j => by
    rw [mat_comp, mat_id]; simp only [mat, pm_apply, eq_comm, Equiv.eq_symm_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        EmbeddingLike.apply_eq_iff_eq]
  inv_hom_id := hom_ext fun i j => by
    rw [mat_comp, mat_id, Finset.sum_eq_single (e.symm i)]
    · simp only [mat, pm_apply, ↓reduceIte, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero]
    · intro b _ hb
      simp only [mat, pm_apply, Ne.symm hb, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self]
    · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]

@[simp] lemma mat_permIso_hom {X Y : Obj} (e : X.I ≃ Y.I) (i j) :
    mat (permIso e).hom i j = if e i = j then 1 else 0 := rfl
@[simp] lemma mat_permIso_inv {X Y : Obj} (e : X.I ≃ Y.I) (i j) :
    mat (permIso e).inv i j = if e.symm i = j then 1 else 0 := rfl

scoped instance monoidalStruct : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.I × Y.I⟩
  whiskerLeft _ _ _ f :=
    (fun i j => (if i.1 = j.1 then 1 else 0) * (f : Matrix _ _ ℚ) i.2 j.2 : Matrix _ _ ℚ)
  whiskerRight f _ :=
    (fun i j => (f : Matrix _ _ ℚ) i.1 j.1 * (if i.2 = j.2 then 1 else 0) : Matrix _ _ ℚ)
  tensorHom f g :=
    (fun i j => (f : Matrix _ _ ℚ) i.1 j.1 * (g : Matrix _ _ ℚ) i.2 j.2 : Matrix _ _ ℚ)
  tensorUnit := ⟨PUnit⟩
  associator X Y Z := permIso (Equiv.prodAssoc X.I Y.I Z.I)
  leftUnitor X := permIso (Equiv.punitProd X.I)
  rightUnitor X := permIso (Equiv.prodPUnit X.I)

@[simp] lemma mat_whiskerLeft (X : Obj) {Y Z : Obj} (f : Y ⟶ Z) (i j) :
    mat (X ◁ f) i j = (if i.1 = j.1 then 1 else 0) * mat f i.2 j.2 := rfl
@[simp] lemma mat_whiskerRight {X Y : Obj} (f : X ⟶ Y) (Z : Obj) (i j) :
    mat (f ▷ Z) i j = mat f i.1 j.1 * (if i.2 = j.2 then 1 else 0) := rfl
@[simp] lemma mat_tensorHom {X₁ Y₁ X₂ Y₂ : Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (i j) :
    mat (f ⊗ₘ g) i j = mat f i.1 j.1 * mat g i.2 j.2 := rfl
@[simp] lemma mat_associator_hom (X Y Z : Obj) (i j) :
    mat (α_ X Y Z).hom i j = if (i.1.1, i.1.2, i.2) = j then 1 else 0 := rfl
@[simp] lemma mat_associator_inv (X Y Z : Obj) (i j) :
    mat (α_ X Y Z).inv i j = if ((i.1, i.2.1), i.2.2) = j then 1 else 0 := rfl
@[simp] lemma mat_leftUnitor_hom (X : Obj) (i j) :
    mat (λ_ X).hom i j = if i.2 = j then 1 else 0 := rfl
@[simp] lemma mat_leftUnitor_inv (X : Obj) (i j) :
    mat (λ_ X).inv i j = if (PUnit.unit, i) = j then 1 else 0 := rfl
@[simp] lemma mat_rightUnitor_hom (X : Obj) (i j) :
    mat (ρ_ X).hom i j = if i.1 = j then 1 else 0 := rfl
@[simp] lemma mat_rightUnitor_inv (X : Obj) (i j) :
    mat (ρ_ X).inv i j = if (i, PUnit.unit) = j then 1 else 0 := rfl

lemma sum_tensor (X Y : Obj) (F : (X ⊗ Y).I → ℚ) : ∑ y, F y = ∑ a : X.I, ∑ b : Y.I, F (a, b) :=
  Fintype.sum_prod_type _

lemma sum_unit (F : (𝟙_ Obj).I → ℚ) : ∑ y, F y = F PUnit.unit :=
  haveI : Unique (𝟙_ Obj).I := inferInstanceAs (Unique PUnit)
  Fintype.sum_unique _

lemma tensor_eq_iff {X Y : Obj} (i j : (X ⊗ Y).I) : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := Prod.ext_iff

lemma punit_eq_left (u : (𝟙_ Obj).I) : (PUnit.unit = u) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩
lemma punit_eq_right (u : (𝟙_ Obj).I) : (u = PUnit.unit) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

lemma card_ite (p : Prop) [Decidable p] :
    (if p then (Finset.univ : Finset (𝟙_ Obj).I) else ∅).card = if p then 1 else 0 := by
  split_ifs <;> rfl

lemma card_unit : Fintype.card (𝟙_ Obj).I = 1 := rfl

lemma unit_eq_iff (u v : (𝟙_ Obj).I) : (u = v) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩

attribute [local simp] Equiv.prodComm_apply Equiv.prodComm_symm Prod.fst_swap Prod.snd_swap
  card_unit unit_eq_iff card_ite punit_eq_left punit_eq_right sum_tensor sum_unit tensor_eq_iff
  ite_and Prod.ext_iff
  Finset.sum_ite_eq Finset.sum_ite_eq' Finset.mul_sum Finset.sum_mul

scoped instance monoidal : MonoidalCategory Obj where
  tensorHom_def _ _ := hom_ext fun _ _ => by
    simp only [mat_tensorHom, mat_comp, mat_whiskerRight, mul_comm, ite_mul, one_mul, zero_mul,
        mat_whiskerLeft, mul_ite, mul_zero, ite_self, sum_tensor, Finset.sum_ite_irrel,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq']
  id_tensorHom_id _ _ := hom_ext fun _ _ => by
    simp only [mat_tensorHom, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_tensorHom, mul_mul_mul_comm, sum_tensor, Finset.mul_sum,
        Finset.sum_mul]; exact Finset.sum_comm
  whiskerLeft_id _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  id_whiskerRight _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_id, mul_ite, mul_one, mul_zero, tensor_eq_iff,
        ite_and]; try (split_ifs <;> simp_all only)
  associator_naturality _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_tensorHom, mul_assoc, mat_associator_hom, Prod.ext_iff, ite_and,
        mul_ite, mul_one, mul_zero, sum_tensor, Finset.sum_ite_irrel, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq]
  leftUnitor_naturality _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerLeft, unit_eq_iff, ↓reduceIte, one_mul, mat_leftUnitor_hom,
        mul_ite, mul_one, mul_zero, sum_tensor, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const, Finset.card_univ, card_unit, one_smul, ite_mul, zero_mul,
        Finset.sum_ite_eq]
  rightUnitor_naturality _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerRight, unit_eq_iff, ↓reduceIte, mul_one, mat_rightUnitor_hom,
        mul_ite, mul_zero, sum_tensor, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ,
        card_unit, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq]
  pentagon _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_whiskerRight, mat_associator_hom, Prod.ext_iff, ite_and, mul_ite,
        mul_one, mul_zero, tensor_eq_iff, mat_whiskerLeft, sum_tensor, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero]; try (split_ifs <;> simp_all only)
  triangle _ _ := hom_ext fun _ _ => by
    simp only [mat_comp, mat_associator_hom, Prod.ext_iff, unit_eq_iff, true_and, ite_and,
        mat_whiskerLeft, mat_leftUnitor_hom, mul_ite, mul_one, mul_zero, sum_tensor,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_boole,
        Finset.filter_const, card_ite, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_const_zero, mat_whiskerRight,
        mat_rightUnitor_hom]; try (split_ifs <;> simp_all only)

scoped instance preadditive : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix X.I Y.I ℚ))
  add_comp _ _ _ f f' g := Matrix.add_mul (f : Matrix _ _ ℚ) f' g
  comp_add _ _ _ f g g' := Matrix.mul_add (f : Matrix _ _ ℚ) g g'

scoped instance linear : Linear ℚ Obj where
  homModule X Y := inferInstanceAs (Module ℚ (Matrix X.I Y.I ℚ))
  smul_comp _ _ _ r f g := Matrix.smul_mul r (f : Matrix _ _ ℚ) g
  comp_smul _ _ _ f r g := Matrix.mul_smul (f : Matrix _ _ ℚ) r g

@[simp] lemma mat_add {X Y : Obj} (f g : X ⟶ Y) (i j) : mat (f + g) i j = mat f i j + mat g i j :=
  rfl
@[simp] lemma mat_zero {X Y : Obj} (i j) : mat (0 : X ⟶ Y) i j = 0 := rfl
@[simp] lemma mat_smul {X Y : Obj} (r : ℚ) (f : X ⟶ Y) (i j) : mat (r • f) i j = r * mat f i j :=
  rfl
@[simp] lemma mat_neg {X Y : Obj} (f : X ⟶ Y) (i j) : mat (-f) i j = -mat f i j := rfl
lemma mat_sum {X Y : Obj} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (i j) :
    mat (∑ a ∈ s, f a) i j = ∑ a ∈ s, mat (f a) i j :=
  Matrix.sum_apply i j s (fun a => (f a : Matrix X.I Y.I ℚ))

scoped instance monoidalPreadditive : MonoidalPreadditive Obj where
  whiskerLeft_zero := hom_ext fun _ _ => by simp only [mat_whiskerLeft, mat_zero, mul_zero]
  zero_whiskerRight := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_zero, mul_ite, mul_one, mul_zero, ite_self]
  whiskerLeft_add _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_add, mul_add, ite_mul, one_mul, zero_mul]
  add_whiskerRight _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_add, mul_ite, mul_one,
        mul_zero]; try (split_ifs <;> simp only [add_zero])

scoped instance monoidalLinear : MonoidalLinear ℚ Obj where
  whiskerLeft_smul _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_smul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  smul_whiskerRight _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_smul, mul_ite, mul_one, mul_zero]

def coev (X : Obj) : 𝟙_ Obj ⟶ (⟨X.I⟩ : Obj) ⊗ X :=
  (fun _ p => if p.1 = p.2 then 1 else 0 : Matrix PUnit (X.I × X.I) ℚ)

def ev (X : Obj) : X ⊗ (⟨X.I⟩ : Obj) ⟶ 𝟙_ Obj :=
  (fun p _ => if p.1 = p.2 then 1 else 0 : Matrix (X.I × X.I) PUnit ℚ)

@[simp] lemma mat_coev (X : Obj) (u i) : mat (coev X) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_ev (X : Obj) (i u) : mat (ev X) i u = if i.1 = i.2 then 1 else 0 := rfl

scoped instance leftRigid : LeftRigidCategory Obj where
  leftDual X :=
    { leftDual := ⟨X.I⟩
      exact :=
        { coevaluation' := coev X
          evaluation' := ev X
          coevaluation_evaluation' := hom_ext fun _ _ => by
            simp only [mat_comp, mat_whiskerLeft, mat_coev, mul_ite, mul_one, mul_zero,
                mat_associator_inv, Prod.ext_iff, ite_and, mat_whiskerRight, mat_ev, sum_tensor,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
                Finset.sum_ite_irrel, Finset.sum_const_zero, mat_rightUnitor_hom,
                mat_leftUnitor_inv, punit_eq_left, true_and]
          evaluation_coevaluation' := hom_ext fun _ _ => by
            simp only [mat_comp, mat_whiskerRight, mat_coev, mul_ite, mul_one, mul_zero,
                mat_associator_hom, Prod.ext_iff, ite_and, mat_whiskerLeft, mat_ev, sum_tensor,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
                Finset.sum_const_zero, Finset.sum_ite_eq', mat_leftUnitor_hom, mat_rightUnitor_inv,
                punit_eq_left, and_true]; try (split_ifs <;> simp_all only [not_true_eq_false]) } }

@[simp] lemma leftDual_I (X : Obj) : (ᘁX).I = X.I := rfl
@[simp] lemma mat_coevaluation (X : Obj) (u i) :
    mat (η_ (ᘁX) X) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_evaluation (X : Obj) (i u) :
    mat (ε_ (ᘁX) X) i u = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_coevaluation' (X : Obj) (u i) :
    mat (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) u i = if i.1 = i.2 then 1 else 0 := rfl
@[simp] lemma mat_evaluation' (X : Obj) (i u) :
    mat (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) i u = if i.1 = i.2 then 1 else 0 := rfl

lemma mat_leftAdjointMate {X Y : Obj} (f : X ⟶ Y) (i : (ᘁY).I) (j : (ᘁX).I) :
    mat (leftAdjointMate f) i j = mat f j i := by
  simp only [leftAdjointMate, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, mat_comp,
      mat_leftUnitor_inv, leftDual_I, Prod.ext_iff, punit_eq_left, true_and, mat_whiskerRight,
      mat_coevaluation, mul_ite, mul_one, mul_zero, mat_associator_hom, ite_and, mat_whiskerLeft,
      ite_mul, one_mul, zero_mul, mat_evaluation, mat_rightUnitor_hom, sum_tensor,
      Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const, card_ite, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, card_unit, one_smul]

lemma mat_leftDualTensorIso_hom (A B : Obj) (i : (ᘁ(A ⊗ B)).I) (j : ((ᘁB) ⊗ (ᘁA)).I) :
    mat (leftDualTensorIso A B).hom i j = if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0 := by
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate, ExactPairing.tensor_coevaluation,
      monoidalComp, MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.right'_iso,
      MonoidalCoherence.refl_iso, Iso.refl_trans, whiskerRightIso_hom, Iso.symm_hom, whisker_assoc,
      MonoidalCoherence.assoc_iso, MonoidalCoherence.assoc'_iso, MonoidalCoherence.whiskerLeft_iso,
      whiskerRightIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
      pentagon_hom_hom_inv_inv_hom, Category.comp_id, Category.assoc, pentagon_inv_inv_hom_hom_inv,
      triangle_assoc_comp_right_inv_assoc, comp_whiskerRight, leftUnitor_inv_whiskerRight,
      whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_id, id_whiskerRight, tensor_whiskerLeft,
      Category.id_comp, pentagon_inv_hom_hom_hom_hom_assoc, whiskerRight_tensor, Iso.inv_hom_id,
      ExactPairing.tensor_evaluation, MonoidalCoherence.left_iso, mat_comp, mat_leftUnitor_inv,
      leftDual_I, Prod.ext_iff, punit_eq_left, tensor_eq_iff, true_and, ite_and, mat_whiskerRight,
      mat_coevaluation, mul_ite, mul_one, mul_zero, mat_associator_hom, mat_whiskerLeft,
      mat_associator_inv, unit_eq_iff, mat_evaluation, and_true, mat_rightUnitor_hom, sum_tensor,
      Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const, card_ite, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sum_unit, Finset.sum_ite_eq]

lemma permIso_refl (X : Obj) : (permIso (Equiv.refl X.I)).hom = 𝟙 X := rfl

lemma leftDualTensorIso_eq (A B : Obj) :
    leftDualTensorIso A B = permIso (Equiv.prodComm A.I B.I) :=
  Iso.ext (hom_ext fun i j => by
    rw [mat_leftDualTensorIso_hom, mat_permIso_hom]
    congr 1
    exact propext ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩)

scoped instance pivotal : PivotalCategory Obj where
  pivot X := permIso (Equiv.refl X.I)
  pivot_naturality f := by
    rw [permIso_refl, permIso_refl, Category.comp_id, Category.id_comp]
    exact hom_ext fun _ _ => by simp only [mat_leftAdjointMate]
  pivot_tensor X Y := by
    rw [leftDualTensorIso_eq, leftDualTensorIso_eq, permIso_refl, permIso_refl, permIso_refl]
    exact hom_ext fun a b => by
      simp only [mat_id, tensor_eq_iff, ite_and, tensorHom_id, id_whiskerRight, leftDual_I,
          Category.id_comp, mat_comp, mat_permIso_inv, mat_leftAdjointMate, mat_permIso_hom,
          mul_ite, mul_one, mul_zero, sum_tensor, Finset.sum_ite_irrel, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
      show _ = if a.2 = b.2 then (if a.1 = b.1 then (1 : ℚ) else 0) else 0
      split_ifs <;> simp_all only

@[simp] lemma mat_pivot_hom (X : Obj) (i j) : mat (pivot X).hom i j = if i = j then 1 else 0 :=
  rfl
@[simp] lemma mat_pivot_inv (X : Obj) (i j) : mat (pivot X).inv i j = if i = j then 1 else 0 :=
  rfl

lemma mat_leftTrace {X : Obj} (f : X ⟶ X) (u v) : mat (leftTrace f) u v = ∑ i, mat f i i := by
  simp only [leftTrace, whiskerLeft_comp, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerLeft, ite_mul, one_mul, zero_mul, mat_pivot_hom, mul_ite, mul_one, mul_zero,
      mat_evaluation, sum_tensor, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma mat_rightTrace {X : Obj} (f : X ⟶ X) (u v) : mat (rightTrace f) u v = ∑ i, mat f i i := by
  simp only [rightTrace, comp_whiskerRight, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerRight, mat_pivot_inv, mul_ite, mul_one, mul_zero, mat_evaluation, sum_tensor,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]

scoped instance finiteDimensional (X Y : Obj) : FiniteDimensional ℚ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℚ (Matrix X.I Y.I ℚ))

def elem {X Y : Obj} (i : X.I) (j : Y.I) : X ⟶ Y :=
  (fun a b => if a = i ∧ b = j then 1 else 0 : Matrix X.I Y.I ℚ)

@[simp] lemma mat_elem {X Y : Obj} (i : X.I) (j : Y.I) (a b) :
    mat (elem i j) a b = if a = i ∧ b = j then 1 else 0 := rfl

theorem isNondegenerateSpherical : IsNondegenerateSpherical Obj ℚ where
  leftTrace_eq_rightTrace f := hom_ext fun u v => by rw [mat_leftTrace, mat_rightTrace]
  bijective_smul_id := ⟨fun a b h => by
      simpa only [mat_smul, mat_id, ↓reduceIte,
          mul_one] using congrArg (fun f : 𝟙_ Obj ⟶ 𝟙_ Obj => mat f PUnit.unit PUnit.unit) h,
    fun f => ⟨mat f PUnit.unit PUnit.unit, hom_ext fun u v => by
      simp only [mat_smul, mat_id, unit_eq_iff, ↓reduceIte, mul_one]; rfl⟩⟩
  finiteDimensional_hom X Y := inferInstance
  nondegenerate A B := by
    constructor
    · intro f hf
      refine hom_ext fun i j => ?_
      have h : leftTrace (f ≫ elem j i) = 0 := hf _
      simpa only [mat_zero, mat_leftTrace, mat_comp, mat_elem, ite_and, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] using congrArg (fun h => mat h PUnit.unit PUnit.unit) h
    · intro g hg
      refine hom_ext fun j i => ?_
      have h : leftTrace (elem i j ≫ g) = 0 := hg _
      simpa only [mat_zero, mat_leftTrace, mat_comp, mat_elem, ite_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const_zero] using congrArg (fun h => mat h PUnit.unit PUnit.unit) h

lemma finrank_hom (X Y : Obj) :
    Module.finrank ℚ (X ⟶ Y) = Fintype.card X.I * Fintype.card Y.I := by
  have h := Module.finrank_matrix ℚ ℚ X.I Y.I
  simp only [Module.finrank_self, mul_one] at h
  exact h

theorem not_isZero_unit : ¬ Limits.IsZero (𝟙_ Obj) := fun h => by
  simpa only [mat_id, ↓reduceIte, mat_zero,
      one_ne_zero] using congrArg (fun f : 𝟙_ Obj ⟶ 𝟙_ Obj => mat f PUnit.unit PUnit.unit)
    ((Limits.IsZero.iff_id_eq_zero _).1 h)

def col {X : Obj} (i : X.I) : X ⟶ 𝟙_ Obj := (fun a _ => if a = i then 1 else 0 : Matrix X.I PUnit ℚ)

def row {Y : Obj} (j : Y.I) : 𝟙_ Obj ⟶ Y := (fun _ b => if b = j then 1 else 0 : Matrix PUnit Y.I ℚ)

@[simp] lemma mat_col {X : Obj} (i : X.I) (a u) : mat (col i) a u = if a = i then 1 else 0 := rfl
@[simp] lemma mat_row {Y : Obj} (j : Y.I) (u b) : mat (row j) u b = if b = j then 1 else 0 := rfl

open scoped Classical in
theorem bijective_compSum_unit (X Y : Obj) :
    Function.Bijective (DirectSum.toModule ℚ ({𝟙_ Obj} : Set Obj) (X ⟶ Y)
      fun a => TensorProduct.lift (Linear.comp X a.1 Y)) := by
  have hs : Function.Surjective (DirectSum.toModule ℚ ({𝟙_ Obj} : Set Obj) (X ⟶ Y)
      fun a => TensorProduct.lift (Linear.comp X a.1 Y)) := fun f => by
    refine ⟨∑ i : X.I, ∑ j : Y.I, mat f i j • DirectSum.lof ℚ _
      (fun a : ({𝟙_ Obj} : Set Obj) => TensorProduct ℚ (X ⟶ a.1) (a.1 ⟶ Y)) ⟨𝟙_ Obj, rfl⟩
      (TensorProduct.tmul ℚ (col i) (row j)), ?_⟩
    simp only [map_sum, map_smul, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      Linear.comp_apply]
    exact hom_ext fun a b => by
      simp only [Linear.leftComp_apply, mat_sum, mat_smul, mat_comp, mat_col, mat_row, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, card_unit,
          one_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [Module.finrank_directSum, finrank_hom, Fintype.sum_unique]
  simp only [Module.finrank_tensorProduct]
  erw [finrank_hom, finrank_hom]
  simp only [Set.default_coe_singleton, card_unit, mul_one, one_mul]

theorem card_eq_one_of_bijective (X : Obj) (h : Function.Bijective fun c : ℚ => c • 𝟙 X) :
    Fintype.card X.I = 1 := by
  have e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (X ⟶ X) (𝟙 X)) h
  have h1 := e.finrank_eq
  rw [Module.finrank_self, finrank_hom] at h1
  exact Nat.eq_one_of_mul_eq_one_right h1.symm

theorem exists_iso_unit_of_bijective (X : Obj)
    (h : Function.Bijective fun c : ℚ => c • 𝟙 X) :
    ∃ a ∈ ({𝟙_ Obj} : Set Obj), Nonempty (X ≅ a) := by
  have hc := card_eq_one_of_bijective X h
  exact ⟨𝟙_ Obj, rfl, ⟨permIso (Fintype.equivOfCardEq (by rw [hc]; rfl))⟩⟩

def plane : Obj := ⟨Fin 2⟩

lemma card_plane : Fintype.card plane.I = 2 := Fintype.card_fin 2

theorem not_bijective_plane : ¬ Function.Bijective fun c : ℚ => c • 𝟙 plane := fun h => by
  have := card_eq_one_of_bijective plane h
  rw [card_plane] at this
  exact absurd this (by decide)

theorem finrank_end_plane : Module.finrank ℚ (plane ⟶ plane) = 4 := by
  rw [finrank_hom, card_plane]

theorem leftDim_fin (n : ℕ) : leftDim (⟨Fin n⟩ : Obj) = (n : ℚ) • 𝟙 (𝟙_ Obj) :=
  hom_ext fun u v => by
    simp only [leftDim, mat_leftTrace, mat_id, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mat_smul, unit_eq_iff]

end Canon.Models.MatVec
