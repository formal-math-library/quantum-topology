import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

namespace Canon.Models.KMatVec

open CategoryTheory MonoidalCategory PivotalCategory Matrix

/-- An object: a finite index type `I`, standing for the space `k^I` (`k` is a tag). -/
structure Obj (k : Type) : Type 1 where
  /-- The index type of a basis. -/
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]

attribute [scoped instance] Obj.fin Obj.dec

variable {k : Type} [Field k]

/-- The permutation matrix of a bijection of index types. -/
def pm {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix α β k :=
  fun i j => if e i = j then 1 else 0

/-- Entries of a permutation matrix. -/
lemma pm_apply {α β : Type} [DecidableEq β] (e : α ≃ β) (i : α) (j : β) :
    (pm e : Matrix α β k) i j = if e i = j then 1 else 0 := rfl

/-- Matrices compose by matrix multiplication, left to right. -/
scoped instance : Category (Obj k) where
  Hom X Y := Matrix X.I Y.I k
  id X := (1 : Matrix X.I X.I k)
  comp f g := (f : Matrix _ _ k) * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

/-- A morphism read as a matrix. -/
def mat {X Y : Obj k} (f : X ⟶ Y) : Matrix X.I Y.I k := f

/-- Morphisms are equal when their matrices have the same entries. -/
lemma hom_ext {X Y : Obj k} {f g : X ⟶ Y} (h : ∀ i j, mat f i j = mat g i j) : f = g :=
  Matrix.ext h

/-- Composition is matrix multiplication. -/
@[simp] lemma mat_comp {X Y Z : Obj k} (f : X ⟶ Y) (g : Y ⟶ Z) (i j) :
    mat (f ≫ g) i j = ∑ y, mat f i y * mat g y j := rfl
/-- The identity morphism is the identity matrix. -/
@[simp] lemma mat_id (X : Obj k) (i j) : mat (𝟙 X) i j = if i = j then 1 else 0 := rfl

/-- The isomorphism given by a bijection of index types. -/
def permIso {X Y : Obj k} (e : X.I ≃ Y.I) : X ≅ Y where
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

/-- Entries of the permutation matrix of a bijection. -/
@[simp] lemma mat_permIso_hom {X Y : Obj k} (e : X.I ≃ Y.I) (i j) :
    mat (permIso e).hom i j = if e i = j then 1 else 0 := rfl
/-- Entries of the inverse permutation matrix. -/
@[simp] lemma mat_permIso_inv {X Y : Obj k} (e : X.I ≃ Y.I) (i j) :
    mat (permIso e).inv i j = if e.symm i = j then 1 else 0 := rfl

/-- `X ⊗ Y` is indexed by pairs; morphisms tensor by the Kronecker product. -/
scoped instance monoidalStruct : MonoidalCategoryStruct (Obj k) where
  tensorObj X Y := ⟨X.I × Y.I⟩
  whiskerLeft _ _ _ f :=
    (fun i j => (if i.1 = j.1 then 1 else 0) * (f : Matrix _ _ k) i.2 j.2 : Matrix _ _ k)
  whiskerRight f _ :=
    (fun i j => (f : Matrix _ _ k) i.1 j.1 * (if i.2 = j.2 then 1 else 0) : Matrix _ _ k)
  tensorHom f g :=
    (fun i j => (f : Matrix _ _ k) i.1 j.1 * (g : Matrix _ _ k) i.2 j.2 : Matrix _ _ k)
  tensorUnit := ⟨PUnit⟩
  associator X Y Z := permIso (Equiv.prodAssoc X.I Y.I Z.I)
  leftUnitor X := permIso (Equiv.punitProd X.I)
  rightUnitor X := permIso (Equiv.prodPUnit X.I)

/-- Entries of `X ◁ f`: the Kronecker product `1 ⊗ f`. -/
@[simp] lemma mat_whiskerLeft (X : Obj k) {Y Z : Obj k} (f : Y ⟶ Z) (i j) :
    mat (X ◁ f) i j = (if i.1 = j.1 then 1 else 0) * mat f i.2 j.2 := rfl
/-- Entries of `f ▷ Z`: the Kronecker product `f ⊗ 1`. -/
@[simp] lemma mat_whiskerRight {X Y : Obj k} (f : X ⟶ Y) (Z : Obj k) (i j) :
    mat (f ▷ Z) i j = mat f i.1 j.1 * (if i.2 = j.2 then 1 else 0) := rfl
/-- Entries of `f ⊗ g`: the Kronecker product. -/
@[simp] lemma mat_tensorHom {X₁ Y₁ X₂ Y₂ : Obj k} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (i j) :
    mat (f ⊗ₘ g) i j = mat f i.1 j.1 * mat g i.2 j.2 := rfl
/-- The associator is the permutation `((a, b), c) ↦ (a, (b, c))`. -/
@[simp] lemma mat_associator_hom (X Y Z : Obj k) (i j) :
    mat (α_ X Y Z).hom i j = if (i.1.1, i.1.2, i.2) = j then 1 else 0 := rfl
/-- The inverse associator is the permutation `(a, (b, c)) ↦ ((a, b), c)`. -/
@[simp] lemma mat_associator_inv (X Y Z : Obj k) (i j) :
    mat (α_ X Y Z).inv i j = if ((i.1, i.2.1), i.2.2) = j then 1 else 0 := rfl
/-- The left unitor is the permutation `(*, a) ↦ a`. -/
@[simp] lemma mat_leftUnitor_hom (X : Obj k) (i j) :
    mat (λ_ X).hom i j = if i.2 = j then 1 else 0 := rfl
/-- The inverse left unitor is the permutation `a ↦ (*, a)`. -/
@[simp] lemma mat_leftUnitor_inv (X : Obj k) (i j) :
    mat (λ_ X).inv i j = if (PUnit.unit, i) = j then 1 else 0 := rfl
/-- The right unitor is the permutation `(a, *) ↦ a`. -/
@[simp] lemma mat_rightUnitor_hom (X : Obj k) (i j) :
    mat (ρ_ X).hom i j = if i.1 = j then 1 else 0 := rfl
/-- The inverse right unitor is the permutation `a ↦ (a, *)`. -/
@[simp] lemma mat_rightUnitor_inv (X : Obj k) (i j) :
    mat (ρ_ X).inv i j = if (i, PUnit.unit) = j then 1 else 0 := rfl

/-- A sum over the basis of `X ⊗ Y` is a double sum. -/
lemma sum_tensor (X Y : Obj k) (F : (X ⊗ Y).I → k) : ∑ y, F y = ∑ a : X.I, ∑ b : Y.I, F (a, b) :=
  Fintype.sum_prod_type _

/-- A sum over the basis of the unit has one term. -/
lemma sum_unit (F : (𝟙_ (Obj k)).I → k) : ∑ y, F y = F PUnit.unit :=
  haveI : Unique (𝟙_ (Obj k)).I := inferInstanceAs (Unique PUnit)
  Fintype.sum_unique _

/-- Basis vectors of `X ⊗ Y` are equal when both coordinates are. -/
lemma tensor_eq_iff {X Y : Obj k} (i j : (X ⊗ Y).I) : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := Prod.ext_iff

/-- The unit object has a single basis vector. -/
lemma punit_eq_left (u : (𝟙_ (Obj k)).I) : (PUnit.unit = u) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩
/-- The unit object has a single basis vector. -/
lemma punit_eq_right (u : (𝟙_ (Obj k)).I) : (u = PUnit.unit) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

/-- The one-point type has a single element. -/
lemma punit_eq_left' (u : PUnit.{1}) : (PUnit.unit = u) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

/-- Cardinality of the full or empty set of basis vectors of the unit. -/
lemma card_ite (p : Prop) [Decidable p] :
    (if p then (Finset.univ : Finset (𝟙_ (Obj k)).I) else ∅).card = if p then 1 else 0 := by
  split_ifs <;> rfl

/-- The unit object is one-dimensional. -/
lemma card_unit : Fintype.card (𝟙_ (Obj k)).I = 1 := rfl

/-- Any two basis vectors of the unit are equal. -/
lemma unit_eq_iff (u v : (𝟙_ (Obj k)).I) : (u = v) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

attribute [local simp] Equiv.prodComm_apply Equiv.prodComm_symm Prod.fst_swap Prod.snd_swap
  card_unit unit_eq_iff card_ite punit_eq_left punit_eq_right sum_tensor sum_unit tensor_eq_iff
  ite_and Prod.ext_iff
  Finset.sum_ite_eq Finset.sum_ite_eq' Finset.mul_sum Finset.sum_mul

/-- The monoidal category of matrices under the Kronecker product. -/
scoped instance monoidal : MonoidalCategory (Obj k) where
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

/-- Hom spaces are abelian groups of matrices; composition is bilinear. -/
scoped instance preadditive : Preadditive (Obj k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix X.I Y.I k))
  add_comp _ _ _ f f' g := Matrix.add_mul (f : Matrix _ _ k) f' g
  comp_add _ _ _ f g g' := Matrix.mul_add (f : Matrix _ _ k) g g'

/-- Hom spaces are `k`-vector spaces of matrices. -/
scoped instance linear : Linear k (Obj k) where
  homModule X Y := inferInstanceAs (Module k (Matrix X.I Y.I k))
  smul_comp _ _ _ r f g := Matrix.smul_mul r (f : Matrix _ _ k) g
  comp_smul _ _ _ f r g := Matrix.mul_smul (f : Matrix _ _ k) r g

/-- Addition of morphisms is addition of matrices. -/
@[simp] lemma mat_add {X Y : Obj k} (f g : X ⟶ Y) (i j) : mat (f + g) i j = mat f i j + mat g i j :=
  rfl
/-- The zero morphism is the zero matrix. -/
@[simp] lemma mat_zero {X Y : Obj k} (i j) : mat (0 : X ⟶ Y) i j = 0 := rfl
/-- Scalar multiplication of morphisms is entrywise. -/
@[simp] lemma mat_smul {X Y : Obj k} (r : k) (f : X ⟶ Y) (i j) : mat (r • f) i j = r * mat f i j :=
  rfl
/-- Negation of morphisms is entrywise. -/
@[simp] lemma mat_neg {X Y : Obj k} (f : X ⟶ Y) (i j) : mat (-f) i j = -mat f i j := rfl
/-- A finite sum of morphisms is summed entrywise. -/
lemma mat_sum {X Y : Obj k} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (i j) :
    mat (∑ a ∈ s, f a) i j = ∑ a ∈ s, mat (f a) i j :=
  Matrix.sum_apply i j s (fun a => (f a : Matrix X.I Y.I k))

/-- The Kronecker product is bilinear. -/
scoped instance monoidalPreadditive : MonoidalPreadditive (Obj k) where
  whiskerLeft_zero := hom_ext fun _ _ => by simp only [mat_whiskerLeft, mat_zero, mul_zero]
  zero_whiskerRight := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_zero, mul_ite, mul_one, mul_zero, ite_self]
  whiskerLeft_add _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_add, mul_add, ite_mul, one_mul, zero_mul]
  add_whiskerRight _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_add, mul_ite, mul_one,
        mul_zero]; try (split_ifs <;> simp only [add_zero])

/-- The Kronecker product is `k`-bilinear. -/
scoped instance monoidalLinear : MonoidalLinear k (Obj k) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerLeft, mat_smul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  smul_whiskerRight _ _ _ _ _ := hom_ext fun _ _ => by
    simp only [mat_whiskerRight, mat_smul, mul_ite, mul_one, mul_zero]

/-- The unit `𝟙 → ᘁX ⊗ X`: the identity matrix read as a row. -/
def coev (X : Obj k) : 𝟙_ (Obj k) ⟶ (⟨X.I⟩ : Obj k) ⊗ X :=
  (fun _ p => if p.1 = p.2 then 1 else 0 : Matrix PUnit (X.I × X.I) k)

/-- The counit `X ⊗ ᘁX → 𝟙`: the identity matrix read as a column. -/
def ev (X : Obj k) : X ⊗ (⟨X.I⟩ : Obj k) ⟶ 𝟙_ (Obj k) :=
  (fun p _ => if p.1 = p.2 then 1 else 0 : Matrix (X.I × X.I) PUnit k)

/-- Entries of the unit of the duality. -/
@[simp] lemma mat_coev (X : Obj k) (u i) : mat (coev X) u i = if i.1 = i.2 then 1 else 0 := rfl
/-- Entries of the counit of the duality. -/
@[simp] lemma mat_ev (X : Obj k) (i u) : mat (ev X) i u = if i.1 = i.2 then 1 else 0 := rfl

/-- `ᘁX = X`; the unit `𝟙 → ᘁX ⊗ X` and counit `X ⊗ ᘁX → 𝟙` are the identity matrix. -/
scoped instance leftRigid : LeftRigidCategory (Obj k) where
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
                mat_leftUnitor_inv, punit_eq_left', true_and]
          evaluation_coevaluation' := hom_ext fun _ _ => by
            simp only [mat_comp, mat_whiskerRight, mat_coev, mul_ite, mul_one, mul_zero,
                mat_associator_hom, Prod.ext_iff, ite_and, mat_whiskerLeft, mat_ev, sum_tensor,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
                Finset.sum_const_zero, Finset.sum_ite_eq', mat_leftUnitor_hom, mat_rightUnitor_inv,
                punit_eq_left', and_true]; try (split_ifs <;> simp_all only [not_true_eq_false]) } }

/-- The dual of `k^I` is indexed by `I` again. -/
@[simp] lemma leftDual_I (X : Obj k) : (ᘁX).I = X.I := rfl
/-- Entries of the unit `𝟙 → ᘁX ⊗ X`. -/
@[simp] lemma mat_coevaluation (X : Obj k) (u i) :
    mat (η_ (ᘁX) X) u i = if i.1 = i.2 then 1 else 0 := rfl
/-- Entries of the counit `X ⊗ ᘁX → 𝟙`. -/
@[simp] lemma mat_evaluation (X : Obj k) (i u) :
    mat (ε_ (ᘁX) X) i u = if i.1 = i.2 then 1 else 0 := rfl
/-- Entries of the unit `𝟙 → ᘁX ⊗ X`, as a field of the exact pairing. -/
@[simp] lemma mat_coevaluation' (X : Obj k) (u i) :
    mat (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) u i = if i.1 = i.2 then 1 else 0 := rfl
/-- Entries of the counit `X ⊗ ᘁX → 𝟙`, as a field of the exact pairing. -/
@[simp] lemma mat_evaluation' (X : Obj k) (i u) :
    mat (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) i u = if i.1 = i.2 then 1 else 0 := rfl

/-- The mate of `f` is its transpose. -/
lemma mat_leftAdjointMate {X Y : Obj k} (f : X ⟶ Y) (i : (ᘁY).I) (j : (ᘁX).I) :
    mat (leftAdjointMate f) i j = mat f j i := by
  simp only [leftAdjointMate, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, mat_comp,
      mat_leftUnitor_inv, leftDual_I, Prod.ext_iff, punit_eq_left, mat_whiskerRight,
      mat_coevaluation, mul_ite, mul_one, mul_zero, mat_associator_hom, ite_and, mat_whiskerLeft,
      ite_mul, one_mul, zero_mul, mat_evaluation, mat_rightUnitor_hom, sum_tensor,
      Finset.sum_ite_irrel, Finset.sum_boole, Finset.filter_const, card_ite, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, card_unit, one_smul]

/-- The isomorphism `ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA` swaps the two coordinates. -/
lemma mat_leftDualTensorIso_hom (A B : Obj k) (i : (ᘁ(A ⊗ B)).I) (j : ((ᘁB) ⊗ (ᘁA)).I) :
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

/-- The permutation matrix of the identity is the identity. -/
lemma permIso_refl (X : Obj k) : (permIso (Equiv.refl X.I)).hom = 𝟙 X := rfl

/-- The isomorphism `ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA` is the swap permutation. -/
lemma leftDualTensorIso_eq (A B : Obj k) :
    leftDualTensorIso A B = permIso (Equiv.prodComm A.I B.I) :=
  Iso.ext (hom_ext fun i j => by
    rw [mat_leftDualTensorIso_hom, mat_permIso_hom]
    congr 1
    exact propext ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩)

/-- The pivotal structure `X → ᘁᘁX = X` is the identity matrix. -/
scoped instance pivotal : PivotalCategory (Obj k) where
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
      show _ = if a.2 = b.2 then (if a.1 = b.1 then (1 : k) else 0) else 0
      split_ifs <;> simp_all only

/-- The pivotal isomorphism is the identity matrix. -/
@[simp] lemma mat_pivot_hom (X : Obj k) (i j) : mat (pivot X).hom i j = if i = j then 1 else 0 :=
  rfl
/-- The inverse pivotal isomorphism is the identity matrix. -/
@[simp] lemma mat_pivot_inv (X : Obj k) (i j) : mat (pivot X).inv i j = if i = j then 1 else 0 :=
  rfl

/-- The loop through `f` closed on the left, `𝟙 → ᘁX ⊗ X → ᘁX ⊗ ᘁᘁX → 𝟙`, written out. -/
def ltr {X : Obj k} (f : X ⟶ X) : 𝟙_ (Obj k) ⟶ 𝟙_ (Obj k) :=
  η_ (ᘁX) X ≫ (ᘁX) ◁ (f ≫ (pivot X).hom) ≫ ε_ (ᘁ(ᘁX)) (ᘁX)

/-- The loop through `f` closed on the right, `𝟙 → ᘁᘁX ⊗ ᘁX → X ⊗ ᘁX → 𝟙`, written out. -/
def rtr {X : Obj k} (f : X ⟶ X) : 𝟙_ (Obj k) ⟶ 𝟙_ (Obj k) :=
  η_ (ᘁ(ᘁX)) (ᘁX) ≫ ((pivot X).inv ≫ f) ▷ (ᘁX) ≫ ε_ (ᘁX) X

/-- The left loop through `f` is the matrix trace `∑ᵢ fᵢᵢ`. -/
lemma mat_ltr {X : Obj k} (f : X ⟶ X) (u v) : mat (ltr f) u v = ∑ i, mat f i i := by
  simp only [ltr, whiskerLeft_comp, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerLeft, ite_mul, one_mul, zero_mul, mat_pivot_hom, mul_ite, mul_one, mul_zero,
      mat_evaluation, sum_tensor, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The right loop through `f` is the matrix trace `∑ᵢ fᵢᵢ`. -/
lemma mat_rtr {X : Obj k} (f : X ⟶ X) (u v) : mat (rtr f) u v = ∑ i, mat f i i := by
  simp only [rtr, comp_whiskerRight, Category.assoc, mat_comp, mat_coevaluation, leftDual_I,
      mat_whiskerRight, mat_pivot_inv, mul_ite, mul_one, mul_zero, mat_evaluation, sum_tensor,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]

/-- Hom spaces are finite-dimensional. -/
scoped instance finiteDimensional (X Y : Obj k) : FiniteDimensional k (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional k (Matrix X.I Y.I k))

/-- The matrix unit `E_{ij} : X → Y`. -/
def elem {X Y : Obj k} (i : X.I) (j : Y.I) : X ⟶ Y :=
  (fun a b => if a = i ∧ b = j then 1 else 0 : Matrix X.I Y.I k)

/-- Entries of the matrix unit `E_{ij}`. -/
@[simp] lemma mat_elem {X Y : Obj k} (i : X.I) (j : Y.I) (a b) :
    mat (elem i j) a b = if a = i ∧ b = j then 1 else 0 := rfl

/-- Both loops are the matrix trace, so they agree. -/
theorem ltr_eq_rtr {X : Obj k} (f : X ⟶ X) : ltr f = rtr f :=
  hom_ext fun u v => by rw [mat_ltr, mat_rtr]

/-- `End(𝟙) = k`: the map `c ↦ c • 𝟙` onto the `1 × 1` matrices is bijective. -/
theorem bijective_smul_id : Function.Bijective fun c : k => c • 𝟙 (𝟙_ (Obj k)) :=
  ⟨fun a b h => by
    simpa only [mat_smul, mat_id, ↓reduceIte, mul_one] using
      congrArg (fun f : 𝟙_ (Obj k) ⟶ 𝟙_ (Obj k) => mat f PUnit.unit PUnit.unit) h,
    fun f => ⟨mat f PUnit.unit PUnit.unit, hom_ext fun u v => by
      simp only [mat_smul, mat_id, unit_eq_iff, ↓reduceIte, mul_one]; rfl⟩⟩

/-- Left separation of the trace pairing: if `tr(f g) = 0` for every `g`, then `f = 0`
(take `g` a matrix unit `E_{ji}`: `tr(f E_{ji}) = f_{ij}`). -/
theorem eq_zero_of_ltr_comp_left {A B : Obj k} (f : A ⟶ B) (hf : ∀ g : B ⟶ A, ltr (f ≫ g) = 0) :
    f = 0 :=
  hom_ext fun i j => by
    have h : ltr (f ≫ elem j i) = 0 := hf _
    simpa only [mat_zero, mat_ltr, mat_comp, mat_elem, ite_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] using congrArg (fun h => mat h PUnit.unit PUnit.unit) h

/-- Right separation of the trace pairing: if `tr(f g) = 0` for every `f`, then `g = 0`. -/
theorem eq_zero_of_ltr_comp_right {A B : Obj k} (g : B ⟶ A) (hg : ∀ f : A ⟶ B, ltr (f ≫ g) = 0) :
    g = 0 :=
  hom_ext fun j i => by
    have h : ltr (elem i j ≫ g) = 0 := hg _
    simpa only [mat_zero, mat_ltr, mat_comp, mat_elem, ite_and, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero] using congrArg (fun h => mat h PUnit.unit PUnit.unit) h

/-- The trace is multiplicative under `⊗`: `tr(f ⊗ g) = tr(f) tr(g)` (Kronecker product). -/
theorem ltr_tensorHom {X Y : Obj k} (f : X ⟶ X) (g : Y ⟶ Y) : ltr (f ⊗ₘ g) = ltr f ≫ ltr g :=
  hom_ext fun u v => by
    rw [mat_ltr, mat_comp, sum_unit, mat_ltr, mat_ltr, sum_tensor, Finset.sum_mul_sum]
    rfl

/-- `Hom(k^I, k^J)` has dimension `|I| |J|`. -/
lemma finrank_hom (X Y : Obj k) :
    Module.finrank k (X ⟶ Y) = Fintype.card X.I * Fintype.card Y.I := by
  have h := Module.finrank_matrix k k X.I Y.I
  simp only [Module.finrank_self, mul_one] at h
  exact h

/-- The plane `k²`, indexed by `Fin 2`. -/
def plane : Obj k := ⟨Fin 2⟩

/-- `End(k²)` has dimension `4`. -/
theorem finrank_end_plane : Module.finrank k ((plane : Obj k) ⟶ plane) = 4 := by
  rw [finrank_hom]; rfl

/-- The trace of the identity of `k^n` is `n`. -/
theorem ltr_id_fin (n : ℕ) : ltr (𝟙 (⟨Fin n⟩ : Obj k)) = (n : k) • 𝟙 (𝟙_ (Obj k)) :=
  hom_ext fun u v => by
    simp only [mat_ltr, mat_id, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mat_smul, unit_eq_iff]

end Canon.Models.KMatVec
