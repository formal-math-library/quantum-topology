/-
Two lines with a square-zero morphism of odd degree between them.
-/
import Canon.ModifiedTrace
import Canon.TensorCat.Pivotal
import Canon.TensorCat.PartialTrace
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Two lines with a square-zero morphism of odd degree

The category `RelativeModular.ShiftedLine` has the elements of `ℤ/2` as objects; the morphisms
`x ⟶ y` are the homogeneous dual numbers over `ℚ` of degree `y - x`, where `ε` has degree one,
composed and tensored by multiplication.  It is a rigid linear monoidal category with the
trivial pivotal structure in which both objects have scalar endomorphisms and are not
isomorphic, and nevertheless `ε` is a non-zero morphism between them.

## Main results

* `RelativeModular.ShiftedLine.isSimple`: the endomorphisms of both objects are the scalars.
* `RelativeModular.ShiftedLine.shift_ne_zero`, `RelativeModular.ShiftedLine.isEmpty_iso`: the
  two objects are not isomorphic and have a non-zero morphism between them.
* `RelativeModular.ShiftedLine.val_partialTrace`: the partial traces do not change values.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

/-- The objects: the elements of `ℤ/2`. -/
structure ShiftedLine where
  /-- The element of `ℤ/2`. -/
  deg : ZMod 2

namespace ShiftedLine

open DualNumber TrivSqZeroExt

/-- The dual numbers over `ℚ` that are homogeneous of degree `s`. -/
def piece (s : ZMod 2) : Submodule ℚ (DualNumber ℚ) where
  carrier := {c | if s = 0 then c.snd = 0 else c.fst = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    split_ifs at * <;> simp_all
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at *
    split_ifs at * <;> simp_all

theorem mem_piece {s : ZMod 2} {c : DualNumber ℚ} :
    c ∈ piece s ↔ if s = 0 then c.snd = 0 else c.fst = 0 := Iff.rfl

theorem one_mem_piece {s : ZMod 2} (h : s = 0) : (1 : DualNumber ℚ) ∈ piece s := by
  simp [mem_piece, h]

theorem mul_mem_piece {s t : ZMod 2} {a b : DualNumber ℚ} (ha : a ∈ piece s) (hb : b ∈ piece t) :
    a * b ∈ piece (s + t) := by
  have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h2 s with rfl | rfl <;> rcases h2 t with rfl | rfl <;>
    simp_all +decide [mem_piece]

/-- The morphisms: homogeneous dual numbers of the degree that source and target differ by. -/
def Hom (x y : ShiftedLine) : Type := piece (y.deg - x.deg)

instance : Category ShiftedLine where
  Hom := Hom
  id x := ⟨1, one_mem_piece (sub_self _)⟩
  comp {x y z} f g := ⟨f.1 * g.1, by
    have h := mul_mem_piece f.2 g.2
    rwa [add_comm, sub_add_sub_cancel] at h⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The dual number of a morphism. -/
def val {x y : ShiftedLine} (f : x ⟶ y) : DualNumber ℚ := f.1

@[ext] theorem hom_ext {x y : ShiftedLine} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  Subtype.ext h

@[simp] theorem val_id (x : ShiftedLine) : val (𝟙 x) = 1 := rfl

@[simp] theorem val_comp {x y z : ShiftedLine} (f : x ⟶ y) (g : y ⟶ z) :
    val (f ≫ g) = val f * val g := rfl

instance : Preadditive ShiftedLine where
  homGroup x y := inferInstanceAs (AddCommGroup (piece (y.deg - x.deg)))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

instance : Linear ℚ ShiftedLine where
  homModule x y := inferInstanceAs (Module ℚ (piece (y.deg - x.deg)))
  smul_comp _ _ _ _ _ _ := Subtype.ext (smul_mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (mul_smul_comm _ _ _)

@[simp] theorem val_zero (x y : ShiftedLine) : val (0 : x ⟶ y) = 0 := rfl

@[simp] theorem val_add {x y : ShiftedLine} (f g : x ⟶ y) : val (f + g) = val f + val g := rfl

@[simp] theorem val_smul {x y : ShiftedLine} (c : ℚ) (f : x ⟶ y) : val (c • f) = c • val f := rfl

/-- The isomorphism of value one between equal objects. -/
def isoOfEq {x y : ShiftedLine} (h : x.deg = y.deg) : x ≅ y where
  hom := ⟨1, one_mem_piece (by rw [h, sub_self])⟩
  inv := ⟨1, one_mem_piece (by rw [h, sub_self])⟩
  hom_inv_id := Subtype.ext (one_mul _)
  inv_hom_id := Subtype.ext (one_mul _)

@[simp] theorem val_isoOfEq_hom {x y : ShiftedLine} (h : x.deg = y.deg) :
    val (isoOfEq h).hom = 1 := rfl

@[simp] theorem val_isoOfEq_inv {x y : ShiftedLine} (h : x.deg = y.deg) :
    val (isoOfEq h).inv = 1 := rfl

instance : MonoidalCategoryStruct ShiftedLine where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x {y₁ y₂} f := ⟨val f, by
    show val f ∈ piece ((x.deg + y₂.deg) - (x.deg + y₁.deg))
    rw [add_sub_add_left_eq_sub]
    exact f.2⟩
  whiskerRight {x₁ x₂} f y := ⟨val f, by
    show val f ∈ piece ((x₂.deg + y.deg) - (x₁.deg + y.deg))
    rw [add_sub_add_right_eq_sub]
    exact f.2⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨val f * val g, by
    show val f * val g ∈ piece ((y₁.deg + y₂.deg) - (x₁.deg + x₂.deg))
    rw [add_sub_add_comm]
    exact mul_mem_piece f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfEq (add_assoc _ _ _)
  leftUnitor _ := isoOfEq (zero_add _)
  rightUnitor _ := isoOfEq (add_zero _)

@[simp] theorem deg_tensorObj (x y : ShiftedLine) : (x ⊗ y).deg = x.deg + y.deg := rfl

@[simp] theorem deg_tensorUnit : (𝟙_ ShiftedLine).deg = 0 := rfl

@[simp] theorem val_whiskerLeft (x : ShiftedLine) {y₁ y₂ : ShiftedLine} (f : y₁ ⟶ y₂) :
    val (x ◁ f) = val f := rfl

@[simp] theorem val_whiskerRight {x₁ x₂ : ShiftedLine} (f : x₁ ⟶ x₂) (y : ShiftedLine) :
    val (f ▷ y) = val f := rfl

@[simp] theorem val_tensorHom {x₁ y₁ x₂ y₂ : ShiftedLine} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    val (f ⊗ₘ g) = val f * val g := rfl

@[simp] theorem val_associator_hom (x y z : ShiftedLine) : val (α_ x y z).hom = 1 := rfl

@[simp] theorem val_associator_inv (x y z : ShiftedLine) : val (α_ x y z).inv = 1 := rfl

@[simp] theorem val_leftUnitor_hom (x : ShiftedLine) : val (λ_ x).hom = 1 := rfl

@[simp] theorem val_leftUnitor_inv (x : ShiftedLine) : val (λ_ x).inv = 1 := rfl

@[simp] theorem val_rightUnitor_hom (x : ShiftedLine) : val (ρ_ x).hom = 1 := rfl

@[simp] theorem val_rightUnitor_inv (x : ShiftedLine) : val (ρ_ x).inv = 1 := rfl

instance : MonoidalCategory ShiftedLine where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id x y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp; ring)
  whiskerLeft_id x y := hom_ext (by simp)
  id_whiskerRight x y := hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp; ring)
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon w x y z := hom_ext (by simp)
  triangle x y := hom_ext (by simp)

instance : MonoidalPreadditive ShiftedLine where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

instance : MonoidalLinear ℚ ShiftedLine where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp)

instance (x : ShiftedLine) : ExactPairing x (⟨-x.deg⟩ : ShiftedLine) where
  coevaluation' := (isoOfEq (add_neg_cancel x.deg).symm).hom
  evaluation' := (isoOfEq (neg_add_cancel x.deg)).hom
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

instance : RightRigidCategory ShiftedLine where
  rightDual x := { rightDual := ⟨-x.deg⟩ }

@[simp] theorem deg_rightDual (x : ShiftedLine) : (xᘁ : ShiftedLine).deg = -x.deg := rfl

@[simp] theorem val_coevaluation (x : ShiftedLine) : val (η_ x xᘁ) = 1 := rfl

@[simp] theorem val_evaluation (x : ShiftedLine) : val (ε_ x xᘁ) = 1 := rfl

/-- The dual of a morphism has the same value. -/
@[simp] theorem val_rightAdjointMate {x y : ShiftedLine} (f : x ⟶ y) : val (fᘁ) = val f := by
  simp [rightAdjointMate]

/-- The coevaluation of a tensor product has value one. -/
theorem val_coevaluation_tensor (x y : ShiftedLine) :
    val (η_ (x ⊗ y) ((yᘁ : ShiftedLine) ⊗ (xᘁ : ShiftedLine))) = 1 := by
  rw [show η_ (x ⊗ y) ((yᘁ : ShiftedLine) ⊗ (xᘁ : ShiftedLine)) =
    η_ x (xᘁ : ShiftedLine) ⊗≫ (x ◁ η_ y (yᘁ : ShiftedLine)) ▷ (xᘁ : ShiftedLine) ⊗≫ 𝟙 _
    from rfl]
  simp [monoidalComp]

/-- The evaluation of a tensor product has value one. -/
theorem val_evaluation_tensor (x y : ShiftedLine) :
    val (ε_ (x ⊗ y) ((yᘁ : ShiftedLine) ⊗ (xᘁ : ShiftedLine))) = 1 := by
  rw [show ε_ (x ⊗ y) ((yᘁ : ShiftedLine) ⊗ (xᘁ : ShiftedLine)) =
    𝟙 _ ⊗≫ (yᘁ : ShiftedLine) ◁ (ε_ x (xᘁ : ShiftedLine) ▷ y) ⊗≫ ε_ y (yᘁ : ShiftedLine)
    from rfl]
  simp [monoidalComp]

/-- The comparison of double duals of a tensor product has value one. -/
theorem val_doubleDualTensorHom (x y : ShiftedLine) : val (doubleDualTensorHom x y) = 1 := by
  simp [doubleDualTensorHom, rightDualTensorIso, rightDualIso, rightAdjointMate,
    val_coevaluation_tensor, val_evaluation_tensor]

/-- The trivial pivotal structure. -/
@[reducible] def trivialPivotal : PivotalCategoryB ShiftedLine where
  pivotalIso x := isoOfEq (by simp)
  pivotalIso_naturality f := hom_ext (by simp)
  pivotalIso_tensor x y := hom_ext (by simp [val_doubleDualTensorHom])

/-- The trivial pivotal isomorphism has value one. -/
@[simp] theorem val_pivotalIso_hom (x : ShiftedLine) :
    val (@PivotalCategoryB.pivotalIso _ _ _ _ trivialPivotal x).hom = 1 := rfl

/-- The inverse trivial pivotal isomorphism has value one. -/
@[simp] theorem val_pivotalIso_inv (x : ShiftedLine) :
    val (@PivotalCategoryB.pivotalIso _ _ _ _ trivialPivotal x).inv = 1 := rfl

/-- For the trivial pivotal structure the partial traces do not change values. -/
theorem val_partialTrace {x y : ShiftedLine} (f : x ⊗ y ⟶ x ⊗ y) :
    letI := trivialPivotal
    val (TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f) = val f ∧
      val (TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f) = val f := by
  let _ := trivialPivotal
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, PivotalCategoryB.partialTraceMinus_eq_ptrLeft]
  simp [PivotalCategoryB.ptrRight, PivotalCategoryB.ptrLeft, Pivotal.rightPartialTrace,
    Pivotal.leftPartialTrace, PivotalCategoryB.leftDualPairing_evaluation,
    PivotalCategoryB.leftDualPairing_coevaluation]

/-- The endomorphisms of both objects are the scalars. -/
theorem isSimple (x : ShiftedLine) : ModifiedTrace.IsSimple ℚ x := by
  refine ⟨fun a c h => ?_, fun f => ⟨(val f).fst, hom_ext ?_⟩⟩
  · simpa using congrArg (fun g => (val g).fst) h
  · have h : (val f).snd = 0 := by
      have h : val f ∈ piece (x.deg - x.deg) := f.2
      rw [sub_self, mem_piece, if_pos rfl] at h
      exact h
    ext <;> simp [h]

/-- Every object is a direct sum of itself alone. -/
theorem exists_bicone_self (x : ShiftedLine) :
    ∃ c : Bicone (fun _ : Fin 1 => x), c.pt = x ∧ Nonempty c.IsBilimit :=
  ⟨{ pt := x, π := fun _ => 𝟙 _, ι := fun _ => 𝟙 _,
     ι_π := fun j j' => by simp [Subsingleton.elim j j'] }, rfl,
    ⟨isBilimitOfTotal _ (by simp)⟩⟩

/-- The morphism `ε` from the even to the odd object. -/
def shift : (⟨0⟩ : ShiftedLine) ⟶ ⟨1⟩ := ⟨DualNumber.eps, by simp [mem_piece]⟩

/-- The morphism `ε` is not zero. -/
theorem shift_ne_zero : shift ≠ 0 := fun h => by
  have h1 := congrArg (fun g => (val g).snd) h
  simp only [val_zero, snd_zero] at h1
  exact one_ne_zero (α := ℚ) h1

/-- The even and the odd object are not isomorphic. -/
theorem isEmpty_iso : IsEmpty ((⟨0⟩ : ShiftedLine) ≅ ⟨1⟩) := ⟨fun e => by
  have h : (val e.hom).fst = 0 := by
    have h : val e.hom ∈ piece (1 - 0) := e.hom.2
    rw [mem_piece, if_neg (by decide)] at h
    exact h
  have h1 := congrArg (fun g => (val g).fst) e.hom_inv_id
  simp only [val_comp, val_id, fst_mul, fst_one, h, zero_mul] at h1
  exact zero_ne_one h1⟩

end ShiftedLine

end

end RelativeModular
