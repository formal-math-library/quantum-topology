import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.Semisimple

/-!
# Lines graded by a group, braided by a bicharacter

For a field `k` and a bicharacter `b` of a commutative group `G` with values in `kˣ`, a linear
category with one one-dimensional simple object in each degree, tensor product multiplying
degrees and braiding `b x y` between the degrees `x` and `y`. An even quadratic refinement of `b`
makes it a ribbon category, and the dimensions are computed. The sign bicharacters of super
vector spaces and of the three-fermion category are examples.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.Test

/-- An object: a degree. -/
structure BicharacterLine {G : Type} [CommGroup G] (k : Type) [Field k] (b : G →* G →* kˣ) where
  /-- The degree. -/
  degree : G

namespace BicharacterLine

variable {k : Type} [Field k] {G : Type} [CommGroup G] {b : G →* G →* kˣ}

/-- Morphisms are scalars, zero between different degrees. -/
def homSubmodule (X Y : BicharacterLine k b) : Submodule k k where
  carrier := {x | X.degree ≠ Y.degree → x = 0}
  add_mem' hx hy h := by simp [hx h, hy h]
  zero_mem' _ := rfl
  smul_mem' c x hx h := by simp [hx h]

instance category : Category (BicharacterLine k b) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, fun h => absurd rfl h⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.degree = Y.degree
    · simp [g.2 (fun e => h (hXY.trans e))]
    · simp [f.2 hXY]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

@[ext]
theorem hom_ext {X Y : BicharacterLine k b} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] theorem id_val (X : BicharacterLine k b) : (𝟙 X : X ⟶ X).1 = 1 := rfl

@[simp]
theorem comp_val {X Y Z : BicharacterLine k b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 * g.1 :=
  rfl

instance preadditive : Preadditive (BicharacterLine k b) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ _ _ _ := hom_ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (mul_add _ _ _)

instance linear : Linear k (BicharacterLine k b) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ _ _ _ := hom_ext (mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (mul_left_comm _ _ _)

@[simp] theorem add_val {X Y : BicharacterLine k b} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem neg_val {X Y : BicharacterLine k b} (f : X ⟶ Y) : (-f).1 = -f.1 := rfl

@[simp]
theorem smul_val {X Y : BicharacterLine k b} (r : k) (f : X ⟶ Y) : (r • f).1 = r * f.1 :=
  rfl

@[simp] theorem zero_val (X Y : BicharacterLine k b) : (0 : X ⟶ Y).1 = 0 := rfl

/-- The isomorphism given by a nonzero scalar between objects of equal degree. -/
@[simps]
def scalarIso {X Y : BicharacterLine k b} (h : X.degree = Y.degree) (u : kˣ) : X ≅ Y where
  hom := ⟨u, fun e => absurd h e⟩
  inv := ⟨↑u⁻¹, fun e => absurd h.symm e⟩
  hom_inv_id := hom_ext u.mul_inv
  inv_hom_id := hom_ext u.inv_mul

/-- Isomorphic objects have equal degrees. -/
theorem degree_eq_of_iso {X Y : BicharacterLine k b} (e : X ≅ Y) : X.degree = Y.degree := by
  by_contra h
  have h' : e.hom.1 * e.inv.1 = 1 := congrArg Subtype.val e.hom_inv_id
  rw [e.hom.2 h, zero_mul] at h'
  exact zero_ne_one h'

@[simps]
instance monoidalStruct : MonoidalCategoryStruct (BicharacterLine k b) where
  tensorObj X Y := ⟨X.degree * Y.degree⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.degree * ·) e)⟩
  whiskerRight f Z := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Z.degree) e)⟩
  tensorHom {X Y Z W} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.degree = Y.degree
    · simp [g.2 (fun e => h (by simp [hXY, e]))]
    · simp [f.2 hXY]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := scalarIso (mul_assoc _ _ _) 1
  leftUnitor X := scalarIso (one_mul _) 1
  rightUnitor X := scalarIso (mul_one _) 1

instance monoidal : MonoidalCategory (BicharacterLine k b) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext (by simp))
    (id_tensorHom := fun _ _ _ _ => hom_ext (by simp))
    (tensorHom_id := fun _ _ => hom_ext (by simp))
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext (by simp [mul_mul_mul_comm]))
    (associator_naturality := fun _ _ _ => hom_ext (by simp [mul_assoc]))
    (leftUnitor_naturality := fun _ => hom_ext (by simp))
    (rightUnitor_naturality := fun _ => hom_ext (by simp))
    (pentagon := fun _ _ _ _ => hom_ext (by simp))
    (triangle := fun _ _ => hom_ext (by simp))

instance monoidalPreadditive : MonoidalPreadditive (BicharacterLine k b) where
  whiskerLeft_zero := hom_ext rfl
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext rfl
  add_whiskerRight _ _ := hom_ext rfl

instance monoidalLinear : MonoidalLinear k (BicharacterLine k b) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext rfl
  smul_whiskerRight _ _ _ _ _ := hom_ext rfl

theorem scalar_natural {X Y : BicharacterLine k b} (f : X ⟶ Y) (g : G → k) :
    f.1 * g Y.degree = g X.degree * f.1 := by
  by_cases h : X.degree = Y.degree
  · rw [h, mul_comm]
  · simp [f.2 h]

instance braided : BraidedCategory (BicharacterLine k b) where
  braiding X Y := scalarIso (mul_comm X.degree Y.degree) (b X.degree Y.degree)
  braiding_naturality_right X {Y Z} f := hom_ext <| by
    simpa using scalar_natural f fun y => (b X.degree y : k)
  braiding_naturality_left {X Y} f Z := hom_ext <| by
    simpa using scalar_natural f fun y => (b y Z.degree : k)
  hexagon_forward _ _ _ := hom_ext (by simp)
  hexagon_reverse _ _ _ := hom_ext (by simp; exact mul_comm _ _)

@[simp]
theorem braiding_hom_val (X Y : BicharacterLine k b) :
    (β_ X Y).hom.1 = b X.degree Y.degree :=
  rfl

instance simple (X : BicharacterLine k b) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      have := congrArg Subtype.val (IsIso.inv_hom_id f)
      simp [h] at this
    · intro h
      have hf : f.1 ≠ 0 := fun e => h (hom_ext e)
      have hd : Y.degree = X.degree := by_contra fun e => hf (f.2 e)
      refine ⟨⟨(scalarIso hd (Units.mk0 _ hf)).inv, ?_, ?_⟩⟩ <;> ext <;> simp [hf]

/-- The classes of simple objects are the degrees. -/
noncomputable def simpleClassEquiv : SimpleClass (BicharacterLine k b) ≃ G where
  toFun s := s.rep.degree
  invFun x := SimpleClass.mk ⟨x⟩
  left_inv s := SimpleClass.mk_rep s
  right_inv x := degree_eq_of_iso (SimpleClass.rep_mk (⟨x⟩ : BicharacterLine k b)).some

/-- The object of inverse degree is a dual. -/
@[instance_reducible]
def pairing (X : BicharacterLine k b) : ExactPairing X ⟨X.degree⁻¹⟩ where
  coevaluation' := (scalarIso (X := 𝟙_ (BicharacterLine k b)) (Y := X ⊗ ⟨X.degree⁻¹⟩)
    (by simp) 1).hom
  evaluation' := (scalarIso (X := (⟨X.degree⁻¹⟩ : BicharacterLine k b) ⊗ X)
    (Y := 𝟙_ (BicharacterLine k b)) (by simp) 1).hom
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

instance rightRigid : RightRigidCategory (BicharacterLine k b) where
  rightDual X := @HasRightDual.mk _ _ _ X ⟨X.degree⁻¹⟩ (pairing X)

@[simp]
theorem rightDual_degree (X : BicharacterLine k b) : Xᘁ.degree = X.degree⁻¹ :=
  rfl

@[simp]
theorem coevaluation_val (X : BicharacterLine k b) : (η_ X Xᘁ).1 = 1 :=
  Units.val_one

@[simp]
theorem evaluation_val (X : BicharacterLine k b) : (ε_ X Xᘁ).1 = 1 :=
  Units.val_one

@[simp]
theorem rightAdjointMate_val {X Y : BicharacterLine k b} (f : X ⟶ Y) : fᘁ.1 = f.1 := by
  simp [rightAdjointMate]

@[simp]
theorem drinfeldMorphism_val (X : BicharacterLine k b) :
    (drinfeldMorphism X).1 = b X.degree X.degree⁻¹ := by
  simp [drinfeldMorphism]

/-- An even quadratic refinement of the bicharacter gives a twist. -/
@[instance_reducible]
def ribbonOfQuadratic (θ : G → kˣ) (quadratic : ∀ x y, θ (x * y) = b x y * b y x * (θ x * θ y))
    (even : ∀ x, θ x⁻¹ = θ x) : RibbonCategory (BicharacterLine k b) where
  twist X := scalarIso rfl (θ X.degree)
  twist_naturality f := hom_ext <| by simpa using scalar_natural f fun x => (θ x : k)
  twist_tensor X Y := hom_ext (by simp [quadratic, mul_assoc])
  twist_rightDual X := hom_ext (by simp [even])

@[simp]
theorem ribbonOfQuadratic_twist_val (θ : G → kˣ)
    (quadratic : ∀ x y, θ (x * y) = b x y * b y x * (θ x * θ y))
    (even : ∀ x, θ x⁻¹ = θ x) (X : BicharacterLine k b) :
    ((ribbonOfQuadratic θ quadratic even).twist X).hom.1 = θ X.degree :=
  rfl

/-- The dimension of an object is its twist times the value of the bicharacter at its degree and
the inverse degree. -/
theorem catDim_val (r : RibbonCategory (BicharacterLine k b)) (X : BicharacterLine k b) :
    (catDim X).1 = (r.twist X).hom.1 * b X.degree X.degree⁻¹ := by
  simp [catDim, leftQuantumTrace, PivotalCategory.pivotalIso, RibbonCategory.pivotalIso]

end BicharacterLine

/-- Powers of `-1` depend on the parity of the exponent alone. -/
theorem neg_one_pow_congr {k : Type} [Field k] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : kˣ) ^ m = (-1) ^ n := by
  rw [← Nat.mod_add_div m 2, ← Nat.mod_add_div n 2, h]
  simp [pow_add, pow_mul]

/-- The bicharacter `(x, y) ↦ (-1) ^ B x y` of a biadditive form with values in `ZMod 2`. -/
def signBicharacter (k : Type) [Field k] {A : Type} [AddCommGroup A] (B : A → A → ZMod 2)
    (add_left : ∀ x y z, B (x + y) z = B x z + B y z)
    (add_right : ∀ x y z, B x (y + z) = B x y + B x z) :
    Multiplicative A →* Multiplicative A →* kˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => (-1) ^ (B x.toAdd y.toAdd).val) fun y z => by
      rw [← pow_add]
      apply neg_one_pow_congr
      rw [toAdd_mul, add_right, ZMod.val_add, Nat.mod_mod])
    fun x y => by
      refine MonoidHom.ext fun z => ?_
      change (-1 : kˣ) ^ (B (x * y).toAdd z.toAdd).val =
        (-1) ^ (B x.toAdd z.toAdd).val * (-1) ^ (B y.toAdd z.toAdd).val
      rw [← pow_add]
      apply neg_one_pow_congr
      rw [toAdd_mul, add_left, ZMod.val_add, Nat.mod_mod]

/-- The sign pairing on two elements: the skeleton of super vector spaces. -/
def superSign (k : Type) [Field k] : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* kˣ :=
  signBicharacter k (· * ·) (fun _ _ _ => add_mul _ _ _) fun _ _ _ => mul_add _ _ _

/-- The pairing on `ℤ/2 × ℤ/2` whose diagonal is `-1` away from zero: the skeleton of the
three-fermion category. -/
def threeFermionSign (k : Type) [Field k] :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) →* kˣ :=
  signBicharacter k (fun x y => x.1 * y.1 + x.2 * y.2 + x.1 * y.2)
    (by decide) (by decide)

theorem superSign_mul_swap {k : Type} [Field k] (x y : Multiplicative (ZMod 2)) :
    superSign k x y * superSign k y x = 1 := by
  change (-1 : kˣ) ^ (x.toAdd * y.toAdd).val * (-1) ^ (y.toAdd * x.toAdd).val = 1
  rw [mul_comm y.toAdd, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The pairing on `ℤ/2 × ℤ/2` of two copies of super vector spaces. -/
def doubleSuperSign (k : Type) [Field k] :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) →* kˣ :=
  signBicharacter k (fun x y => x.1 * y.1 + x.2 * y.2) (by decide) (by decide)

theorem doubleSuperSign_mul_swap {k : Type} [Field k] (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    doubleSuperSign k x y * doubleSuperSign k y x = 1 := by
  change (-1 : kˣ) ^ (x.toAdd.1 * y.toAdd.1 + x.toAdd.2 * y.toAdd.2).val *
    (-1) ^ (y.toAdd.1 * x.toAdd.1 + y.toAdd.2 * x.toAdd.2).val = 1
  rw [mul_comm y.toAdd.1, mul_comm y.toAdd.2, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The twist of super vector spaces that is `-1` on the odd line, so that its dimension is one. -/
@[instance_reducible]
def superTwist (k : Type) [Field k] : RibbonCategory (BicharacterLine k (superSign k)) :=
  BicharacterLine.ribbonOfQuadratic (fun x => superSign k x x)
    (fun x y => by
      simp [mul_comm, mul_left_comm])
    (fun x => by simp)

/-- The trivial twist on super vector spaces, for which the odd line has dimension `-1`. -/
@[instance_reducible]
def trivialTwist (k : Type) [Field k] : RibbonCategory (BicharacterLine k (superSign k)) :=
  BicharacterLine.ribbonOfQuadratic (fun _ => 1)
    (fun x y => by rw [one_mul, mul_one, superSign_mul_swap])
    (fun _ => rfl)

end Canon.Test
