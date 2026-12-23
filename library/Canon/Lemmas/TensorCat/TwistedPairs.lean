import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# A rigid monoidal category with swapped endomorphisms

The category `TensorCat.TwistedPairs` has two objects, the elements of the group of order two. It has
no morphisms between distinct objects, and the endomorphisms of each object are the pairs of
booleans, composed by componentwise conjunction. Tensoring on the left with the odd object
exchanges the two components of a morphism. So tensoring an endomorphism with the identity of an
object on the left and on the right can give different results.

## Main definitions

* `TensorCat.TwistedPairs`, with its category, monoidal and right rigid structures.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- An object: an element of the group of order two. -/
structure TwistedPairs : Type where
  /-- Whether the object is the odd one. -/
  odd : Bool

namespace TwistedPairs

/-- A morphism: a pair of booleans, between equal objects. -/
@[ext]
structure Hom (a b : TwistedPairs) : Type where
  /-- The pair of booleans. -/
  val : Bool × Bool
  eq : a = b

/-- The composite of two pairs: the componentwise conjunction. -/
def mul (p q : Bool × Bool) : Bool × Bool :=
  (p.1 && q.1, p.2 && q.2)

/-- The action of an object on pairs: the odd object exchanges the components. -/
def act (a : TwistedPairs) (p : Bool × Bool) : Bool × Bool :=
  if a.odd then p.swap else p

instance category : Category TwistedPairs where
  Hom := Hom
  id _ := ⟨(true, true), rfl⟩
  comp f g := ⟨mul f.val g.val, f.eq.trans g.eq⟩
  id_comp _ := Hom.ext (by simp [mul])
  comp_id _ := Hom.ext (by simp [mul])
  assoc _ _ _ := Hom.ext (by simp [mul, Bool.and_assoc])

/-- Morphisms with equal pairs are equal. -/
@[ext]
theorem hom_ext {a b : TwistedPairs} {f g : a ⟶ b} (h : f.val = g.val) : f = g :=
  Hom.ext h

@[simp]
theorem id_val (a : TwistedPairs) : (𝟙 a : a ⟶ a).val = (true, true) :=
  rfl

@[simp]
theorem comp_val {a b c : TwistedPairs} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = mul f.val g.val :=
  rfl

/-- The isomorphism with trivial pair between equal objects. -/
def isoOfEq {a b : TwistedPairs} (h : a = b) : a ≅ b where
  hom := ⟨(true, true), h⟩
  inv := ⟨(true, true), h.symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The sum of two objects. -/
def add (a b : TwistedPairs) : TwistedPairs :=
  ⟨xor a.odd b.odd⟩

instance monoidalCategoryStruct : MonoidalCategoryStruct TwistedPairs where
  tensorObj := add
  whiskerLeft a _ _ f := ⟨act a f.val, congrArg (add a) f.eq⟩
  whiskerRight f b := ⟨f.val, congrArg (add · b) f.eq⟩
  tensorHom {a _ _ _} f g := ⟨mul f.val (act a g.val), congrArg₂ add f.eq g.eq⟩
  tensorUnit := ⟨false⟩
  associator a b c := isoOfEq (congrArg TwistedPairs.mk (Bool.xor_assoc a.odd b.odd c.odd))
  leftUnitor a := isoOfEq (congrArg TwistedPairs.mk (Bool.false_xor a.odd))
  rightUnitor a := isoOfEq (congrArg TwistedPairs.mk (Bool.xor_false a.odd))

@[simp]
theorem whiskerLeft_val (a : TwistedPairs) {b c : TwistedPairs} (f : b ⟶ c) :
    (a ◁ f).val = act a f.val :=
  rfl

@[simp]
theorem whiskerRight_val {a b : TwistedPairs} (f : a ⟶ b) (c : TwistedPairs) :
    (f ▷ c).val = f.val :=
  rfl

@[simp]
theorem tensorHom_val {a b c d : TwistedPairs} (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊗ₘ g).val = mul f.val (act a g.val) :=
  rfl

@[simp]
theorem associator_hom_val (a b c : TwistedPairs) : (α_ a b c).hom.val = (true, true) :=
  rfl

@[simp]
theorem leftUnitor_hom_val (a : TwistedPairs) : (λ_ a).hom.val = (true, true) :=
  rfl

@[simp]
theorem rightUnitor_hom_val (a : TwistedPairs) : (ρ_ a).hom.val = (true, true) :=
  rfl

/-- The action of a sum is the composite of the actions. -/
theorem act_add (a b : TwistedPairs) (p : Bool × Bool) : act (a ⊗ b) p = act a (act b p) := by
  obtain ⟨_ | _⟩ := a <;> obtain ⟨_ | _⟩ := b <;> rfl

/-- The action respects composition. -/
theorem act_mul (a : TwistedPairs) (p q : Bool × Bool) :
    act a (mul p q) = mul (act a p) (act a q) := by
  obtain ⟨_ | _⟩ := a <;> rfl

theorem mul_assoc' (p q r : Bool × Bool) : mul (mul p q) r = mul p (mul q r) := by
  simp [mul, Bool.and_assoc]

theorem mul_left_comm' (p q r : Bool × Bool) : mul p (mul q r) = mul q (mul p r) := by
  simp [mul, Bool.and_left_comm]

theorem mul_true (p : Bool × Bool) : mul p (true, true) = p := by
  simp [mul]

theorem true_mul (p : Bool × Bool) : mul (true, true) p = p := by
  simp [mul]

instance monoidalCategory : MonoidalCategory TwistedPairs where
  tensorHom_def {a b c d} f g := by
    obtain ⟨p, rfl⟩ := f
    rfl
  id_tensorHom_id a b := by
    obtain ⟨_ | _⟩ := a <;> rfl
  tensorHom_comp_tensorHom := by
    intro a _ _ _ _ _ f g h i
    obtain ⟨p, rfl⟩ := f
    exact hom_ext (by simp [act_mul, mul_assoc', mul_left_comm'])
  whiskerLeft_id a b := by
    obtain ⟨_ | _⟩ := a <;> rfl
  id_whiskerRight a b := rfl
  associator_naturality := by
    intro a b c _ _ _ f g h
    exact hom_ext (by simp [act_add, act_mul, mul_assoc', mul_true, true_mul])
  leftUnitor_naturality := by
    intro a _ f
    exact hom_ext (by simp [act, tensorUnit, mul_true, true_mul])
  rightUnitor_naturality := by
    intro a _ f
    exact hom_ext (by simp [mul_true, true_mul])
  pentagon := by
    rintro ⟨_ | _⟩ b c d <;> rfl
  triangle := by
    rintro ⟨_ | _⟩ b <;> rfl

/-- Every object is paired with itself. -/
@[instance_reducible]
def exactPairing (a : TwistedPairs) : ExactPairing a a where
  coevaluation' := ⟨(true, true), congrArg TwistedPairs.mk (Bool.xor_self a.odd).symm⟩
  evaluation' := ⟨(true, true), congrArg TwistedPairs.mk (Bool.xor_self a.odd)⟩
  coevaluation_evaluation' := by
    obtain ⟨_ | _⟩ := a <;> rfl
  evaluation_coevaluation' := by
    obtain ⟨_ | _⟩ := a <;> rfl

instance rightRigidCategory : RightRigidCategory TwistedPairs where
  rightDual a := { rightDual := a, exact := exactPairing a }

end TwistedPairs

end TensorCat
