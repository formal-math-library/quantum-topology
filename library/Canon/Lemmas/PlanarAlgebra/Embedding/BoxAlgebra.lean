/-
The algebra of boxes with as many input as output strings.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Act
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The algebra of `n` strings

In a subfactor calculus the boxes with `n` unshaded-side output points and `n` input points form
a finite-dimensional star algebra under composition and reflection.  Closing all strings gives a
trace, which is positive on every non-zero `star x * x`.
-/

noncomputable section

namespace PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SubfactorCalculus

variable (K : SubfactorCalculus W) {n : ℕ}

/-- The boxes that map `n` strings to `n` strings, the region on the left being unshaded. -/
def EndBox (n : ℕ) : Type _ := ↥(K.gr false (n + n))

namespace EndBox

instance : AddCommGroup (K.EndBox n) := inferInstanceAs (AddCommGroup ↥(K.gr false (n + n)))

instance : Module ℂ (K.EndBox n) := inferInstanceAs (Module ℂ ↥(K.gr false (n + n)))

instance : FiniteDimensional ℂ (K.EndBox n) := K.finite false (n + n)

variable {K}

/-- The underlying box. -/
def val : K.EndBox n →ₗ[ℂ] W false := (K.gr false (n + n)).subtype

/-- A box with `n + n` points as an element of the algebra. -/
def of (x : W false) (hx : x ∈ K.gr false (n + n)) : K.EndBox n := ⟨x, hx⟩

/-- The box made from an element has that element as its value. -/
@[simp] theorem val_of (x : W false) (hx : x ∈ K.gr false (n + n)) : val (of x hx) = x := rfl

/-- The underlying box has `n + n` points. -/
theorem val_mem (x : K.EndBox n) : val x ∈ K.gr false (n + n) := x.2

/-- An element is determined by its box. -/
@[ext] theorem ext {x y : K.EndBox n} (h : val x = val y) : x = y := Subtype.ext h

instance : Mul (K.EndBox n) :=
  ⟨fun x y => of (K.act n n (val x) (val y)) (K.act_mem (val_mem x) (val_mem y))⟩

instance : One (K.EndBox n) := ⟨of (K.idn false n) (K.idn_mem n)⟩

/-- The product is composition. -/
@[simp] theorem val_mul (x y : K.EndBox n) : val (x * y) = K.act n n (val x) (val y) := rfl

/-- The unit is nested cups. -/
@[simp] theorem val_one : val (1 : K.EndBox n) = K.idn false n := rfl

instance : Ring (K.EndBox n) where
  mul_assoc x y z := ext (by simp [K.act_assoc (val_mem x) (val_mem y) (val_mem z)])
  one_mul x := ext (by simp [K.idn_act (val_mem x)])
  mul_one x := ext (by simp [K.act_idn (val_mem x) ⟨n, rfl⟩])
  left_distrib x y z := ext (by simp [map_add])
  right_distrib x y z := ext (by simp [map_add])
  zero_mul x := ext (by simp)
  mul_zero x := ext (by simp)
  __ := (inferInstance : AddCommGroup (K.EndBox n))

instance : Algebra ℂ (K.EndBox n) :=
  Algebra.ofModule (fun r x y => ext (by simp [map_smul]))
    (fun r x y => ext (by simp [map_smul]))

instance : StarRing (K.EndBox n) where
  star x := of (K.adj (val x)) (K.adj_mem (val_mem x))
  star_involutive _ := ext (K.adj_adj _)
  star_mul x y := ext (K.adj_act ⟨n, rfl⟩ (val_mem x) (val_mem y))
  star_add _ _ := ext (map_add K.adj _ _)

/-- The adjoint is the reflected box. -/
@[simp] theorem val_star (x : K.EndBox n) : val (star x) = K.adj (val x) := rfl

instance : StarModule ℂ (K.EndBox n) where
  star_smul r x := ext (by simp)

variable (K n) in
/-- The closure of all strings, as a number. -/
def closure : K.EndBox n →ₗ[ℂ] ℂ := K.coeff ∘ₗ K.contract 0 n ∘ₗ val

/-- The closure, computed on the box. -/
theorem closure_apply (x : K.EndBox n) :
    closure K n x = K.coeff (K.contract 0 n (val x)) := rfl

/-- The closure is a trace. -/
theorem closure_mul_comm (x y : K.EndBox n) : closure K n (x * y) = closure K n (y * x) := by
  simp only [closure_apply, val_mul]
  rw [K.contract_act_comm ⟨n, rfl⟩ (val_mem x) (val_mem y)]

/-- The closure of `star x * x` is positive for non-zero `x`. -/
theorem closure_star_mul_self_pos {x : K.EndBox n} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ closure K n (star x * x) = (r : ℂ) :=
  K.positive (val_mem x) fun h => hx (ext (by simpa using h))

end EndBox

end SubfactorCalculus

end PlanarEmbedding

end
