import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Ring

/-!
# Upper triangular `2 × 2` matrices

The algebra `TriangularTwo k` of the matrices `[[a, b], [0, c]]` over a commutative ring `k`, with
its matrix units `e₁₁`, `e₁₂`, `e₂₂`, the two ring homomorphisms to `k` that read the diagonal, the
anti-automorphism that transposes along the anti-diagonal, and the left ideal of the second
column. It is the path algebra of the quiver with two vertices and one arrow.
-/

/-- The upper triangular matrix `[[a, b], [0, c]]`. -/
@[ext]
structure TriangularTwo (k : Type*) where
  /-- The entry `(1, 1)`. -/
  a : k
  /-- The entry `(1, 2)`. -/
  b : k
  /-- The entry `(2, 2)`. -/
  c : k

namespace TriangularTwo

variable {k : Type*} [CommRing k]

instance : Zero (TriangularTwo k) := ⟨⟨0, 0, 0⟩⟩

instance : One (TriangularTwo k) := ⟨⟨1, 0, 1⟩⟩

instance : Add (TriangularTwo k) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩

instance : Neg (TriangularTwo k) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩

instance : Mul (TriangularTwo k) := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩⟩

instance : SMul k (TriangularTwo k) := ⟨fun t x => ⟨t * x.a, t * x.b, t * x.c⟩⟩

@[simp] theorem zero_a : (0 : TriangularTwo k).a = 0 := rfl
@[simp] theorem zero_b : (0 : TriangularTwo k).b = 0 := rfl
@[simp] theorem zero_c : (0 : TriangularTwo k).c = 0 := rfl
@[simp] theorem one_a : (1 : TriangularTwo k).a = 1 := rfl
@[simp] theorem one_b : (1 : TriangularTwo k).b = 0 := rfl
@[simp] theorem one_c : (1 : TriangularTwo k).c = 1 := rfl
@[simp] theorem add_a (x y : TriangularTwo k) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : TriangularTwo k) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : TriangularTwo k) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : TriangularTwo k) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : TriangularTwo k) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : TriangularTwo k) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : TriangularTwo k) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : TriangularTwo k) : (x * y).b = x.a * y.b + x.b * y.c := rfl
@[simp] theorem mul_c (x y : TriangularTwo k) : (x * y).c = x.c * y.c := rfl
@[simp] theorem smul_a (t : k) (x : TriangularTwo k) : (t • x).a = t * x.a := rfl
@[simp] theorem smul_b (t : k) (x : TriangularTwo k) : (t • x).b = t * x.b := rfl
@[simp] theorem smul_c (t : k) (x : TriangularTwo k) : (t • x).c = t * x.c := rfl

instance : Ring (TriangularTwo k) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Algebra k (TriangularTwo k) where
  algebraMap :=
    { toFun := fun t => ⟨t, 0, t⟩
      map_one' := rfl
      map_mul' := fun s t => by ext <;> simp
      map_zero' := rfl
      map_add' := fun s t => by ext <;> simp }
  commutes' t x := by ext <;> simp <;> ring
  smul_def' t x := by ext <;> simp

@[simp] theorem algebraMap_a (t : k) : (algebraMap k (TriangularTwo k) t).a = t := rfl
@[simp] theorem algebraMap_b (t : k) : (algebraMap k (TriangularTwo k) t).b = 0 := rfl
@[simp] theorem algebraMap_c (t : k) : (algebraMap k (TriangularTwo k) t).c = t := rfl

variable (k)

/-- The matrix unit `e₁₁`. -/
def e₁₁ : TriangularTwo k := ⟨1, 0, 0⟩

/-- The matrix unit `e₁₂`. -/
def e₁₂ : TriangularTwo k := ⟨0, 1, 0⟩

/-- The matrix unit `e₂₂`. -/
def e₂₂ : TriangularTwo k := ⟨0, 0, 1⟩

theorem isIdempotentElem_e₁₁ : IsIdempotentElem (e₁₁ k) := by
  ext <;> simp [e₁₁]

theorem isIdempotentElem_e₂₂ : IsIdempotentElem (e₂₂ k) := by
  ext <;> simp [e₂₂]

theorem e₁₁_add_e₂₂ : e₁₁ k + e₂₂ k = 1 := by
  ext <;> simp [e₁₁, e₂₂]

/-- The ring homomorphism that reads the entry `(1, 1)`. -/
def fstHom : TriangularTwo k →ₐ[k] k where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The ring homomorphism that reads the entry `(2, 2)`. -/
def sndHom : TriangularTwo k →ₐ[k] k where
  toFun x := x.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem fstHom_apply (x : TriangularTwo k) : fstHom k x = x.a := rfl
@[simp] theorem sndHom_apply (x : TriangularTwo k) : sndHom k x = x.c := rfl

/-- The anti-automorphism `[[a, b], [0, c]] ↦ [[c, b], [0, a]]`, the transposition along the
anti-diagonal. It is an involution and exchanges `e₁₁` and `e₂₂`. -/
def flip : TriangularTwo k ≃ₐ[k] (TriangularTwo k)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨x.c, x.b, x.a⟩
  invFun y := ⟨y.unop.c, y.unop.b, y.unop.a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply MulOpposite.unop_injective
    ext <;> simp <;> ring
  map_add' x y := rfl
  commutes' t := rfl

@[simp] theorem flip_apply (x : TriangularTwo k) :
    (flip k x).unop = ⟨x.c, x.b, x.a⟩ := rfl

/-- The left ideal of the second column: the matrices `[[0, b], [0, c]]`. It is the projective
module `A e₂₂`. -/
def colTwo : Ideal (TriangularTwo k) where
  carrier := {x | x.a = 0}
  add_mem' {x y} hx hy := by
    show (x + y).a = 0
    rw [add_a, show x.a = 0 from hx, show y.a = 0 from hy, add_zero]
  zero_mem' := rfl
  smul_mem' x y hy := by
    show (x * y).a = 0
    rw [mul_a, show y.a = 0 from hy, mul_zero]

variable {k}

theorem mem_colTwo {x : TriangularTwo k} : x ∈ colTwo k ↔ x.a = 0 := Iff.rfl

end TriangularTwo
