import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Corners of algebras

For an idempotent `e` of a `k`-algebra `A` the corner `e A e` is a `k`-algebra with unit `e`.
These structures are not global instances: `instModule` and `instAlgebra` are made local ones
where they are used.

## Main definitions

* `IsIdempotentElem.Corner.inclusion`: the multiplicative inclusion `e A e → A`.
* `IsIdempotentElem.Corner.mk'`: the projection of an element to the corner.
-/

namespace IsIdempotentElem.Corner

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {e : A} {he : IsIdempotentElem e}

/-- The element of `A` underlying an element of the corner. -/
def val (r : he.Corner) : A := Subtype.val r

lemma val_injective : Function.Injective (val (he := he)) := Subtype.val_injective

variable (he) in
/-- The element `e * r * e` of the corner. -/
def mk' (r : A) : he.Corner := ⟨e * r * e, r, rfl⟩

@[simp] lemma val_mk' (r : A) : (mk' he r).val = e * r * e := rfl

@[simp] lemma val_zero : (0 : he.Corner).val = 0 := rfl

@[simp] lemma val_one : (1 : he.Corner).val = e := rfl

@[simp] lemma val_add (a b : he.Corner) : (a + b).val = a.val + b.val := rfl

@[simp] lemma val_sub (a b : he.Corner) : (a - b).val = a.val - b.val := rfl

@[simp] lemma val_mul (a b : he.Corner) : (a * b).val = a.val * b.val := rfl

@[simp] lemma val_sum {ι : Type*} (S : Finset ι) (f : ι → he.Corner) :
    (∑ b ∈ S, f b).val = ∑ b ∈ S, (f b).val :=
  map_sum (AddMonoidHom.mk' val (val_add (he := he))) f S

lemma mul_val (a : he.Corner) : e * a.val = a.val :=
  ((Subsemigroup.mem_corner_iff he).1 a.2).1

lemma val_mul_self (a : he.Corner) : a.val * e = a.val :=
  ((Subsemigroup.mem_corner_iff he).1 a.2).2

/-- The scalars act on the corner as on the algebra. -/
@[implicit_reducible] def instModule : Module k he.Corner where
  smul c a := ⟨c • a.val, c • a.val, by
    simp only [mul_smul_comm, mul_val, smul_mul_assoc, val_mul_self]⟩
  one_smul a := val_injective (one_smul k a.val)
  mul_smul c c' a := val_injective (mul_smul c c' a.val)
  smul_zero c := val_injective (smul_zero (A := A) c)
  smul_add c a b := val_injective (smul_add c a.val b.val)
  add_smul c c' a := val_injective (add_smul c c' a.val)
  zero_smul a := val_injective (zero_smul k a.val)

attribute [local instance] instModule

@[simp] lemma val_smul (c : k) (a : he.Corner) : (c • a).val = c • a.val := rfl

/-- The corner as an algebra with unit `e`. -/
@[implicit_reducible] def instAlgebra : Algebra k he.Corner :=
  Algebra.ofModule'
    (fun c a => val_injective <| (smul_mul_assoc c e a.val).trans (congrArg (c • ·) (mul_val a)))
    (fun c a => val_injective <|
      (mul_smul_comm c a.val e).trans (congrArg (c • ·) (val_mul_self a)))

attribute [local instance] instAlgebra

@[simp] lemma val_algebraMap (c : k) : (algebraMap k he.Corner c).val = c • e := by
  rw [Algebra.algebraMap_eq_smul_one, val_smul, val_one]

variable (k he) in
/-- The inclusion of the corner, multiplicative but not unital. -/
def inclusion : he.Corner →ₙₐ[k] A where
  toFun := val
  map_smul' := val_smul
  map_zero' := val_zero
  map_add' := val_add
  map_mul' := val_mul

@[simp] lemma inclusion_apply (a : he.Corner) : inclusion k he a = a.val := rfl

/-- The projection to the corner is multiplicative on elements commuting with `e`. -/
lemma mk'_mul {r s : A} (hr : r * e = e * r) : mk' he (r * s) = mk' he r * mk' he s :=
  val_injective <| by
    have h : e * r * e = r * e := by rw [← hr, mul_assoc, he.eq]
    rw [val_mul, val_mk', val_mk', val_mk', h, mul_assoc r e (e * s * e), ← mul_assoc e (e * s),
      ← mul_assoc e e, he.eq, ← mul_assoc r (e * s), ← mul_assoc r e, hr, mul_assoc e r s]

end IsIdempotentElem.Corner
