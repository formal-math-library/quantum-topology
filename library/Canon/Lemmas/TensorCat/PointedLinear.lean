import Canon.Lemmas.TensorCat.Pointed
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The pointed category of a bicharacter as a linear category

The category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group `G` with values in
a commutative ring `R` is `R`-linear: morphisms are scalars, added and multiplied by scalars
as such.  Over a non-trivial ring two objects are isomorphic exactly when their degrees agree.

* `TensorCat.Pointed.preadditive`, `TensorCat.Pointed.linear`: the linear structure.
* `TensorCat.Pointed.nonempty_iso_iff`: isomorphism of objects is equality of degrees.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The sum of two morphisms: the sum of their scalars. -/
instance homAdd (x y : Pointed b) : Add (x ⟶ y) :=
  ⟨fun f g => ⟨scalar f + scalar g, fun h => by
    rw [scalar_eq_zero f h, scalar_eq_zero g h, add_zero]⟩⟩

/-- The zero morphism: the scalar zero. -/
instance homZero (x y : Pointed b) : Zero (x ⟶ y) := ⟨⟨0, fun _ => rfl⟩⟩

/-- The opposite of a morphism. -/
instance homNeg (x y : Pointed b) : Neg (x ⟶ y) :=
  ⟨fun f => ⟨-scalar f, fun h => by rw [scalar_eq_zero f h, neg_zero]⟩⟩

/-- The difference of two morphisms. -/
instance homSub (x y : Pointed b) : Sub (x ⟶ y) :=
  ⟨fun f g => ⟨scalar f - scalar g, fun h => by
    rw [scalar_eq_zero f h, scalar_eq_zero g h, sub_zero]⟩⟩

/-- Multiplication of a morphism by a scalar of any ring acting on `R`. -/
instance homSMul (S : Type*) [Monoid S] [DistribMulAction S R] (x y : Pointed b) :
    SMul S (x ⟶ y) :=
  ⟨fun r f => ⟨r • scalar f, fun h => by rw [scalar_eq_zero f h, smul_zero]⟩⟩

@[simp] theorem scalar_add {x y : Pointed b} (f g : x ⟶ y) :
    scalar (f + g) = scalar f + scalar g := rfl

@[simp] theorem scalar_zero (x y : Pointed b) : scalar (0 : x ⟶ y) = 0 := rfl

@[simp] theorem scalar_neg {x y : Pointed b} (f : x ⟶ y) : scalar (-f) = -scalar f := rfl

@[simp] theorem scalar_sub {x y : Pointed b} (f g : x ⟶ y) :
    scalar (f - g) = scalar f - scalar g := rfl

@[simp] theorem scalar_smul {S : Type*} [Monoid S] [DistribMulAction S R] {x y : Pointed b}
    (r : S) (f : x ⟶ y) : scalar (r • f) = r • scalar f := rfl

theorem scalar_injective (x y : Pointed b) :
    Function.Injective (scalar : (x ⟶ y) → R) := fun _ _ h => hom_ext h

/-- The morphisms between two objects form an abelian group. -/
instance homAddCommGroup (x y : Pointed b) : AddCommGroup (x ⟶ y) :=
  (scalar_injective x y).addCommGroup scalar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The pointed category of a bicharacter is preadditive. -/
instance preadditive : Preadditive (Pointed b) where
  homGroup x y := homAddCommGroup x y
  add_comp x y z f g h := hom_ext (by simp [add_mul])
  comp_add x y z f g h := hom_ext (by simp [mul_add])

/-- The morphisms between two objects form a module over the ring of scalars. -/
instance homModule (x y : Pointed b) : Module R (x ⟶ y) :=
  (scalar_injective x y).module R
    { toFun := scalar, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)

/-- The pointed category of a bicharacter is linear over the ring of scalars. -/
instance linear : Linear R (Pointed b) where
  homModule x y := homModule x y
  smul_comp x y z r f g := hom_ext (by simp [mul_assoc])
  comp_smul x y z f r g := hom_ext (by simp [mul_left_comm])

/-- Every endomorphism is its scalar times the identity. -/
theorem eq_scalar_smul_id {x : Pointed b} (f : x ⟶ x) : f = scalar f • 𝟙 x :=
  hom_ext (by simp)

/-- Objects of different degrees admit only the zero morphism. -/
theorem eq_zero_of_deg_ne {x y : Pointed b} (f : x ⟶ y) (h : x.deg ≠ y.deg) : f = 0 :=
  hom_ext (scalar_eq_zero f h)

/-- Over a non-trivial ring the identity of an object is not zero. -/
theorem id_ne_zero [Nontrivial R] (x : Pointed b) : 𝟙 x ≠ 0 := fun h =>
  one_ne_zero (α := R) (congrArg scalar h)

/-- Over a non-trivial ring isomorphic objects have the same degree. -/
theorem deg_eq_of_iso [Nontrivial R] {x y : Pointed b} (e : x ≅ y) : x.deg = y.deg := by
  by_contra h
  have h1 : e.hom ≫ e.inv = 𝟙 x := e.hom_inv_id
  rw [eq_zero_of_deg_ne e.hom h, Limits.zero_comp] at h1
  exact id_ne_zero x h1.symm

/-- Over a non-trivial ring two objects are isomorphic exactly when their degrees agree. -/
theorem nonempty_iso_iff [Nontrivial R] (x y : Pointed b) :
    Nonempty (x ≅ y) ↔ x.deg = y.deg :=
  ⟨fun ⟨e⟩ => deg_eq_of_iso e, fun h => ⟨isoOfUnit 1 h⟩⟩

end Pointed

end TensorCat
