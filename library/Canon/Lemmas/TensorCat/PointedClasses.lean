import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Simple objects, classes and traces of the pointed category of a bicharacter

Over a field every object of the category `TensorCat.Pointed b` of a bicharacter `b` on an
abelian group `G` is simple, and the isomorphism classes of simple objects correspond to the
elements of `G`.  The traces, dimensions and pairings `s` with respect to an automorphism `θ`
of the identity functor are explicit scalars.

* `TensorCat.Pointed.scalar_ribbonTrace`, `TensorCat.Pointed.scalar_sPairing`: the trace and
  the pairing `s` with respect to `θ`.
* `TensorCat.Pointed.simpleClassEquiv`: the classes of simple objects are the elements of `G`.
* `TensorCat.Pointed.endScalar_eq_scalar`: the scalar of an endomorphism.
* `TensorCat.Pointed.not_hasBinaryProduct`: the category holds the simple objects only, not
  their direct sums.
* `TensorCat.Pointed.bicharThree`, `TensorCat.Pointed.twistThree`: the bicharacter
  `2 ^ (x y)` on `ℤ/3` over `ℤ/7` and the twist of its quadratic form;
  `TensorCat.Pointed.bicharTwo`, `TensorCat.Pointed.signTwistTwo`: the trivial bicharacter on
  `ℤ/2` over `ℤ/7` and the twist by the sign.

* `TensorCat.Pointed.endScalar_twistThree_hom_app`,
  `TensorCat.Pointed.endScalar_sPairing_twistThree` and their companions: the twists,
  dimensions and pairings of these examples.

The notions of `Canon.TensorCat.Modular` are not used here, so that the file can serve their
tests.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section Ring

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The scalar of the trace of an endomorphism `f` of `x` with respect to `θ`: the scalar of
`f` times the scalar of `θ_x` times `b(x, -x)`. -/
theorem scalar_ribbonTrace (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) {x : Pointed b}
    (f : x ⟶ x) :
    scalar (ribbonTrace θ f) =
      scalar f * scalar (θ.hom.app x) * b.toFun x.deg (-x.deg) := by
  rw [ribbonTrace_eq_braiding_comp_evaluation]
  simp only [scalar_comp, scalar_coevaluation, scalar_whiskerRight, scalar_braiding_hom,
    scalar_evaluation, deg_rightDual]
  ring

/-- The scalar of the dimension of `x` with respect to `θ`. -/
theorem scalar_ribbonDim (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x : Pointed b) :
    scalar (ribbonDim θ x) = scalar (θ.hom.app x) * b.toFun x.deg (-x.deg) := by
  rw [ribbonDim, scalar_ribbonTrace, scalar_id, one_mul]

/-- The scalar of the pairing `s` of two objects with respect to `θ`: the double braiding
`b(x, y) b(y, x)` times the scalar of `θ` on `x ⊗ y` times `b(x + y, -(x + y))`. -/
theorem scalar_sPairing (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x y : Pointed b) :
    scalar (sPairing θ x y) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg * scalar (θ.hom.app (x ⊗ y)) *
        b.toFun (x.deg + y.deg) (-(x.deg + y.deg)) := by
  rw [sPairing, scalar_ribbonTrace]
  simp only [scalar_comp, scalar_braiding_hom, deg_tensorObj]

end Ring

section Field

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- Over a field every object of the pointed category is simple. -/
instance simple (x : Pointed b) : Simple x where
  mono_isIso_iff_nonzero {y} f _ := by
    constructor
    · intro hf h
      have h1 : scalar (inv f) * scalar f = 1 := congrArg scalar (IsIso.inv_hom_id f)
      have h2 : scalar f = 0 := congrArg scalar h
      rw [h2, mul_zero] at h1
      exact zero_ne_one h1
    · intro hf
      have hs : scalar f ≠ 0 := fun h => hf (hom_ext h)
      have hdeg : y.deg = x.deg := by
        by_contra h
        exact hs (scalar_eq_zero f h)
      exact ⟨ofScalar (scalar f)⁻¹ hdeg.symm, hom_ext (by simp [hs]), hom_ext (by simp [hs])⟩

/-- The isomorphism classes of simple objects of the pointed category over a field are the
elements of the group: a class goes to the degree of its objects. -/
def simpleClassEquiv : SimpleClass (Pointed b) ≃ G where
  toFun := Quotient.lift (fun X : {X : Pointed b // Simple X} => X.1.deg)
    (fun _ _ ⟨e⟩ => deg_eq_of_iso e)
  invFun g := SimpleClass.mk (⟨g⟩ : Pointed b)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | _ X => exact Quotient.sound ⟨Iso.refl _⟩
  right_inv _ := rfl

/-- The chosen representative of a class has the degree of the class. -/
@[simp] theorem deg_out (a : SimpleClass (Pointed b)) : a.out.deg = simpleClassEquiv a := by
  conv_rhs => rw [← Quotient.out_eq a]
  rfl

/-- The classes of simple objects are finite in number when the group is finite. -/
noncomputable instance fintypeSimpleClass [Fintype G] : Fintype (SimpleClass (Pointed b)) :=
  Fintype.ofEquiv G (simpleClassEquiv (b := b)).symm

/-- Equality of classes of simple objects is decidable when equality in the group is. -/
instance decidableEqSimpleClass [DecidableEq G] : DecidableEq (SimpleClass (Pointed b)) :=
  (simpleClassEquiv (b := b)).decidableEq

/-- The scalar `endScalar` of an endomorphism of an object is the scalar of the morphism. -/
theorem endScalar_eq_scalar {x : Pointed b} (f : x ⟶ x) : endScalar k f = scalar f := by
  conv_lhs => rw [eq_scalar_smul_id f]
  exact endScalar_smul_id k (id_ne_zero x) _

/-- The scalar of the component at `x` of the automorphism with scalars `t` is `t x`. -/
theorem endScalar_autOfUnits_hom_app (t : G → kˣ) (x : Pointed b) :
    endScalar k ((autOfUnits t).hom.app x) = t x.deg := by
  rw [endScalar_eq_scalar, scalar_autOfUnits_hom_app]

/-- The dimension of `x` with respect to `θ`, as a scalar. -/
theorem endScalar_ribbonDim (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x : Pointed b) :
    endScalar k (ribbonDim θ x) = scalar (θ.hom.app x) * b.toFun x.deg (-x.deg) := by
  rw [endScalar_eq_scalar, scalar_ribbonDim]

/-- The pairing `s` of two objects with respect to `θ`, as a scalar. -/
theorem endScalar_sPairing (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x y : Pointed b) :
    endScalar k (sPairing θ x y) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg * scalar (θ.hom.app (x ⊗ y)) *
        b.toFun (x.deg + y.deg) (-(x.deg + y.deg)) := by
  rw [endScalar_eq_scalar, scalar_sPairing]

/-- The chosen representative of the class of the object of degree `g` is that object. -/
theorem out_mk (g : G) : (SimpleClass.mk (⟨g⟩ : Pointed b)).out = ⟨g⟩ :=
  congrArg Pointed.mk (deg_out _)

/-- The pointed category has no product of an object with itself: it holds the simple
objects only, not their direct sums. -/
theorem not_hasBinaryProduct (x : Pointed b) : ¬ Limits.HasBinaryProduct x x := by
  intro h
  have h1 : Limits.prod.lift (𝟙 x) (𝟙 x) ≫ (Limits.prod.snd : x ⨯ x ⟶ x) = 𝟙 x :=
    Limits.prod.lift_snd _ _
  have h2 : Limits.prod.lift (𝟙 x) (0 : x ⟶ x) ≫ (Limits.prod.fst : x ⨯ x ⟶ x) = 𝟙 x :=
    Limits.prod.lift_fst _ _
  have h3 : Limits.prod.lift (𝟙 x) (0 : x ⟶ x) ≫ (Limits.prod.snd : x ⨯ x ⟶ x) = 0 :=
    Limits.prod.lift_snd _ _
  have e1 := congrArg scalar h1
  have e2 := congrArg scalar h2
  have e3 := congrArg scalar h3
  rw [scalar_comp, scalar_id] at e1 e2
  rw [scalar_comp, scalar_zero] at e3
  rcases mul_eq_zero.mp e3 with h0 | h0
  · rw [h0, zero_mul] at e2
    exact zero_ne_one e2
  · rw [h0, mul_zero] at e1
    exact zero_ne_one e1

end Field

section Examples

section Values

attribute [local instance] fact_prime_seven

/-- The twists of `twistThree` are `1`, `2`, `2`. -/
theorem endScalar_twistThree_hom_app (x : ZMod 3) :
    endScalar (ZMod 7) (twistThree.hom.app (⟨x⟩ : Pointed bicharThree)) = 2 ^ (x.val ^ 2) := by
  rw [twistThree, endScalar_autOfUnits_hom_app]
  revert x
  decide

/-- With respect to `twistThree` every object has dimension `1`. -/
theorem endScalar_ribbonDim_twistThree (x : ZMod 3) :
    endScalar (ZMod 7) (ribbonDim twistThree (⟨x⟩ : Pointed bicharThree)) = 1 := by
  rw [endScalar_ribbonDim, twistThree, scalar_autOfUnits_hom_app]
  revert x
  decide

/-- With respect to the inverse of `twistThree` the objects have dimensions `1`, `2`, `2`. -/
theorem endScalar_ribbonDim_twistThree_symm (x : ZMod 3) :
    endScalar (ZMod 7) (ribbonDim twistThree.symm (⟨x⟩ : Pointed bicharThree)) =
      2 ^ (x.val ^ 2) := by
  rw [endScalar_ribbonDim, twistThree]
  change ((autOfUnits fun x => bicharThree.toFun x x).inv.app
    (⟨x⟩ : Pointed bicharThree)).val * _ = _
  revert x
  decide

/-- With respect to `charTwistThree` the objects have dimensions `1`, `2`, `4`. -/
theorem endScalar_ribbonDim_charTwistThree (x : ZMod 3) :
    endScalar (ZMod 7) (ribbonDim charTwistThree (⟨x⟩ : Pointed bicharThree)) = 2 ^ x.val := by
  rw [endScalar_ribbonDim, charTwistThree, scalar_autOfUnits_hom_app]
  revert x
  decide

/-- The pairing `s` with respect to `twistThree` is `4 ^ (x y)`. -/
theorem endScalar_sPairing_twistThree (x y : ZMod 3) :
    endScalar (ZMod 7) (sPairing twistThree (⟨x⟩ : Pointed bicharThree) ⟨y⟩) =
      4 ^ (x.val * y.val) := by
  rw [endScalar_sPairing, twistThree, scalar_autOfUnits_hom_app]
  revert x y
  decide

/-- The pairing `s` with respect to `twistThree` of an object with the dual of another is
`2 ^ (x y)`. -/
theorem endScalar_sPairing_twistThree_rightDual (x y : ZMod 3) :
    endScalar (ZMod 7)
        (sPairing twistThree (⟨x⟩ : Pointed bicharThree) (⟨y⟩ : Pointed bicharThree)ᘁ) =
      2 ^ (x.val * y.val) := by
  rw [endScalar_sPairing, twistThree, scalar_autOfUnits_hom_app]
  revert x y
  decide

/-- With respect to `signTwistTwo` the objects have dimensions `1`, `-1`. -/
theorem endScalar_ribbonDim_signTwistTwo (x : ZMod 2) :
    endScalar (ZMod 7) (ribbonDim signTwistTwo (⟨x⟩ : Pointed bicharTwo)) = (-1) ^ x.val := by
  rw [endScalar_ribbonDim, signTwistTwo, scalar_autOfUnits_hom_app]
  revert x
  decide

end Values

end Examples

end Pointed

end TensorCat
