import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.PointedPivotal
import Mathlib.Data.ZMod.Basic

/-!
# Traces and tensor powers in pointed categories with a pivotal structure

In the pointed category `TensorCat.Pointed b` of a bicharacter `b`, with any pivotal structure,
the dimension of an object is the scalar of its inverse pivotal isomorphism, and the right
trace of its identity is the scalar of the pivotal isomorphism; for the pivotal structure
`TensorCat.Pointed.pivotalOfCharacter κ` of a character `κ` these scalars are `κ(x)⁻¹` and
`κ(x)`.  The tensor power `x^{⊗n}` has degree `n • deg x`.  The character of order three of
`ℤ/3` with values in `ℤ/7` serves as an example of a pivotal structure that is not spherical.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The tensor power `x^{⊗n}` has degree `n • deg x`. -/
theorem deg_tensorPow (x : Pointed b) (n : ℕ) : (BraidRep.tensorPow x n).deg = n • x.deg := by
  induction n with
  | zero => simp [BraidRep.tensorPow]
  | succ n ih => simp [BraidRep.tensorPow, ih, succ_nsmul, add_comm]

variable [PivotalCategoryB (Pointed b)]

/-- The dimension of `x` is the scalar of the inverse pivotal isomorphism of `x`; for the
pivotal structure of a character `κ` this is `κ(x)⁻¹`. -/
theorem dim_eq_smul (x : Pointed b) :
    PivotalCategoryB.dim x =
      scalar (PivotalCategoryB.pivotalIso x).inv • 𝟙 (𝟙_ (Pointed b)) := by
  apply hom_ext
  simp [PivotalCategoryB.dim, PivotalCategoryB.leftTrace]

/-- The right trace of the identity of `x` is the scalar of the pivotal isomorphism of `x`; for
the pivotal structure of a character `κ` this is `κ(x)`. -/
theorem rightTrace_id_eq_smul (x : Pointed b) :
    PivotalCategoryB.rightTrace (𝟙 x) =
      scalar (PivotalCategoryB.pivotalIso x).hom • 𝟙 (𝟙_ (Pointed b)) := by
  apply hom_ext
  simp [PivotalCategoryB.rightTrace]

/-- The scalar of an inverse pivotal isomorphism is not zero. -/
theorem scalar_pivotalIso_inv_ne_zero [Nontrivial R] (x : Pointed b) :
    scalar (PivotalCategoryB.pivotalIso x).inv ≠ 0 := by
  intro h
  have h1 := scalar_pivotalIso_hom_mul_inv x
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

end

/-- The character of order three of `ℤ/3` with values in `ℤ/7`: `x ↦ 2^x`. -/
def cubeCharacter : ZMod 3 → (ZMod 7)ˣ :=
  fun x => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) ^ x.val

theorem cubeCharacter_add (u v : ZMod 3) :
    cubeCharacter (u + v) = cubeCharacter u * cubeCharacter v := by
  revert u v
  decide

end Pointed

end TensorCat
