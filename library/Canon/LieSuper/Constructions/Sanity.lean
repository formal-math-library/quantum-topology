/-
Tests for the abelian Lie superalgebra on a super vector space.
-/
import Canon.LieSuper.Constructions
import Canon.LieSuper.Form
import Canon.Lemmas.LieSuper.SmallExamples
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Tests for abelian Lie superalgebras

* The bracket of `abelian part h` is zero and its parts are the given ones.
* A Lie superalgebra with zero bracket is the abelian Lie superalgebra on its parts.
* A Lie algebra of Mathlib is abelian exactly when the purely even Lie superalgebra on its
  bracket is the abelian one.
* The planes `ℚ^(2|0)`, `ℚ^(0|2)` and the super line `ℚ^(1|1)` are abelian; the rotation algebra
  is not.
* Every bilinear form on an abelian Lie superalgebra is invariant.
-/

namespace LieSuperalgebraB.ConstructionsSanity

open LieSuperalgebraB.Witness

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Value. In the abelian Lie superalgebra all brackets vanish. -/
theorem abelian_bracket_apply (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1))
    (x y : L) : (abelian part h).bracket x y = 0 :=
  rfl

/-- Value. The even and the odd part of the abelian Lie superalgebra are the given ones. -/
theorem abelian_part (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1))
    (i : ZMod 2) : (abelian part h).part i = part i :=
  rfl

/-- Characterisation. A Lie superalgebra whose bracket is identically zero is the abelian Lie
superalgebra on its even and odd part. -/
theorem eq_abelian_of_bracket_eq_zero (g : LieSuperalgebraB R L) (hg : g.bracket = 0) :
    g = abelian g.part g.isCompl := by
  cases g
  simp only at hg
  subst hg
  rfl

/-- Characterisation. A Lie superalgebra is the abelian one on its parts exactly when all its
brackets vanish. -/
theorem eq_abelian_iff (g : LieSuperalgebraB R L) :
    g = abelian g.part g.isCompl ↔ ∀ x y : L, g.bracket x y = 0 := by
  constructor
  · intro h x y
    rw [h]
    rfl
  · intro h
    exact eq_abelian_of_bracket_eq_zero g (LinearMap.ext fun x => LinearMap.ext fun y => h x y)

/-- Example of the source's kind. Every module is an abelian Lie algebra: with everything even
and the zero bracket. -/
theorem abelian_evenPart_bracket (x y : L) :
    (abelian (R := R) (L := L) evenPart isCompl_evenPart).bracket x y = 0 ∧
      x ∈ (abelian (R := R) (L := L) evenPart isCompl_evenPart).part 0 :=
  ⟨rfl, mem_evenPart_zero x⟩

/-- Property. Every bilinear form on an abelian Lie superalgebra is invariant. -/
theorem abelian_isInvariantForm (part : ZMod 2 → Submodule R L)
    (h : IsCompl (part 0) (part 1)) (B : LinearMap.BilinForm R L) :
    (abelian part h).IsInvariantForm B := by
  intro x y z
  change B 0 z = B x 0
  rw [map_zero, LinearMap.zero_apply, map_zero]

end General

section Mathlib

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Link. A Lie algebra is abelian in the sense of Mathlib exactly when the purely even Lie
superalgebra on its bracket is the abelian Lie superalgebra. -/
theorem isLieAbelian_iff_eq_abelian :
    IsLieAbelian L ↔
      ofBracket (R := R) (LieModule.toEnd R L L : L →ₗ[R] Module.End R L)
          (fun x y => (lie_skew x y).symm)
          (fun x y z => by
            have h := lie_jacobi x y z
            simp only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply] at h ⊢
            rw [← h]
            abel) =
        abelian evenPart isCompl_evenPart := by
  constructor
  · intro h
    refine eq_abelian_of_bracket_eq_zero _ (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    exact trivial_lie_zero L L x y
  · intro h
    refine ⟨fun x y => ?_⟩
    have h2 := congrArg (fun g : LieSuperalgebraB R L => g.bracket x y) h
    exact h2

end Mathlib

/-! ### Examples and a non-example -/

/-- Example. The plane `ℚ²` with the zero bracket is the abelian Lie algebra on `ℚ²`. -/
theorem evenPlane_eq_abelian : evenPlane = abelian evenPart isCompl_evenPart :=
  rfl

/-- Example. The odd plane is the abelian Lie superalgebra on its parts. -/
theorem oddPlane_eq_abelian : oddPlane = abelian oddPlane.part oddPlane.isCompl :=
  rfl

/-- Example. The super line, with even part the first axis and odd part the second axis, is the
abelian Lie superalgebra on its parts. -/
theorem superLine_eq_abelian : superLine = abelian superLine.part superLine.isCompl :=
  rfl

/-- Non-example. The rotation algebra, `ℚ³` with the cross product, is not abelian. -/
theorem rotation_ne_abelian : rotation ≠ abelian rotation.part rotation.isCompl := by
  intro h
  have h1 := ((eq_abelian_iff rotation).1 h) ![1, 0, 0] ![0, 1, 0]
  rw [rotation_bracket, cross_apply] at h1
  have h2 := congrFun h1 2
  simp at h2

end LieSuperalgebraB.ConstructionsSanity
