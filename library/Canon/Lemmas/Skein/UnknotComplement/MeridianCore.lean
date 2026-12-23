/-
The meridian of the solid torus acting on the core.
-/
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Sphere

/-!
# The meridian of the solid torus around the core

The complement of the great circle of the 3-sphere is an open solid torus, and the collar of the
standard tube of the great circle is a collar of its end by the thickened torus.  The curve of
slope `(0, 1)` of the torus bounds a disc of the solid torus, which the core crosses once.  So
this curve acts on the class of the empty link by the scalar `-(A² + A⁻²)`, but on the class of
the core by another scalar: the element `(0, 1)_T + A² + A⁻²` of the skein algebra of the torus
kills the empty link and not the whole skein module.

## Main results

* `Skein.UnknotComplement.exists_isCollarOfEnd_tubeCollar`: an orientation of the solid torus
  for which the collar of the standard tube is an end collar.
* `Skein.UnknotComplement.exists_collarAction_meridian_core`: the action of the curve `(0, 1)` on
  the class of the core.
* `Skein.UnknotComplement.collarAction_meridian_add_core`: for `A⁴ = 1`, the element
  `(0, 1)_T + A² + A⁻²` multiplies the class of the core by `2 A² - 2`, which is not zero over
  the complex numbers at `A = i` (`Skein.UnknotComplement.collarAction_meridian_add_core_I_ne_zero`).
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube

/-- For one of the two orientations of the complement of the great circle of the 3-sphere, the
collar of the standard tube of the great circle is an end collar by the thickened torus. -/
theorem exists_isCollarOfEnd_tubeCollar :
    ∃ o : Manifold.Orientation (𝓡 3) greatCircle.complement,
      IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)) := by
  rcases isCollarOfEnd_tubeCollar_or_neg (tube 0)
    ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M] [Module R M]

/-- Let the skein algebra of the torus act on a module, and let `v` be a vector which the curve
`(0, 1)` multiplies by `-c` and on which the curve `(1, 1)` acts as `u` times the curve `(1, 0)`.
Then the curve `(0, 1)` multiplies the image of `v` under the curve `(1, 0)` by
`(A⁻¹ - A³) u - A² c`. -/
theorem torusAction_meridian_core
    (φ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R M) (v : M) {c u : R}
    (hμ : φ (torusThreaded R A (0, 1)) v = -(c • v))
    (hk : φ (torusThreaded R A (1, 1)) v = u • φ (torusThreaded R A (1, 0)) v) :
    φ (torusThreaded R A (0, 1)) (φ (torusThreaded R A (1, 0)) v) =
      ((((A⁻¹ : Rˣ) : R) - (A : R) ^ 3) * u - (A : R) ^ 2 * c) •
        φ (torusThreaded R A (1, 0)) v := by
  -- the two products of the curves `(1, 0)` and `(0, 1)`
  have h1 : torusThreaded R A (1, 0) * torusThreaded R A (0, 1) =
      (A : R) • torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, -1) := by
    have h := torusThreaded_mul_eq R A 1 0 0 1
    have e1 : (1 : ℤ) * 1 - 0 * 0 = 1 := by norm_num
    have e2 : ((1 : ℤ) + 0, (0 : ℤ) + 1) = (1, 1) := by norm_num
    have e3 : ((1 : ℤ) - 0, (0 : ℤ) - 1) = (1, -1) := by norm_num
    rw [e1, e2, e3, zpow_one, zpow_neg, zpow_one] at h
    exact h
  have h2 : torusThreaded R A (0, 1) * torusThreaded R A (1, 0) =
      ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 1) + (A : R) • torusThreaded R A (1, -1) := by
    have h := torusThreaded_mul_eq R A 0 1 1 0
    have e1 : (0 : ℤ) * 0 - 1 * 1 = -1 := by norm_num
    have e2 : ((0 : ℤ) + 1, (1 : ℤ) + 0) = (1, 1) := by norm_num
    have e3 : ((0 : ℤ) - 1, (1 : ℤ) - 0) = -(1, -1) := by norm_num
    rw [e1, e2, e3, torusThreaded_neg, neg_neg, zpow_neg, zpow_one] at h
    exact h
  have hmul : ∀ a b : SkeinAlgebra Surface.torusOrientation R A, φ (a * b) v = φ a (φ b v) :=
    fun a b => by
      rw [map_mul]
      rfl
  have hadd : ∀ (r s : R) (a b : SkeinAlgebra Surface.torusOrientation R A),
      φ (r • a + s • b) v = r • φ a v + s • φ b v := fun r s a b => by
    rw [map_add, map_smul, map_smul]
    rfl
  -- the first product gives the image of `v` under the curve `(1, -1)`
  have e1 : -(c • φ (torusThreaded R A (1, 0)) v) =
      (A : R) • (u • φ (torusThreaded R A (1, 0)) v) +
        ((A⁻¹ : Rˣ) : R) • φ (torusThreaded R A (1, -1)) v := by
    rw [← hk, ← hadd, ← h1, hmul, hμ, map_neg, map_smul]
  have e2 : φ (torusThreaded R A (0, 1)) (φ (torusThreaded R A (1, 0)) v) =
      ((A⁻¹ : Rˣ) : R) • (u • φ (torusThreaded R A (1, 0)) v) +
        (A : R) • φ (torusThreaded R A (1, -1)) v := by
    rw [← hk, ← hadd, ← h2, hmul]
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e3 : φ (torusThreaded R A (1, -1)) v =
      (A : R) • (-(c • φ (torusThreaded R A (1, 0)) v) -
        (A : R) • (u • φ (torusThreaded R A (1, 0)) v)) := by
    rw [e1, add_sub_cancel_left, smul_smul, hAA, one_smul]
  rw [e2, e3]
  module

end Algebra

variable {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
  (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The meridian acts on the core by a scalar.**  In the skein module of the solid torus, the
curve of slope `(0, 1)`, which bounds a disc crossed once by the core, multiplies the class of
the core, the image of the empty link under the curve of slope `(1, 0)`, by
`(A⁻¹ - A³) (-A³)^k - A² (A² + A⁻²)`, where `(-A³)^k` is the scalar by which the curve of slope
`(1, 1)` differs from the core. -/
theorem exists_collarAction_meridian_core :
    ∃ k : ℤ, collarAction h R A (torusThreaded R A (0, 1))
        (collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅)) =
      ((((A⁻¹ : Rˣ) : R) - (A : R) ^ 3) * (((-(A ^ 3)) ^ k : Rˣ) : R) -
          (A : R) ^ 2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅) := by
  obtain ⟨k, hk⟩ := exists_map_torusThreaded_one_one R A h.1.contMDiff h.2.1 h.2.2.1
    fun p => rfl
  rw [← h.collarAction_mk_empty R A, ← h.collarAction_mk_empty R A] at hk
  have hμ := map_torusThreaded_zero_one R A h.1.contMDiff h.2.1 h.2.2.1 fun p => rfl
  rw [← h.collarAction_mk_empty R A, ← sq, ← sq] at hμ
  exact ⟨k, torusAction_meridian_core R A (collarAction h R A) _ hμ hk⟩

/-- For `A⁴ = 1`, the element `(0, 1)_T + A² + A⁻²` of the skein algebra of the torus, which
kills the class of the empty link of the solid torus, multiplies the class of the core by
`2 A² - 2`. -/
theorem collarAction_meridian_add_core (hA : (A : R) ^ 4 = 1) :
    collarAction h R A
        (torusThreaded R A (0, 1) + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1)
        (collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅)) =
      (2 * (A : R) ^ 2 - 2) •
        collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅) := by
  obtain ⟨k, hk⟩ := exists_collarAction_meridian_core h R A
  have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv : ((A⁻¹ : Rˣ) : R) = (A : R) ^ 3 := by
    calc ((A⁻¹ : Rˣ) : R) = (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) := by rw [hA, one_mul]
      _ = (A : R) ^ 3 * ((A : R) * ((A⁻¹ : Rˣ) : R)) := by ring
      _ = (A : R) ^ 3 := by rw [hAA, mul_one]
  rw [map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    hk, ← add_smul]
  congr 1
  rw [hinv]
  linear_combination (-(A : R) ^ 4 + (A : R) ^ 2 - 2) * hA

/-- For `A⁴ = 1` and `2 A² ≠ 2`, the element `(0, 1)_T + A² + A⁻²` of the skein algebra of the
torus does not kill the class of the core of the solid torus, although it kills the class of the
empty link. -/
theorem collarAction_meridian_add_core_ne_zero (hA : (A : R) ^ 4 = 1)
    (h2 : 2 * (A : R) ^ 2 - 2 ≠ 0) :
    collarAction h R A
        (torusThreaded R A (0, 1) + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1)
        (collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅)) ≠ 0 := by
  rw [collarAction_meridian_add_core h R A hA]
  obtain ⟨b, hb⟩ := exists_basis_collarAction_pow_empty h R A
  have h1 := hb 1
  rw [pow_one] at h1
  rw [← h1]
  intro h0
  have h3 := congrArg (fun y => b.repr y 1) h0
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at h3
  exact h2 h3

/-- Over the complex numbers at `A = i`, the element `(0, 1)_T + A² + A⁻²` of the skein algebra
of the torus does not kill the class of the core of the solid torus. -/
theorem collarAction_meridian_add_core_I_ne_zero
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0))) :
    collarAction h ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
        (torusThreaded ℂ (Units.mk0 Complex.I Complex.I_ne_zero) (0, 1) +
          (((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 +
            (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) ^ 2) • 1)
        (collarAction h ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
          (torusThreaded ℂ (Units.mk0 Complex.I Complex.I_ne_zero) (1, 0))
          (SkeinModule.mk o ℂ (Units.mk0 Complex.I Complex.I_ne_zero) ∅)) ≠ 0 := by
  refine collarAction_meridian_add_core_ne_zero h ℂ _ ?_ ?_
  · rw [Units.val_mk0, Complex.I_pow_four]
  · rw [Units.val_mk0, Complex.I_sq]
    norm_num

end Skein.UnknotComplement
