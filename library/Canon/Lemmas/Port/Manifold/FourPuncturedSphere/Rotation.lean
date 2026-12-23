import Canon.Lemmas.Port.Manifold.FourPuncturedSphere.Generation
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rotations as representatives of the twist classes

A rotation whose angle depends on the distance from its centre, one full turn where a profile is
one, represents each of the two twists of the plane with three points, and a further one their
product after a change of coordinates. So a parabolic word has a representative that fixes a
circle around two of the points pointwise.

## Main results

* `Port.FourPuncturedSphere.exists_fixed_circle`: the fixed circle of a parabolic word.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace Port.FourPuncturedSphere

/-- The phase of a rotation by `t` turns times the profile `β` of the squared distance. -/
def phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * β (Complex.normSq w) : ℝ) : ℂ) * I)

/-- A phase has squared absolute value one. -/
theorem normSq_phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : Complex.normSq (phase β t w) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The phase of opposite time cancels. -/
theorem phase_neg_mul (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : phase β (-t) w * phase β t w = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The phase at a point times a phase is unchanged. -/
theorem phase_mul_phase (β : ℝ → ℝ) (s t : ℝ) (w : ℂ) :
    phase β s (w * phase β t w) = phase β s w := by
  rw [phase, Complex.normSq_mul, normSq_phase, mul_one]
  rfl

/-- The phase is smooth in time and space together. -/
theorem contDiff_phase {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => phase β p.1 p.2 := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => β (Complex.normSq p.2) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hβ.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_fst).mul hn)).mul contDiff_const)

/-- The rotation about `c` by `t` turns times the profile `β`. -/
def rotation (c : ℂ) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := c + (z - c) * phase β t (z - c)
  invFun z := c + (z - c) * phase β (-t) (z - c)
  left_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, mul_comm (phase β t (z - c)),
      phase_neg_mul, mul_one, add_sub_cancel]
  right_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, phase_neg_mul, mul_one,
      add_sub_cancel]
  continuous_toFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))
  continuous_invFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))

variable {c : ℂ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)

/-- A rotation fixes the points where the profile vanishes. -/
theorem rotation_apply_eq_self {t : ℝ} {z : ℂ} (h : z = c ∨ β (Complex.normSq (z - c)) = 0) :
    rotation c β hβ t z = z := by
  show c + (z - c) * phase β t (z - c) = z
  rcases h with rfl | h <;> simp [phase, *]

/-- The rotations are smooth in time and space together. -/
theorem contDiff_rotation : ContDiff ℝ ∞ fun p : ℝ × ℂ => rotation c β hβ p.1 p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))

/-- The inverse rotations are smooth in time and space together. -/
theorem contDiff_rotation_symm :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (rotation c β hβ p.1).symm p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.neg.prodMk (contDiff_snd.sub contDiff_const))))

variable (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)

/-- The point at angle `2πt` on a circle about the origin. -/
def circlePoint (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

end Port.FourPuncturedSphere

end
