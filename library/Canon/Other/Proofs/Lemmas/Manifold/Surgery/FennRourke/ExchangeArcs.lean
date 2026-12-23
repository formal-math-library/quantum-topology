import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The two arcs of an exchange

In the strip `ℝ × ℂ` the circle of radius about one over the axis is cut by two radial segments,
over the points `±1/4`, into two arcs. The nearer arc runs through `(0, 1)`, the further one
through `(1/2, 1)`; both come in and leave along the radial segments.

## Main definitions

* `Canon.nearArc`, `Canon.farArc`: the two arcs, parametrised by the real line.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon

/-- A bump supported by `[-1, 1]` that is one up to `√2 / 2`, decreasing away from the origin. -/
def arcBend (y : ℝ) : ℝ := smoothTransition (2 - 2 * y ^ 2)

/-- The angle of the point `(arcBend y, y)`, in turns. -/
def arcTurn (y : ℝ) : ℝ := Complex.arg ⟨arcBend y, y⟩ / (2 * π)

/-- The distance of the point `(arcBend y, y)` from the origin. -/
def arcRadius (y : ℝ) : ℝ := ‖(⟨arcBend y, y⟩ : ℂ)‖

/-- The arc from the segment over `-1/4` to the one over `1/4` through `(0, 1)`. -/
def nearArc (y : ℝ) : ℝ × ℂ := (arcTurn y, (arcRadius y : ℂ))

/-- The arc from the segment over `3/4` to the one over `1/4` through `(1/2, 1)`. -/
def farArc (y : ℝ) : ℝ × ℂ := (1 / 2 - arcTurn y, (arcRadius y : ℂ))

lemma contDiff_arcBend : ContDiff ℝ ∞ arcBend :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma arcBend_nonneg (y : ℝ) : 0 ≤ arcBend y := smoothTransition.nonneg _

lemma arcBend_le_one (y : ℝ) : arcBend y ≤ 1 := smoothTransition.le_one _

lemma arcBend_eq_one {y : ℝ} (h : 2 * y ^ 2 ≤ 1) : arcBend y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma arcBend_zero : arcBend 0 = 1 := arcBend_eq_one (by norm_num)

lemma arcBend_neg (y : ℝ) : arcBend (-y) = arcBend y := by simp [arcBend]

lemma arcBend_eq_zero {y : ℝ} (h : 1 ≤ |y|) : arcBend y = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y])

lemma arcBend_pos {y : ℝ} (h : |y| < 1) : 0 < arcBend y :=
  smoothTransition.pos_of_pos (by nlinarith [sq_abs y, abs_nonneg y])

/-- The point `(arcBend y, y)` is off the cut of the argument. -/
lemma arcPoint_mem_slitPlane (y : ℝ) : (⟨arcBend y, y⟩ : ℂ) ∈ Complex.slitPlane := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact Or.inl (by simp [arcBend_zero])
  · exact Or.inr hy

lemma arcPoint_ne_zero (y : ℝ) : (⟨arcBend y, y⟩ : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (arcPoint_mem_slitPlane y)

private lemma contDiff_arcPoint : ContDiff ℝ ∞ fun y : ℝ => (⟨arcBend y, y⟩ : ℂ) := by
  convert Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_arcBend.prodMk contDiff_id) using 1
  funext y
  apply Complex.ext <;> simp

lemma contDiff_arcTurn : ContDiff ℝ ∞ arcTurn := by
  refine (contDiff_iff_contDiffAt.2 fun y => ?_).div_const _
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) ⟨arcBend y, y⟩ :=
    Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (arcPoint_mem_slitPlane y)).restrict_scalars ℝ)
  simpa [Function.comp_def, Complex.log_im] using
    ContDiffAt.comp (f := fun y : ℝ => (⟨arcBend y, y⟩ : ℂ)) y h contDiff_arcPoint.contDiffAt

lemma contDiff_arcRadius : ContDiff ℝ ∞ arcRadius :=
  contDiff_iff_contDiffAt.2 fun y =>
    ContDiffAt.comp (f := fun y : ℝ => (⟨arcBend y, y⟩ : ℂ)) y
      (contDiffAt_norm ℝ (arcPoint_ne_zero y)) contDiff_arcPoint.contDiffAt

lemma contDiff_nearArc : ContDiff ℝ ∞ nearArc :=
  contDiff_arcTurn.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_arcRadius)

lemma contDiff_farArc : ContDiff ℝ ∞ farArc :=
  (contDiff_const.sub contDiff_arcTurn).prodMk
    (Complex.ofRealCLM.contDiff.comp contDiff_arcRadius)

lemma arcRadius_pos (y : ℝ) : 0 < arcRadius y := norm_pos_iff.2 (arcPoint_ne_zero y)

lemma sq_arcRadius (y : ℝ) : arcRadius y ^ 2 = arcBend y ^ 2 + y ^ 2 := by
  rw [arcRadius, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma arcRadius_of_one_le {y : ℝ} (h : 1 ≤ |y|) : arcRadius y = |y| := by
  have := sq_arcRadius y
  rw [arcBend_eq_zero h, zero_pow two_ne_zero, zero_add, ← sq_abs y] at this
  exact (pow_left_inj₀ (arcRadius_pos y).le (abs_nonneg y) two_ne_zero).1 this

/-- The angle in turns, with its cosine and sine. -/
lemma arcRadius_mul_cos_sin (y : ℝ) :
    arcRadius y * cos (2 * π * arcTurn y) = arcBend y ∧
      arcRadius y * sin (2 * π * arcTurn y) = y := by
  have e : 2 * π * arcTurn y = Complex.arg ⟨arcBend y, y⟩ := by
    unfold arcTurn; field_simp
  rw [e]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

lemma arcTurn_of_le {y : ℝ} (h : y ≤ -1) : arcTurn y = -1 / 4 := by
  have h0 : arcBend y = 0 := arcBend_eq_zero (le_abs.2 (Or.inr (by linarith)))
  have : Complex.arg ⟨0, y⟩ = -(π / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, by simpa using (by linarith : y < 0)⟩
  rw [arcTurn, h0, this]
  field_simp; ring

lemma arcTurn_of_ge {y : ℝ} (h : 1 ≤ y) : arcTurn y = 1 / 4 := by
  have h0 : arcBend y = 0 := arcBend_eq_zero (le_abs.2 (Or.inl h))
  have : Complex.arg ⟨0, y⟩ = π / 2 :=
    Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by simpa using (by linarith : 0 < y)⟩
  rw [arcTurn, h0, this]
  field_simp; ring

/-- Beyond the bend the two arcs differ by a period. -/
lemma farArc_eq_nearArc_add {y : ℝ} (h : 1 ≤ |y|) :
    ∃ k : ℤ, farArc y = nearArc y + ((k : ℝ), 0) := by
  rcases le_abs.1 h with h | h
  · exact ⟨0, by simp [farArc, nearArc, arcTurn_of_ge h]; norm_num⟩
  · exact ⟨1, by simp [farArc, nearArc, arcTurn_of_le (by linarith : y ≤ -1)]; norm_num⟩

lemma abs_arcTurn_le (y : ℝ) : |arcTurn y| ≤ 1 / 4 := by
  rw [arcTurn, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have : |Complex.arg ⟨arcBend y, y⟩| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (arcBend_nonneg y)
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma arcRadius_le_two {y : ℝ} (h : |y| ≤ 2) : arcRadius y ≤ 2 := by
  rcases le_or_gt 1 |y| with h1 | h1
  · rwa [arcRadius_of_one_le h1]
  · nlinarith [sq_arcRadius y, sq_abs y, abs_nonneg y, arcBend_nonneg y, arcBend_le_one y,
      arcRadius_pos y]

lemma injective_nearArc : Function.Injective nearArc := fun y z h => by
  simp only [nearArc, Prod.ext_iff, Complex.ofReal_inj] at h
  rw [← (arcRadius_mul_cos_sin y).2, ← (arcRadius_mul_cos_sin z).2, h.1, h.2]

end Canon
