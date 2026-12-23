import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening an increasing height near zero

A height that starts at zero with slope between two positive bounds is deformed, through functions
that increase near zero, to one that is the identity near zero and is unchanged away from zero.
It passes on the way through a line of small slope.
-/

noncomputable section

open scoped ContDiff
open Set
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

/-- The cut-off that is `0` up to `r / 2` and `1` from `r` on. -/
def endCutoff (r s : ℝ) : ℝ := smoothTransition (2 * s / r - 1)

lemma contDiff_endCutoff (r : ℝ) : ContDiff ℝ ∞ (endCutoff r) := by
  unfold endCutoff
  exact smoothTransition.contDiff.comp (by fun_prop)

lemma endCutoff_mem (r s : ℝ) : endCutoff r s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma endCutoff_eq_zero {r s : ℝ} (hr : 0 < r) (h : s ≤ r / 2) : endCutoff r s = 0 := by
  apply smoothTransition.zero_of_nonpos
  have : 2 * s / r ≤ 1 := by rw [div_le_one hr]; linarith
  linarith

lemma endCutoff_eq_one {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : endCutoff r s = 1 := by
  apply smoothTransition.one_of_one_le
  have : 2 ≤ 2 * s / r := by rw [le_div_iff₀ hr]; linarith
  linarith

lemma monotone_endCutoff {r : ℝ} (hr : 0 < r) : Monotone (endCutoff r) := fun a b h => by
  apply smoothTransition.monotone
  gcongr

lemma deriv_endCutoff_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ deriv (endCutoff r) s :=
  (monotone_endCutoff hr).deriv_nonneg

/-- Outside `[r / 2, r]` the cut-off is constant. -/
lemma deriv_endCutoff_eq_zero {r s : ℝ} (hr : 0 < r) (h : s < r / 2 ∨ r < s) :
    deriv (endCutoff r) s = 0 := by
  rcases h with h | h
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((eventually_lt_nhds h).mono fun y hy => endCutoff_eq_zero hr hy.le), deriv_const]
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      ((eventually_gt_nhds h).mono fun y hy => endCutoff_eq_one hr hy.le), deriv_const]

/-- The height with the identity near zero: from the identity to the line of slope `c / 4`
through `(0, δ)`, and from that back to the given height. -/
def straightHeight (c δ ε : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - endCutoff ε s) * ((1 - endCutoff δ s) * s + endCutoff δ s * (δ + c / 4 * s)) +
    endCutoff ε s * g s

variable {c C δ ε : ℝ} {g : ℝ → ℝ}

lemma straightHeight_eq_self (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε / 2) {s : ℝ}
    (h : s ≤ δ / 2) : straightHeight c δ ε g s = s := by
  simp [straightHeight, endCutoff_eq_zero hδ h, endCutoff_eq_zero hε (by linarith : s ≤ ε / 2)]

lemma straightHeight_eq (hε : 0 < ε) {s : ℝ} (h : ε ≤ s) : straightHeight c δ ε g s = g s := by
  simp [straightHeight, endCutoff_eq_one hε h]

/-- The straightened height increases on `[0, ε]` when the given one has slope at least `c` there
and the line is low enough. -/
theorem derivWithin_straightHeight_pos (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hδε : δ ≤ ε / 2) (hδc : δ ≤ c * ε / 4) (hg : DifferentiableOn ℝ g (Icc 0 1))
    (hg' : ∀ s ∈ Icc (0 : ℝ) ε, c ≤ derivWithin g (Icc 0 1) s)
    (hlow : ∀ s ∈ Icc (0 : ℝ) ε, c * s ≤ g s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ε) :
    0 < derivWithin (straightHeight c δ ε g) (Icc 0 1) s := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hε1⟩
  have hu := uniqueDiffOn_Icc zero_lt_one s hsI
  have hdχ : ∀ r, HasDerivWithinAt (endCutoff r) (deriv (endCutoff r) s) (Icc 0 1) s := fun r =>
    ((contDiff_endCutoff r).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have hid := hasDerivWithinAt_id s (Icc (0 : ℝ) 1)
  have hq : HasDerivWithinAt
      (fun y => (1 - endCutoff δ y) * y + endCutoff δ y * (δ + c / 4 * y))
      ((1 - endCutoff δ s) + endCutoff δ s * (c / 4) +
        deriv (endCutoff δ) s * (δ + c / 4 * s - s)) (Icc 0 1) s :=
    ((((hdχ δ).const_sub 1).mul hid).add
      ((hdχ δ).mul ((hid.const_mul (c / 4)).const_add δ))).congr_deriv (by simp; ring)
  have hN : HasDerivWithinAt (straightHeight c δ ε g)
      ((1 - endCutoff ε s) * ((1 - endCutoff δ s) + endCutoff δ s * (c / 4) +
          deriv (endCutoff δ) s * (δ + c / 4 * s - s)) +
        endCutoff ε s * derivWithin g (Icc 0 1) s +
        deriv (endCutoff ε) s * (g s -
          ((1 - endCutoff δ s) * s + endCutoff δ s * (δ + c / 4 * s)))) (Icc 0 1) s :=
    ((((hdχ ε).const_sub 1).mul hq).add
      ((hdχ ε).mul (hg s hsI).hasDerivWithinAt)).congr_deriv (by simp; ring)
  rw [hN.derivWithin hu]
  obtain ⟨a0, a1⟩ := endCutoff_mem δ s
  obtain ⟨b0, b1⟩ := endCutoff_mem ε s
  have h1 : 0 ≤ deriv (endCutoff δ) s * (δ + c / 4 * s - s) := by
    by_cases h : s ≤ δ
    · exact mul_nonneg (deriv_endCutoff_nonneg hδ s) (by nlinarith [hs.1])
    · rw [deriv_endCutoff_eq_zero hδ (.inr (not_le.1 h)), zero_mul]
  have h2 : 0 ≤ deriv (endCutoff ε) s * (g s -
      ((1 - endCutoff δ s) * s + endCutoff δ s * (δ + c / 4 * s))) := by
    by_cases h : s < ε / 2
    · rw [deriv_endCutoff_eq_zero hε (.inl h), zero_mul]
    · rw [endCutoff_eq_one hδ (by linarith [not_lt.1 h] : δ ≤ s)]
      refine mul_nonneg (deriv_endCutoff_nonneg hε s) ?_
      nlinarith [hlow s hs, mul_nonneg hc.le (sub_nonneg.2 (not_lt.1 h))]
  have h3 : 0 < (1 - endCutoff δ s) + endCutoff δ s * (c / 4) := by
    rcases eq_or_lt_of_le a1 with h | h
    · rw [h]; linarith
    · nlinarith
  have h4 : 0 < (1 - endCutoff ε s) * ((1 - endCutoff δ s) + endCutoff δ s * (c / 4)) +
      endCutoff ε s * derivWithin g (Icc 0 1) s := by
    rcases eq_or_lt_of_le b1 with h | h
    · rw [h]; nlinarith [hg' s hs]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h3)
        (mul_nonneg b0 (by linarith [hg' s hs]))
  nlinarith [mul_nonneg (sub_nonneg.2 b1) h1]

lemma contDiffOn_straightHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f σ : E → ℝ} {A : Set E} {G : E → ℝ} (hσ : ContDiffOn ℝ ∞ σ A) (hf : ContDiffOn ℝ ∞ f A)
    (hG : ∀ v ∈ A, G v = straightHeight c δ ε (fun _ => f v) (σ v)) : ContDiffOn ℝ ∞ G A := by
  refine ContDiffOn.congr ?_ hG
  have hcut : ∀ r, ContDiffOn ℝ ∞ (fun v => endCutoff r (σ v)) A := fun r =>
    (contDiff_endCutoff r).comp_contDiffOn hσ
  exact ((contDiffOn_const.sub (hcut ε)).mul
    (((contDiffOn_const.sub (hcut δ)).mul hσ).add
      ((hcut δ).mul (contDiffOn_const.add (contDiffOn_const.mul hσ))))).add ((hcut ε).mul hf)

end Canon.SurfaceStringLink
