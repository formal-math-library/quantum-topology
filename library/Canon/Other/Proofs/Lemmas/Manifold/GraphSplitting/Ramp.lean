import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Ramps for the tubes and angles of horizontal directions

A ramp is an increasing function of the axis of a tube that becomes, near each of the two ends, the
parameter in which the end of an edge runs straight into its ball.

## Main results

* `exists_ramp`: ramps with prescribed rates at the two ends;
* `exists_angle`: a horizontal vector is its length times the vector of some angle.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Canon.GraphSplitting

/-- An increasing smooth function that is a given rate divided by the distance to `4` near the
right end, and minus another such one near the left end. -/
theorem exists_ramp {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, 0 < deriv β s) ∧
      ∀ s, 1 / 4 ≤ s → s ≤ 5 / 2 →
        β s = A / (c * (4 - s)) ∧ β (-s) = -(B / (c * (4 - s))) := by
  set κ : ℝ → ℝ := fun s => smoothTransition (2 * s + 1 / 2)
  set g : ℝ → ℝ := fun s => (A * κ s / (4 - s) - B * κ (-s) / (4 + s)) / c
  set σ := squashTo 3 (1 / 4)
  have hκ : ContDiff ℝ ∞ κ :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hκ1 : ∀ s, 1 / 4 ≤ s → κ s = 1 ∧ κ (-s) = 0 := fun s hs =>
    ⟨smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)⟩
  have hσ : ∀ s, |σ s| < 4 := fun s => by
    have := abs_squashTo_lt (a := 3) (δ := 1 / 4) (by norm_num) (by norm_num) s
    linarith
  have hg : ∀ x, |x| < 4 → ContDiffAt ℝ ∞ g x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    refine (((contDiffAt_const.mul hκ.contDiffAt).div (contDiffAt_const.sub contDiffAt_id) ?_).sub
      ((contDiffAt_const.mul (hκ.contDiffAt.comp x contDiffAt_id.neg)).div
        (contDiffAt_const.add contDiffAt_id) ?_)).div_const c <;> simp <;> linarith
  have hgd : ∀ x, |x| < 4 → 0 < deriv g x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have hd0 : ∀ u, 0 ≤ deriv smoothTransition u := fun u => by
      by_cases h : u ≤ 0 ∨ 1 ≤ u
      · exact (deriv_smoothTransition_eq_zero h).ge
      · push Not at h
        exact (deriv_smoothTransition_pos h.1 h.2).le
    have hd : ∀ u, HasDerivAt κ (deriv smoothTransition (2 * u + 1 / 2) * 2) u := fun u =>
      ((smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt).comp
        u (by simpa using ((hasDerivAt_id u).const_mul 2).add_const (1 / 2))
    have hκn : HasDerivAt (fun u => κ (-u))
        (deriv smoothTransition (2 * -x + 1 / 2) * 2 * -1) x :=
      (hd (-x)).comp x (hasDerivAt_neg x)
    have h := ((((hd x).const_mul A).div ((hasDerivAt_id x).const_sub 4) (by simp; linarith)).sub
      ((hκn.const_mul B).div ((hasDerivAt_id x).const_add 4) (by simp; linarith))).div_const c
    rw [show deriv g x = _ from h.deriv]
    refine div_pos ?_ hc
    have e1 := hd0 (2 * x + 1 / 2)
    have e2 := hd0 (2 * -x + 1 / 2)
    have k0 : ∀ u, 0 ≤ κ u := fun u => smoothTransition.nonneg _
    have k1 : 0 < A * κ x / (4 - x) ^ 2 + B * κ (-x) / (4 + x) ^ 2 := by
      have p1 : 0 < (4 - x) ^ 2 := pow_pos (by linarith) 2
      have p2 : 0 < (4 + x) ^ 2 := pow_pos (by linarith) 2
      rcases le_or_gt 0 x with h0 | h0
      · have : 0 < κ x := smoothTransition.pos_of_pos (by linarith)
        have := k0 (-x)
        positivity
      · have : 0 < κ (-x) := smoothTransition.pos_of_pos (by linarith)
        have := k0 x
        positivity
    have t1 : 0 ≤ A * (deriv smoothTransition (2 * x + 1 / 2) * 2) / (4 - x) :=
      div_nonneg (by positivity) (by linarith)
    have t2 : 0 ≤ B * (deriv smoothTransition (2 * -x + 1 / 2) * 2) / (4 + x) :=
      div_nonneg (by positivity) (by linarith)
    have hx1 : 4 - x ≠ 0 := by linarith
    have hx2 : 4 + x ≠ 0 := by linarith
    calc 0 < A * (deriv smoothTransition (2 * x + 1 / 2) * 2) / (4 - x) +
          B * (deriv smoothTransition (2 * -x + 1 / 2) * 2) / (4 + x) +
          (A * κ x / (4 - x) ^ 2 + B * κ (-x) / (4 + x) ^ 2) := by linarith
      _ = _ := by simp only [id_eq]; field_simp; ring
  refine ⟨fun s => g (σ s), contDiff_iff_contDiffAt.2 fun s => (hg _ (hσ s)).comp s
    contDiff_squashTo.contDiffAt, fun s => ?_, fun s hs hs' => ?_⟩
  · have h1 : HasDerivAt σ (deriv σ s) s :=
      ((contDiff_squashTo.differentiable (by simp)) s).hasDerivAt
    have h2 : HasDerivAt g (deriv g (σ s)) (σ s) :=
      ((hg _ (hσ s)).differentiableAt (by simp)).hasDerivAt
    rw [show deriv (fun s => g (σ s)) s = _ from (h2.comp s h1).deriv]
    exact mul_pos (hgd _ (hσ s)) (deriv_squashTo_pos (by norm_num) s)
  · have e : σ s = s := squashTo_eq_self (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e' : σ (-s) = -s := squashTo_eq_self (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨hk, hk'⟩ := hκ1 s hs
    simp only [g, e, e', neg_neg, hk, hk']
    constructor <;> field_simp <;> ring

/-- A horizontal vector is its length times the horizontal unit vector of some angle. -/
theorem exists_angle {W : EuclideanSpace ℝ (Fin 3)} (hW : W 2 = 0) :
    ∃ θ, W = ‖W‖ • Skein.radialVector θ := by
  set z : ℂ := ⟨W 0, W 1⟩
  have hn : ‖z‖ = ‖W‖ := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq, Complex.normSq_apply]
    congr 1
    simp [z, Fin.sum_univ_three, hW, pow_two]
  have hcos := Complex.norm_mul_cos_arg z
  have hsin := Complex.norm_mul_sin_arg z
  refine ⟨z.arg, ?_⟩
  rw [hn] at hcos hsin
  ext l
  fin_cases l <;> simp [Skein.radialVector, hW, hcos, hsin, z]

end Canon.GraphSplitting

end
