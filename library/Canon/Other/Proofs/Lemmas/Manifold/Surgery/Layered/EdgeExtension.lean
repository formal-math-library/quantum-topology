import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending data on the edge of the disc to the plane

A smooth function of an angle with period one is a smooth function on the punctured plane, and
multiplied by a cutoff near the circle it is smooth on the whole plane.

## Main results

* `edgePoint`: the point of the unit circle after `t` turns;
* `edgeExtension κ g`: the function of the angle, cut off inside radius about `κ`.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon

/-- The point of the unit circle after `t` turns. -/
def edgePoint (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

/-- The number of turns of a point of the plane. -/
def edgeTurns (z : ℂ) : ℝ := Complex.arg z / (2 * π)

lemma norm_edgePoint (t : ℝ) : ‖edgePoint t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma contDiff_edgePoint : ContDiff ℝ ∞ edgePoint := by
  unfold edgePoint
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

lemma exists_eq_smul_edgePoint (z : ℂ) : z = ‖z‖ • edgePoint (edgeTurns z) := by
  rw [edgePoint, edgeTurns, mul_div_cancel₀ _ two_pi_pos.ne', Complex.real_smul,
    Complex.norm_mul_exp_arg_mul_I]

lemma edgePoint_edgeTurns {z : ℂ} (h : ‖z‖ = 1) : edgePoint (edgeTurns z) = z := by
  simpa [h] using (exists_eq_smul_edgePoint z).symm

lemma edgePoint_eq_iff {s t : ℝ} : edgePoint s = edgePoint t ↔ ∃ k : ℤ, s = t + k := by
  rw [edgePoint, edgePoint, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have := congrArg Complex.im h
  simp at this
  nlinarith [two_pi_pos, mul_left_cancel₀ two_pi_pos.ne' (show 2 * π * s = 2 * π * (t + k) by
    linarith)]

lemma edgePoint_add (s t : ℝ) : edgePoint (s + t) = edgePoint s * edgePoint t := by
  rw [edgePoint, edgePoint, edgePoint, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma edgePoint_add_one (t : ℝ) : edgePoint (t + 1) = edgePoint t :=
  edgePoint_eq_iff.2 ⟨1, by simp⟩

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {g : ℝ × P → V}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A periodic function of the number of turns takes at `r • edgePoint t` its value at `t`. -/
lemma apply_edgeTurns_smul_edgePoint (hg : ∀ t p, g (t + 1, p) = g (t, p)) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (p : P) : g (edgeTurns (r • edgePoint t), p) = g (t, p) := by
  have he : edgePoint (edgeTurns (r • edgePoint t)) = edgePoint t := by
    have h := exists_eq_smul_edgePoint (r • edgePoint t)
    rw [norm_smul, norm_edgePoint, mul_one, Real.norm_eq_abs, abs_of_pos hr] at h
    exact (smul_right_injective ℂ hr.ne' h).symm
  obtain ⟨k, hk⟩ := edgePoint_eq_iff.1 he
  have h := Function.Periodic.int_mul (f := fun x => g (x, p)) (c := 1) (fun x => hg x p) k t
  rw [hk]
  simpa using h

/-- A smooth periodic function of the number of turns is smooth away from the origin. -/
lemma contDiffAt_apply_edgeTurns (hg : ∀ t p, g (t + 1, p) = g (t, p)) (hs : ContDiff ℝ ∞ g)
    {q : ℂ × P} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ (fun q : ℂ × P => g (edgeTurns q.1, q.2)) q := by
  set t₀ := edgeTurns q.1
  have hw : ContDiffAt ℝ ∞ (fun x : ℂ × P => x.1 * (q.1)⁻¹) q :=
    contDiffAt_fst.mul contDiffAt_const
  have harg : ContDiffAt ℝ ∞ Complex.arg (q.1 * (q.1)⁻¹) := by
    rw [mul_inv_cancel₀ hq]
    exact (Complex.imCLM.contDiff.contDiffAt.comp (1 : ℂ)
      ((Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Complex.log_im])
  refine (hs.contDiffAt.comp q ((contDiffAt_const (c := t₀)).add
    ((harg.comp q hw).div_const (2 * π)) |>.prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hq)] with x hx
  have hx' : x.1 * (q.1)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hq)
  have e : x.1 = ‖x.1‖ • edgePoint (t₀ + Complex.arg (x.1 * (q.1)⁻¹) / (2 * π)) := by
    have h1 := exists_eq_smul_edgePoint (x.1 * (q.1)⁻¹)
    have h2 := exists_eq_smul_edgePoint q.1
    calc x.1 = (x.1 * (q.1)⁻¹) * q.1 := (inv_mul_cancel_right₀ hq x.1).symm
      _ = (‖x.1 * (q.1)⁻¹‖ • edgePoint (edgeTurns (x.1 * (q.1)⁻¹))) *
            (‖q.1‖ • edgePoint (edgeTurns q.1)) := by rw [← h1, ← h2]
      _ = _ := by
        rw [smul_mul_smul_comm, ← norm_mul, inv_mul_cancel_right₀ hq, ← edgePoint_add, add_comm]
        rfl
  conv_lhs => rw [e]
  exact apply_edgeTurns_smul_edgePoint hg (norm_pos_iff.2 hx) _ _

/-- The cutoff in the square of the distance from the origin: zero up to `κ`, one from one on. -/
def edgeCutoff (κ : ℝ) (z : ℂ) : ℝ := smoothTransition ((Complex.normSq z - κ) / (1 - κ))

lemma contDiff_edgeCutoff (κ : ℝ) : ContDiff ℝ ∞ (edgeCutoff κ) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact smoothTransition.contDiff.comp ((h.sub contDiff_const).div_const _)

lemma edgeCutoff_mem (κ : ℝ) (z : ℂ) : 0 ≤ edgeCutoff κ z ∧ edgeCutoff κ z ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma edgeCutoff_of_norm_le {κ : ℝ} (hκ : κ < 1) {z : ℂ} (h : ‖z‖ ^ 2 ≤ κ) :
    edgeCutoff κ z = 0 :=
  smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
    (by rw [Complex.normSq_eq_norm_sq]; linarith) (by linarith)

lemma edgeCutoff_of_norm_eq {κ : ℝ} (hκ : κ < 1) {z : ℂ} (h : ‖z‖ = 1) : edgeCutoff κ z = 1 :=
  smoothTransition.one_of_one_le <| by
    rw [Complex.normSq_eq_norm_sq, h, le_div_iff₀ (by linarith)]; simp

/-- A periodic function of the number of turns, cut off away from the circle. -/
def edgeExtension (κ : ℝ) (g : ℝ × P → V) (q : ℂ × P) : V :=
  edgeCutoff κ q.1 • g (edgeTurns q.1, q.2)

/-- The cut off function is smooth everywhere. -/
lemma contDiff_edgeExtension (hg : ∀ t p, g (t + 1, p) = g (t, p)) (hs : ContDiff ℝ ∞ g) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ : κ < 1) : ContDiff ℝ ∞ (edgeExtension κ g) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases h : q.1 = 0
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    have hn : ∀ᶠ x : ℂ × P in 𝓝 q, ‖x.1‖ ^ 2 < κ :=
      ((continuous_fst.norm.pow 2).tendsto q).eventually_lt_const (by simp [h, hκ₀])
    filter_upwards [hn] with x hx
    simp [edgeExtension, edgeCutoff_of_norm_le hκ hx.le]
  · exact ((contDiff_edgeCutoff κ).comp contDiff_fst).contDiffAt.smul
      (contDiffAt_apply_edgeTurns hg hs h)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- On the circle the cut off function is the given one. -/
lemma edgeExtension_edgePoint (hg : ∀ t p, g (t + 1, p) = g (t, p)) {κ : ℝ} (hκ : κ < 1) (t : ℝ)
    (p : P) : edgeExtension κ g (edgePoint t, p) = g (t, p) := by
  rw [edgeExtension, edgeCutoff_of_norm_eq hκ (norm_edgePoint t), one_smul]
  simpa using apply_edgeTurns_smul_edgePoint hg one_pos t p

end Canon
