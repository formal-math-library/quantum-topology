import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Semicircles on the real axis as arcs

The semicircle on two real points, traversed from the first to the second with constant speed, and
its parameter as a function of the point. Two semicircles whose ends are not linked are disjoint.

## Main declarations

* `Canon.PlaneCurves.semicircleArc`: the semicircle from one real point to another.
* `Canon.PlaneCurves.semicircleParam`: its parameter.
* `Canon.PlaneCurves.semicircleArc_ne`: unlinked semicircles are disjoint.
-/

noncomputable section

open Complex Set Filter
open scoped Topology ContDiff Real

namespace Canon.PlaneCurves

variable {a b a' b' t : ℝ} {z : ℂ}

/-- The semicircle in the upper half plane from `a` to `b`. -/
def semicircleArc (a b t : ℝ) : ℂ :=
  ⟨(a + b) / 2 + (a - b) / 2 * Real.cos (π * t), |a - b| / 2 * Real.sin (π * t)⟩

/-- The parameter of a point of the semicircle from `a` to `b`. -/
def semicircleParam (a b : ℝ) (z : ℂ) : ℝ :=
  arg (⟨z.im, ((a + b) / 2 - z.re) * (|a - b| / (a - b))⟩ : ℂ) / π + 1 / 2

@[simp] lemma semicircleArc_zero : semicircleArc a b 0 = a := by
  apply Complex.ext <;> simp [semicircleArc]; ring

@[simp] lemma semicircleArc_one : semicircleArc a b 1 = b := by
  apply Complex.ext <;> simp [semicircleArc]; ring

/-- The semicircle traversed backwards. -/
lemma semicircleArc_swap (a b t : ℝ) : semicircleArc b a t = semicircleArc a b (1 - t) := by
  apply Complex.ext <;> simp only [semicircleArc, mul_sub, mul_one, Real.cos_pi_sub,
    Real.sin_pi_sub, abs_sub_comm b a] <;> ring

lemma semicircleArc_mem (ht : t ∈ Icc (0 : ℝ) 1) :
    semicircleArc a b t ∈ semicircle ((a + b) / 2) (|a - b| / 2) := by
  refine ⟨mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2)), ?_⟩
  rw [Complex.norm_def, ← Real.sqrt_sq (by positivity : 0 ≤ |a - b| / 2)]
  congr 1
  simp only [semicircleArc, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  have h1 := Real.sin_sq_add_cos_sq (π * t)
  have h2 := sq_abs (a - b)
  linear_combination (|a - b| ^ 2 / 4) * h1 + (-(Real.cos (π * t) ^ 2) / 4) * h2

lemma contDiff_semicircleArc : ContDiff ℝ ∞ (semicircleArc a b) := by
  have h : semicircleArc a b = fun t : ℝ => (((a + b) / 2 + (a - b) / 2 * Real.cos (π * t) : ℝ) : ℂ)
      + ((|a - b| / 2 * Real.sin (π * t) : ℝ) : ℂ) * I := by
    funext t
    exact (mk_eq_add_mul_I _ _)
  rw [h]
  exact (ofRealCLM.contDiff.comp (contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))).add
      ((ofRealCLM.contDiff.comp (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const)

/-- Semicircles on smoothly moving ends that stay apart move smoothly. -/
lemma contDiff_semicircleArc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B T : E → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hT : ContDiff ℝ ∞ T)
    (hne : ∀ x, A x ≠ B x) : ContDiff ℝ ∞ fun x => semicircleArc (A x) (B x) (T x) := by
  have habs : ContDiff ℝ ∞ fun x => |A x - B x| :=
    (hA.sub hB).abs fun x => sub_ne_zero.2 (hne x)
  have hπ : ContDiff ℝ ∞ fun x => π * T x := contDiff_const.mul hT
  simp only [semicircleArc, mk_eq_add_mul_I]
  exact (ofRealCLM.contDiff.comp (((hA.add hB).div_const 2).add
    (((hA.sub hB).div_const 2).mul (Real.contDiff_cos.comp hπ)))).add
      ((ofRealCLM.contDiff.comp ((habs.div_const 2).mul (Real.contDiff_sin.comp hπ))).mul
        contDiff_const)

lemma hasDerivAt_semicircleArc (t : ℝ) : HasDerivAt (semicircleArc a b)
    ⟨-((a - b) / 2 * (π * Real.sin (π * t))), |a - b| / 2 * (π * Real.cos (π * t))⟩ t := by
  have h := (hasDerivAt_id' t).const_mul π
  rw [mul_one] at h
  have h1 := (((Real.hasDerivAt_cos _).comp t h).const_mul ((a - b) / 2)).const_add ((a + b) / 2)
  have h2 := ((Real.hasDerivAt_sin _).comp t h).const_mul (|a - b| / 2)
  have h3 := (h1.ofReal_comp).add ((h2.ofReal_comp).mul_const I)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · apply Complex.ext <;>
      simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im] <;> ring
  · exact (mk_eq_add_mul_I _ _)

/-- The parameter of a point of the semicircle lies in the unit interval and gives it back. -/
lemma semicircleArc_param (hab : a ≠ b) (hz : z ∈ semicircle ((a + b) / 2) (|a - b| / 2)) :
    semicircleParam a b z ∈ Icc (0 : ℝ) 1 ∧ semicircleArc a b (semicircleParam a b z) = z := by
  obtain ⟨hz0, hz⟩ := hz
  set σ := |a - b| / (a - b) with hσ
  set q : ℂ := ⟨z.im, ((a + b) / 2 - z.re) * σ⟩ with hq
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  have hσ2 : σ * σ = 1 := by
    rw [hσ, div_mul_div_comm, ← abs_mul, abs_of_nonneg (mul_self_nonneg _),
      div_self (mul_ne_zero hd hd)]
  have hnorm : ‖q‖ = |a - b| / 2 := by
    rw [← hz, Complex.norm_def, Complex.norm_def]
    congr 1
    simp only [hq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    linear_combination ((a + b) / 2 - z.re) ^ 2 * hσ2
  have harg := abs_le.1 ((abs_arg_le_pi_div_two_iff (z := q)).2 hz0)
  have hθ : π * semicircleParam a b z = arg q + π / 2 := by
    rw [semicircleParam, mul_add, mul_div_cancel₀ _ Real.pi_ne_zero]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (mul_nonneg_iff_of_pos_left Real.pi_pos).1 ?_
    rw [hθ]; linarith
  · refine le_of_mul_le_mul_left (le_of_le_of_eq ?_ (mul_one π).symm) Real.pi_pos
    rw [hθ]; linarith
  · apply Complex.ext
    · simp only [semicircleArc, hθ, Real.cos_add_pi_div_two]
      have := norm_mul_sin_arg q
      rw [hnorm] at this
      rw [show (a - b) / 2 = |a - b| / 2 * σ by
        rw [hσ]; field_simp; rw [sq_abs]]
      simp only [hq] at this ⊢
      linear_combination (-σ) * this - ((a + b) / 2 - z.re) * hσ2
    · simp only [semicircleArc, hθ, Real.sin_add_pi_div_two]
      rw [← hnorm, norm_mul_cos_arg]

/-- The parameter inverts the semicircle. -/
lemma semicircleParam_arc (hab : a ≠ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    semicircleParam a b (semicircleArc a b t) = t := by
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  have hpt : π * t ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩
  have e : (⟨(semicircleArc a b t).im, ((a + b) / 2 - (semicircleArc a b t).re) *
      (|a - b| / (a - b))⟩ : ℂ) = ((|a - b| / 2 : ℝ) : ℂ) *
        (cos ((π * t - π / 2 : ℝ) : ℂ) + sin ((π * t - π / 2 : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    apply Complex.ext <;>
      simp only [semicircleArc, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    · ring
    · field_simp
      ring
  rw [semicircleParam, e, arg_mul_cos_add_sin_mul_I (by positivity)
    ⟨by linarith [hpt.1, Real.pi_pos], by linarith [hpt.2, Real.pi_pos]⟩]
  field_simp
  ring

/-- The parameter is smooth round the semicircle. -/
lemma exists_contDiffOn_semicircleParam (hab : a ≠ b) :
    ∃ V, IsOpen V ∧ semicircle ((a + b) / 2) (|a - b| / 2) ⊆ V ∧
      ContDiffOn ℝ ∞ (semicircleParam a b) V := by
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  set q : ℂ → ℂ := fun w => ⟨w.im, ((a + b) / 2 - w.re) * (|a - b| / (a - b))⟩
  have hqs : ContDiff ℝ ∞ q := by
    have e : q = fun w : ℂ => ((w.im : ℝ) : ℂ) +
        ((((a + b) / 2 - w.re) * (|a - b| / (a - b)) : ℝ) : ℂ) * I :=
      funext fun w => mk_eq_add_mul_I _ _
    rw [e]
    exact (ofRealCLM.contDiff.comp imCLM.contDiff).add ((ofRealCLM.contDiff.comp
      ((contDiff_const.sub reCLM.contDiff).mul contDiff_const)).mul contDiff_const)
  refine ⟨q ⁻¹' slitPlane, isOpen_slitPlane.preimage hqs.continuous, fun z hz => ?_, fun z hz => ?_⟩
  · rcases hz.1.eq_or_lt with h | h
    · refine mem_slitPlane_iff.2 (.inr (mul_ne_zero ?_ (div_ne_zero (by simpa using hd) hd)))
      intro e
      have h2 := hz.2
      rw [show z - (((a + b) / 2 : ℝ) : ℂ) = 0 by
        apply Complex.ext
        · simp; linarith
        · simp [h.symm], norm_zero] at h2
      exact hd (abs_eq_zero.1 (by linarith))
    · exact mem_slitPlane_iff.2 (.inl h)
  have harg : ContDiffAt ℝ ∞ arg (q z) :=
    (imCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_log hz).restrict_scalars ℝ)).congr_of_eventuallyEq
      (.of_forall fun w => (log_im w).symm)
  exact (((harg.comp z hqs.contDiffAt).div_const _).add contDiffAt_const).contDiffWithinAt

lemma injOn_semicircleArc (hab : a ≠ b) : InjOn (semicircleArc a b) (Icc 0 1) :=
  fun s hs t ht e => by
    rw [← semicircleParam_arc hab hs, e, semicircleParam_arc hab ht]

lemma image_semicircleArc (hab : a ≠ b) :
    semicircleArc a b '' Icc 0 1 = semicircle ((a + b) / 2) (|a - b| / 2) :=
  Subset.antisymm (image_subset_iff.2 fun _ ht => semicircleArc_mem ht) fun _ hz =>
    ⟨_, semicircleArc_param hab hz⟩

/-- The semicircle on two different points is an arc. -/
lemma isHalfPlaneArc_semicircleArc (hab : a ≠ b) : IsHalfPlaneArc (semicircleArc a b) := by
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiff_semicircleArc.contDiffOn⟩, fun t _ e => ?_,
    injOn_semicircleArc hab, fun t ht => ?_, by simp, by simp, ?_, ?_⟩
  · rw [(hasDerivAt_semicircleArc t).deriv, Complex.ext_iff] at e
    simp [hd, Real.pi_ne_zero] at e
    have := Real.sin_sq_add_cos_sq (π * t)
    rw [e.1, e.2] at this
    norm_num at this
  · refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) ?_)
    exact mul_lt_of_lt_one_right Real.pi_pos ht.2
  · rw [(hasDerivAt_semicircleArc 0).deriv]
    simp [hd, Real.pi_ne_zero]
  · rw [(hasDerivAt_semicircleArc 1).deriv]
    simp [hd, Real.pi_ne_zero]

/-- Points of a semicircle have the square of the height `(x - a) * (b - x)`. -/
lemma im_sq_of_mem_semicircle (hz : z ∈ semicircle ((a + b) / 2) (|a - b| / 2)) :
    z.im ^ 2 = (z.re - a) * (b - z.re) := by
  have h := congrArg (· ^ 2) hz.2
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
    div_pow, sq_abs] at h
  linear_combination h

/-- Semicircles with four different ends that are not linked are disjoint. -/
theorem semicircleArc_ne (h1 : a' ≠ a) (h2 : a' ≠ b) (h3 : b' ≠ a) (h4 : b' ≠ b)
    (hunlinked : a' ∈ uIoo a b ↔ b' ∈ uIoo a b) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : semicircleArc a b s ≠ semicircleArc a' b' t := by
  intro e
  have A := im_sq_of_mem_semicircle (semicircleArc_mem (a := a) (b := b) hs)
  have B := im_sq_of_mem_semicircle (semicircleArc_mem (a := a') (b := b') ht)
  rw [← e] at B
  set x := (semicircleArc a b s).re
  set y := (semicircleArc a b s).im
  rcases (semicircleArc_mem (a := a) (b := b) hs).1.eq_or_lt with h0 | h0
  · have hy : y = 0 := h0.symm
    rw [hy] at A B
    have A' := mul_eq_zero.1 (show (x - a) * (b - x) = 0 by linarith)
    have B' := mul_eq_zero.1 (show (x - a') * (b' - x) = 0 by linarith)
    rcases A' with A' | A' <;> rcases B' with B' | B'
    exacts [h1 (by linarith), h3 (by linarith), h2 (by linarith), h4 (by linarith)]
  have hy : 0 < y ^ 2 := pow_pos h0 2
  have hmm : ∀ p q : ℝ, (x - p) * (q - x) = (x - min p q) * (max p q - x) := fun p q => by
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  rw [hmm] at A B
  simp only [uIoo, mem_Ioo] at hunlinked
  have hin : ∀ l r : ℝ, l ≤ r → y ^ 2 = (x - l) * (r - x) → l < x ∧ x < r := fun l r h hP => by
    constructor <;> nlinarith
  obtain ⟨A1, A2⟩ := hin _ _ min_le_max A
  obtain ⟨B1, B2⟩ := hin _ _ min_le_max B
  have hmem : ∀ c : ℝ, c ≠ a → c ≠ b → c ≠ min a b ∧ c ≠ max a b := fun c ha hb => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨ha, hb⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hb, ha⟩
  obtain ⟨c1, c2⟩ := hmem a' h1 h2
  obtain ⟨c3, c4⟩ := hmem b' h3 h4
  set l := min a b
  set r := max a b
  rcases le_total a' b' with h | h
  · simp only [min_eq_left h, max_eq_right h] at B B1 B2
    by_cases hin' : l < a' ∧ a' < r
    · obtain ⟨-, d⟩ := hunlinked.1 hin'
      nlinarith [mul_pos (sub_pos.2 hin'.1) (sub_pos.2 A2), mul_pos (sub_pos.2 d) (sub_pos.2 B1)]
    · have ha : a' < l := lt_of_le_of_ne (not_lt.1 fun e => hin' ⟨e, B1.trans A2⟩) c1
      have hb : r < b' := lt_of_le_of_ne (not_lt.1 fun e => hin'
        (hunlinked.2 ⟨A1.trans B2, e⟩)) c4.symm
      nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 A2), mul_pos (sub_pos.2 hb) (sub_pos.2 B1)]
  · simp only [min_eq_right h, max_eq_left h] at B B1 B2
    by_cases hin' : l < b' ∧ b' < r
    · obtain ⟨-, d⟩ := hunlinked.2 hin'
      nlinarith [mul_pos (sub_pos.2 hin'.1) (sub_pos.2 A2), mul_pos (sub_pos.2 d) (sub_pos.2 B1)]
    · have hb : b' < l := lt_of_le_of_ne (not_lt.1 fun e => hin' ⟨e, B1.trans A2⟩) c3
      have ha : r < a' := lt_of_le_of_ne (not_lt.1 fun e => hin'
        (hunlinked.1 ⟨A1.trans B2, e⟩)) c2.symm
      nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 A2), mul_pos (sub_pos.2 ha) (sub_pos.2 B1)]

end Canon.PlaneCurves
