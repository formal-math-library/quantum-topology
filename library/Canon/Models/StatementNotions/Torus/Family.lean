/-
The loop of a pair of parallels that is born and capped off, and its motion to a round circle.
-/
import Canon.Lemmas.StatementNotions.CapCup
import Canon.Models.StatementNotions.Torus.Isotopy

/-!
# The loop of a pair

A pair of parallels that is born and capped off again sweeps a torus over a loop of pairs.  The
loop moves, off the other parallels, to a small round circle high up in the disc.

## Main definitions and results

* `StatementNotions.pairLoop k i s`: the loops, the first one at the time `0`.
* `StatementNotions.freePairs k i`: the pairs off the other parallels.
* `StatementNotions.isLoopFamily_pairLoop`: the loops move as they should.
-/

open scoped Manifold ContDiff Topology
open Lasagna Lasagna.Shape Metric Set Function Filter

noncomputable section

namespace StatementNotions

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The parameter of the arc of the pair as a function of the cosine of the angle of the loop. -/
def pairTime (x : ℝ) : ℝ := Real.smoothTransition (3 * (Real.arccos x / Real.pi) - 1)

theorem contDiff_pairTime : ContDiff ℝ ∞ pairTime := by
  have hπ := Real.pi_pos
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContinuousAt (fun x => 3 * (Real.arccos x / Real.pi) - 1) x := by
    have := Real.continuous_arccos
    fun_prop
  by_cases h1 : x = 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : 3 * (Real.arccos x / Real.pi) - 1 < 0 := by simp [h1]
    filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  by_cases h2 : x = -1
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h : 1 < 3 * (Real.arccos x / Real.pi) - 1 := by
      rw [h2, Real.arccos_neg_one, div_self hπ.ne']
      norm_num
    filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  exact Real.smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const.mul
    ((Real.contDiffAt_arccos h2 h1).div_const _)).sub contDiffAt_const)

theorem pairTime_mem (x : ℝ) : pairTime x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem pairTime_neg (x : ℝ) : pairTime (-x) = 1 - pairTime x := by
  rw [pairTime, pairTime, Real.arccos_neg, ← Real.smoothTransition_one_sub, sub_div,
    div_self Real.pi_pos.ne']
  ring_nf

theorem pairTime_lt_half {x : ℝ} (hx : 0 < x) : pairTime x < 1 / 2 := by
  refine Real.smoothTransition_lt_half ?_
  have h := (div_lt_div_iff_of_pos_right Real.pi_pos).2 (Real.arccos_lt_pi_div_two.2 hx)
  rw [div_div, mul_comm, ← div_div, div_self Real.pi_pos.ne'] at h
  linarith

/-- In the middle the parameter falls with the cosine. -/
theorem hasDerivAt_pairTime_zero :
    pairTime 0 = 1 / 2 ∧ HasDerivAt pairTime (-(6 / Real.pi)) 0 := by
  have h0 : 3 * (Real.arccos 0 / Real.pi) - 1 = 1 / 2 := by
    rw [Real.arccos_zero]
    field_simp
    norm_num
  refine ⟨by rw [pairTime, h0, Real.smoothTransition_half], ?_⟩
  have h1 : HasDerivAt (fun x => 3 * (Real.arccos x / Real.pi) - 1) (3 * (-1 / Real.pi)) 0 := by
    have h := Real.hasDerivAt_arccos (x := 0) (by norm_num) (by norm_num)
    have e : -(1 / √(1 - (0 : ℝ) ^ 2)) = -1 := by norm_num
    rw [e] at h
    exact ((h.div_const Real.pi).const_mul 3).sub_const 1
  have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := Real.smoothTransition)
    (by rw [h0]; exact Real.smoothTransition_hasDerivAt_half) h1
  exact h2.congr_deriv (by ring)

/-- **The loops of a pair.**  At the time `0` the loop runs along the arc of the pair and back, at
the time `1` it is a round circle. -/
def pairLoop (s u : ℝ) : ℝ × ℂ :=
  (8 / 11 + ((1 - s) * (2 / 11) + s * (3 / 100)) * Real.sin (2 * Real.pi * u),
    (1 - s) • bornArc k i (pairTime (Real.cos (2 * Real.pi * u))) +
      s • (((3 / 100 * Real.cos (2 * Real.pi * u) : ℝ) : ℂ) + 20 * Complex.I))

/-- The pairs of the open shell off the parallels of a cable. -/
def freePairs : Set (ℝ × ℂ) :=
  {p | p.1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ a : Strand k, a.1 = i → p.2 ≠ a.point}

theorem isOpen_freePairs : IsOpen (freePairs k i) := by
  have e : freePairs k i = Prod.fst ⁻¹' Ioo (1 / 2 : ℝ) 1 ∩
      Prod.snd ⁻¹' (Strand.point '' {a : Strand k | a.1 = i})ᶜ := by
    ext p
    exact and_congr_right fun _ =>
      ⟨fun h ⟨a, ha, e⟩ => h a ha e.symm, fun h a ha e => h ⟨a, ha, e.symm⟩⟩
  rw [e]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (((toFinite _).image _).isClosed.isOpen_compl.preimage continuous_snd)

/-- The loops depend smoothly on time and parameter. -/
theorem contDiff_pairLoop : ContDiff ℝ ∞ fun q : ℝ × ℝ => pairLoop k i q.1 q.2 := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2 := contDiff_const.mul contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.1 := contDiff_const.sub contDiff_fst
  refine (contDiff_const.add (((h1.mul contDiff_const).add (contDiff_fst.mul contDiff_const)).mul
    (Real.contDiff_sin.comp hu))).prodMk ((h1.smul ((contDiff_bornArc k i).comp
      (contDiff_pairTime.comp (Real.contDiff_cos.comp hu)))).add (contDiff_fst.smul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.comp hu))).add
          contDiff_const)))

/-- At the heights where the radius stands still the loop moves across the disc. -/
theorem deriv_pairLoop (s u : ℝ) :
    (deriv (pairLoop k i s) u).1 =
      ((1 - s) * (2 / 11) + s * (3 / 100)) * (2 * Real.pi * Real.cos (2 * Real.pi * u)) ∧
    (Real.cos (2 * Real.pi * u) = 0 → (deriv (pairLoop k i s) u).2.re =
      Real.sin (2 * Real.pi * u) * ((1 - s) * (12 * (deriv (bornArc k i) (1 / 2)).re) -
        s * (3 / 100 * (2 * Real.pi)))) := by
  have h0 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have harc : ContDiff ℝ ∞ (bornArc k i ∘ pairTime) := (contDiff_bornArc k i).comp contDiff_pairTime
  have h1 : HasDerivAt (fun u : ℝ => (bornArc k i ∘ pairTime) (Real.cos (2 * Real.pi * u)))
      ((-Real.sin (2 * Real.pi * u) * (2 * Real.pi)) •
        deriv (bornArc k i ∘ pairTime) (Real.cos (2 * Real.pi * u))) u :=
    (harc.differentiable (by simp) _).hasDerivAt.scomp u h0.cos
  have h2 := ((h0.cos.const_mul (3 / 100)).ofReal_comp.add_const (20 * Complex.I)).const_smul s
  have h := ((h0.sin.const_mul ((1 - s) * (2 / 11) + s * (3 / 100))).const_add (8 / 11)).prodMk
    ((h1.const_smul (1 - s)).add h2)
  have hd : deriv (pairLoop k i s) u = _ := h.deriv
  rw [hd]
  refine ⟨by ring, fun hc => ?_⟩
  have h3 : deriv (bornArc k i ∘ pairTime) 0 = (-(6 / Real.pi)) • deriv (bornArc k i) (1 / 2) := by
    obtain ⟨e, ht⟩ := hasDerivAt_pairTime_zero
    refine (HasDerivAt.scomp (0 : ℝ) (g₁ := bornArc k i) ?_ ht).deriv
    rw [e]
    exact ((contDiff_bornArc k i).differentiable (by simp) _).hasDerivAt
  rw [hc, h3]
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.ofReal_re]
  field_simp
  ring

/-- Two points of a loop with the same pair differ by a period. -/
theorem pairLoop_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (h : pairLoop k i s u = pairLoop k i s v) : ∃ n : ℤ, u = v + n := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hA : ((1 - s) * (2 / 11) + s * (3 / 100) : ℝ) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 100) (by linarith [hs.1, hs.2])).ne'
  have hsin : Real.sin (2 * Real.pi * u) = Real.sin (2 * Real.pi * v) :=
    mul_left_cancel₀ hA (add_left_cancel h1)
  let F : ℝ → ℝ := fun x => (1 - s) * (bornArc k i (pairTime x)).re + s * (3 / 100 * x)
  have hF : F (Real.cos (2 * Real.pi * u)) = F (Real.cos (2 * Real.pi * v)) := by
    simpa [pairLoop, F, -Complex.ofReal_mul] using congrArg Complex.re h2
  have hlt : ∀ x, 0 < x → F (-x) < F x := fun x hx => by
    have hp := (bornArc_re k i (pairTime_mem x)).1 (pairTime_lt_half hx)
    have hn := (bornArc_re k i (pairTime_mem (-x))).2
      (by rw [pairTime_neg]; linarith [pairTime_lt_half hx])
    simp only [F]
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (hp.le.trans (le_sub_self_iff _ |>.2 hn.le)),
        mul_pos h0 hx]
  have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.cos (2 * Real.pi * u) ^ 2 =
      Real.cos (2 * Real.pi * v) ^ 2 by rw [Real.cos_sq', Real.cos_sq', hsin]) with e | e
    · exact e
    · rw [e] at hF ⊢
      rcases lt_trichotomy (Real.cos (2 * Real.pi * v)) 0 with h0 | h0 | h0
      · have := hlt _ (neg_pos.2 h0)
        rw [neg_neg] at this
        exact absurd hF this.ne'
      · rw [h0, neg_zero]
      · exact absurd hF (hlt _ h0).ne
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  refine ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linarith

/-- **The loops move** through embedded loops, off the other parallels. -/
theorem isLoopFamily_pairLoop : IsLoopFamily (freePairs k i) (pairLoop k i) := by
  have hA : ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s) * (2 / 11) + s * (3 / 100) : ℝ) ∈ Icc (3 / 100) (2 / 11) :=
    fun s hs => ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hper : ∀ s, Periodic (pairLoop k i s) 1 := fun s u => by
    simp only [pairLoop, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, (pairLoop k i s u).1 ∈ Ioo (1 / 2 : ℝ) 1 := by
    intro s hs u
    obtain ⟨h1, h2⟩ := hA s hs
    have h3 := Real.neg_one_le_sin (2 * Real.pi * u)
    have h4 := Real.sin_le_one (2 * Real.pi * u)
    constructor <;> simp only [pairLoop] <;> nlinarith
  refine ⟨contDiff_pairLoop k i, hper, fun s hs => ⟨?_, hper s, ?_, ?_, ?_⟩, fun s hs u =>
    ⟨hrad s hs u, fun a ha e => ?_⟩⟩
  · exact (contDiff_pairLoop k i).comp (contDiff_const.prodMk contDiff_id)
  · exact fun u => lt_trans (by norm_num) (hrad s hs u).1
  · intro u h0
    obtain ⟨h1, h2⟩ := deriv_pairLoop k i s u
    rw [h1] at h0
    have hc : Real.cos (2 * Real.pi * u) = 0 := by
      have := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 100) (hA s hs).1).ne'
      simpa [this, Real.pi_ne_zero] using h0
    rw [h2 hc]
    refine mul_ne_zero (fun hsin => ?_) (ne_of_lt ?_)
    · have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
      rw [hsin, hc] at this
      norm_num at this
    · have hb := deriv_bornArc_half_re k i
      have hπ := Real.pi_pos
      rcases hs.1.eq_or_lt with rfl | h0
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (neg_pos.2 hb).le, mul_pos h0 hπ]
  · exact fun u v h => pairLoop_injective k i hs h
  · have him := congrArg Complex.im e
    have h0 : a.point.im = 0 := by
      obtain ⟨j, x | x⟩ := a <;> simp [Strand.point]
    have ht := pairTime_mem (Real.cos (2 * Real.pi * u))
    have harc : 0 ≤ (bornArc k i (pairTime (Real.cos (2 * Real.pi * u)))).im := by
      rw [BornSphere.bornArc_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (BornSphere.arcHeight_mem_Ioo k i ht).1.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (mul_le_of_le_one_right Real.pi_pos.le ht.2))
    rw [h0] at him
    simp only [pairLoop, Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im] at him
    norm_num at him
    rcases hs.1.eq_or_lt with rfl | h1
    · exact BornSphere.bornArc_ne_point k i ht ha (by simpa [pairLoop] using e)
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) harc]

end StatementNotions

end
