import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CornerLoops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The twisted curve as a corner loop

The twist along a narrow band carries the fibre curve to the loop of a corner path, the graph of
the twisting step.

## Main results

* `Canon.IsFibredBand.exists_twist_cornerRange`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The twisting step of the band of half-width `r`, as a function of the height before squeezing:
`0` below the band and `1` above it. -/
def squeezedStep (r R : ℝ) : ℝ :=
  if |R| < r then Band.step (Real.tan (R * Real.pi / (2 * r))) else if R ≤ 0 then 0 else 1

section Step

variable {r R : ℝ}

/-- The step takes its values between zero and one. -/
lemma squeezedStep_mem_Icc (r R : ℝ) : squeezedStep r R ∈ Icc (0 : ℝ) 1 := by
  rw [squeezedStep]
  split_ifs
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Below the band the step is zero. -/
lemma squeezedStep_of_le (hr : 0 < r) (h : R ≤ -r) : squeezedStep r R = 0 := by
  rw [squeezedStep, if_neg (fun h' => by linarith [(abs_lt.1 h').1]), if_pos (by linarith)]

/-- Above the band the step is one. -/
lemma squeezedStep_of_ge (hr : 0 < r) (h : r ≤ R) : squeezedStep r R = 1 := by
  rw [squeezedStep, if_neg (fun h' => by linarith [(abs_lt.1 h').2]), if_neg (by linarith)]

/-- On a squeezed height the step is the step of the height. -/
lemma squeezedStep_squeezeLine (hr : 0 < r) (s : ℝ) :
    squeezedStep r (squeezeLine r s) = Band.step s := by
  rw [squeezedStep, if_pos (abs_squeezeLine_lt hr s)]
  congr 1
  apply (strictMono_squeezeLine hr).injective
  exact squeezeLine_tan hr (abs_squeezeLine_lt hr s)

/-- The step increases. -/
lemma monotone_squeezedStep (hr : 0 < r) : Monotone (squeezedStep r) := by
  intro a b hab
  rcases le_or_gt a (-r) with ha | ha
  · rw [squeezedStep_of_le hr ha]
    exact (squeezedStep_mem_Icc r b).1
  rcases le_or_gt r b with hb | hb
  · rw [squeezedStep_of_ge hr hb]
    exact (squeezedStep_mem_Icc r a).2
  have ha' : |a| < r := abs_lt.2 ⟨ha, hab.trans_lt hb⟩
  have hb' : |b| < r := abs_lt.2 ⟨ha.trans_le hab, hb⟩
  have hsa := squeezeLine_tan hr ha'
  have hsb := squeezeLine_tan hr hb'
  rw [← hsa, ← hsb, squeezedStep_squeezeLine hr, squeezedStep_squeezeLine hr]
  refine Real.smoothTransition.monotone (add_le_add_left ?_ _)
  exact (strictMono_squeezeLine hr).le_iff_le.1 (by rw [hsa, hsb]; exact hab)

/-- At height zero the step is one half. -/
lemma squeezedStep_zero (hr : 0 < r) : squeezedStep r 0 = 1 / 2 := by
  have h := Band.step_neg 0
  rw [neg_zero] at h
  rw [squeezedStep, if_pos (by simpa using hr), zero_mul, zero_div, Real.tan_zero]
  linarith

/-- The step is smooth. -/
lemma contDiff_squeezedStep (hr : 0 < r) : ContDiff ℝ ∞ (squeezedStep r) := by
  have hpi := Real.pi_pos
  refine contDiff_iff_contDiffAt.2 fun R => ?_
  rcases lt_or_ge (squeezeLine r (1 / 2)) R with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with x hx
    rcases le_or_gt r x with hx' | hx'
    · exact squeezedStep_of_ge hr hx'
    · have habs : |x| < r := abs_lt.2
        ⟨(abs_lt.1 (abs_squeezeLine_lt hr (1 / 2))).1.trans hx, hx'⟩
      rw [← squeezeLine_tan hr habs] at hx ⊢
      rw [squeezedStep_squeezeLine hr, Band.step, Real.smoothTransition.one_of_one_le]
      linarith [(strictMono_squeezeLine hr).lt_iff_lt.1 hx]
  rcases lt_or_ge R (squeezeLine r (-(1 / 2))) with h' | h'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h'] with x hx
    rcases le_or_gt x (-r) with hx' | hx'
    · exact squeezedStep_of_le hr hx'
    · have habs : |x| < r := abs_lt.2
        ⟨hx', hx.trans (abs_lt.1 (abs_squeezeLine_lt hr (-(1 / 2)))).2⟩
      rw [← squeezeLine_tan hr habs] at hx ⊢
      rw [squeezedStep_squeezeLine hr, Band.step, Real.smoothTransition.zero_of_nonpos]
      linarith [(strictMono_squeezeLine hr).lt_iff_lt.1 hx]
  · have hR : |R| < r := abs_lt.2
      ⟨(abs_lt.1 (abs_squeezeLine_lt hr _)).1.trans_le h',
        h.trans_lt (abs_lt.1 (abs_squeezeLine_lt hr _)).2⟩
    have hcos : Real.cos (R * Real.pi / (2 * r)) ≠ 0 := by
      refine (Real.cos_pos_of_mem_Ioo ?_).ne'
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hR
      constructor
      · rw [lt_div_iff₀ (by positivity)]; nlinarith
      · rw [div_lt_iff₀ (by positivity)]; nlinarith
    refine (Band.contDiff_step.contDiffAt.comp R
      ((Real.contDiffAt_tan.2 hcos).comp R (f := fun x : ℝ => x * Real.pi / (2 * r))
        ((contDiffAt_id.mul contDiffAt_const).div_const _))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hR)] with x hx
    exact if_pos hx

end Step

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The twist along a narrow band carries the fibre curve to the loop of a corner path, the graph
of the twisting step over the height. -/
theorem IsFibredBand.exists_twist_cornerRange {e : ℝ × ℝ → F} {a : SimpleClosedCurve (𝓡 2) F}
    {w : ℝ} (hb : IsFibredBand e a w) {r : ℝ} (hr : 0 < r) (hrw : r < w) :
    ∃ Φ : ℝ → ℝ, IsCornerPath r Φ ∧ (∀ u, squeezedStep r (u - Φ u) = Φ u) ∧
      Band.twist (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)) 1 '' a.range =
        cornerRange e a w Φ := by
  set P := squeezedStep r with hP
  -- reparametrise by the sum of the coordinates
  set f : ℝ → ℝ := fun R => R + P R with hf
  have hPs := contDiff_squeezedStep hr
  have hPm := monotone_squeezedStep hr
  have hfs : ContDiff ℝ ∞ f := contDiff_id.add hPs
  have hfm : StrictMono f := strictMono_id.add_monotone hPm
  have hfsurj : Surjective f := hfs.continuous.surjective
    (tendsto_atTop_mono (fun R => le_add_of_nonneg_right (squeezedStep_mem_Icc r R).1) tendsto_id)
    (tendsto_atBot_mono (fun R => add_le_add_right (squeezedStep_mem_Icc r R).2 R)
      (tendsto_atBot_add_const_right _ 1 tendsto_id))
  have hfd : ∀ R, Injective (fderiv ℝ f R) := fun R => by
    have hd : HasDerivAt f (1 + deriv P R) R :=
      (hasDerivAt_id' R).add ((hPs.differentiable (by simp)) R).hasDerivAt
    rw [hd.hasFDerivAt.fderiv]
    intro u v huv
    simp at huv
    rcases huv with h | h
    · exact h
    · linarith [hPm.deriv_nonneg (x := R)]
  obtain ⟨ψ, hψ, hψl, hψr⟩ := exists_inverse_family (φ := fun _ : ℝ => f)
    (hfs.comp contDiff_snd) (fun _ => ⟨hfm.injective, hfsurj⟩) fun _ => hfd
  set ρ : ℝ → ℝ := ψ 0 with hρ
  have hρs : ContDiff ℝ ∞ ρ := hψ.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hρl : ∀ R, ρ (f R) = R := hψl 0
  have hρr : ∀ u, f (ρ u) = u := hψr 0
  set Φ : ℝ → ℝ := fun u => P (ρ u) with hΦ
  have hsum : ∀ u, ρ u + Φ u = u := hρr
  have hflo : f (-r) = -r := by simp [hf, hP, squeezedStep_of_le hr le_rfl]
  have hfhi : f r = 1 + r := by
    change r + squeezedStep r r = 1 + r
    rw [squeezedStep_of_ge hr le_rfl, add_comm]
  have hpath : IsCornerPath r Φ := by
    refine ⟨hPs.comp hρs, fun u hu => ?_, fun u hu => ?_, fun u => squeezedStep_mem_Icc r _,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · exact squeezedStep_of_le hr (hfm.le_iff_le.1 (by rw [hρr, hflo]; exact hu))
    · exact squeezedStep_of_ge hr (hfm.le_iff_le.1 (by rw [hρr, hfhi]; exact hu))
    · rw [show u - Φ u = ρ u by linarith [hsum u]]
      exact abs_le.2 ⟨hfm.le_iff_le.1 (by rw [hρr, hflo]; exact hu.1),
        hfm.le_iff_le.1 (by rw [hρr, hfhi]; exact hu.2)⟩
    · by_contra hneg
      push Not at hneg
      have h0 : 0 ≤ ρ u := by linarith [hsum u]
      have := hPm h0
      simp only [squeezedStep_zero hr] at this
      rw [show squeezedStep r (ρ u) = Φ u from rfl, hu] at this
      linarith
    · by_contra hle
      push Not at hle
      have h0 : ρ u ≤ 0 := by linarith [hsum u]
      have := hPm h0
      simp only [squeezedStep_zero hr] at this
      rw [show squeezedStep r (ρ u) = Φ u from rfl, hu] at this
      linarith
  -- the twist
  obtain ⟨hband, hrange⟩ := (hb.band.mono hr hrw.le).isBand_squeezeLine
  set b := fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2) with hbdef
  refine ⟨Φ, hpath, fun u => ?_, ?_⟩
  · rw [show u - Φ u = ρ u by linarith [hsum u]]
  have hw := hb.band.pos
  have hw' := hb.width_lt
  -- the image of the curve, parameter by parameter
  have key : ∀ R ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Band.twist b 1 (a R) = cornerCurve e a w Φ (f R / 2) := fun R hR => by
    have h2 : 2 * (f R / 2) = f R := by ring
    have hΦR : Φ (f R) = P R := by simp [hΦ, hρl]
    rcases lt_or_ge |R| r with hin | hout
    · obtain ⟨s, hs⟩ : ∃ s, squeezeLine r s = R := ⟨_, squeezeLine_tan hr hin⟩
      have hPR := squeezedStep_squeezeLine hr s
      rw [hs] at hPR
      have hba : b (0, s) = a R := by
        change e (0, squeezeLine r s) = a R
        rw [hs, hb.fibre R (hin.trans hrw)]
      obtain ⟨r₁, r₂⟩ := abs_lt.1 hin
      obtain ⟨P₁, P₂⟩ := squeezedStep_mem_Icc r R
      rw [← hba, Band.twist_apply hband, cornerCurve, h2, if_pos
        ⟨show -w < R + P R by simp only [hP]; linarith,
          show R + P R < 1 + w by simp only [hP]; linarith⟩, hΦR]
      change e (0 + (1 : ℤ) * Band.step s, squeezeLine r s) = e (P R, f R - P R)
      simp [hf, hP, hPR, hs]
    · have hoff : a R ∉ range b := by
        rw [hrange]
        rintro ⟨q, hq, hqe⟩
        have hq' : |q.2| < r := hq
        rcases lt_or_ge |R| w with hRw | hRw
        · rw [← hb.fibre R hRw] at hqe
          obtain ⟨h, -⟩ := hb.band.injective_mod q (hq'.trans hrw) (0, R) hRw hqe
          rw [h] at hq'
          linarith
        · refine hb.avoid (if 0 ≤ R then R else R + 1) ?_ ⟨q, hq'.trans hrw, ?_⟩
          · split_ifs with h0
            · rw [abs_of_nonneg h0] at hRw
              exact ⟨hRw, by linarith [hR.2]⟩
            · rw [abs_of_neg (not_le.1 h0)] at hRw
              exact ⟨by linarith [hR.1], by linarith⟩
          · split_ifs
            · exact hqe
            · rw [a.periodic]; exact hqe
      rw [Band.twist_of_notMem hoff]
      rcases le_or_gt R 0 with h0 | h0
      · rw [abs_of_nonpos h0] at hout
        have hP0 : P R = 0 := squeezedStep_of_le hr (by linarith)
        rw [hb.cornerCurve_of_le (by rw [h2, hΦR, hP0])
          (by rw [h2]; simp only [hf, hP0]; linarith), h2]
        simp [hf, hP0]
      · rw [abs_of_pos h0] at hout
        have hP1 : P R = 1 := squeezedStep_of_ge hr hout
        rw [hb.cornerCurve_of_ge (by rw [h2, hΦR, hP1])
          (by rw [h2]; simp only [hf, hP1]; linarith), h2]
        simp [hf, hP1]
  have hends : f (-(1 / 2)) = -(1 / 2) ∧ f (1 / 2) = 3 / 2 := by
    constructor
    · change -(1 / 2) + squeezedStep r (-(1 / 2)) = -(1 / 2)
      rw [squeezedStep_of_le hr (by linarith), add_zero]
    · change 1 / 2 + squeezedStep r (1 / 2) = 3 / 2
      rw [squeezedStep_of_ge hr (by linarith)]
      norm_num
  rw [SimpleClosedCurve.range, ← a.periodic.image_Icc one_pos (-(1 / 2)),
    show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, image_image]
  apply subset_antisymm
  · rintro _ ⟨R, hR, rfl⟩
    change Band.twist b 1 (a R) ∈ cornerRange e a w Φ
    rw [key R hR]
    refine ⟨f R / 2, ⟨?_, ?_⟩, rfl⟩
    · linarith [hends.1, hfm.monotone hR.1]
    · linarith [hends.2, hfm.monotone hR.2]
  · rintro _ ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
    have hR : ρ (2 * t) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨hfm.le_iff_le.1 (by rw [hρr, hends.1]; linarith),
        hfm.le_iff_le.1 (by rw [hρr, hends.2]; linarith)⟩
    exact ⟨ρ (2 * t), hR, (key _ hR).trans (by rw [hρr]; congr 1; ring)⟩

end Canon
