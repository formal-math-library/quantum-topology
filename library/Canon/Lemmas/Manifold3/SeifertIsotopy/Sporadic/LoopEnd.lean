/-
The germ of a loop at its corner turned to a given radius.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EndTwist
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EndTrack

/-!
# A turned end of a loop

A smooth curve of a level starts at the centre of a disc and stays in it up to a time. A family of
curves, equal to it away from the centre, turns its germ into the radius, after as many full turns
as make the logarithm of the first curve of the family end at a given one.

## Main results

* `Manifold3.SeifertIsotopy.IsLevelDisc.exists_turned_end`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}

/-- **An end turned into the radius.** The family `E` ends at `D`, is `D` away from the centre,
begins with the radius near the centre and is embedded there, and its first curve has a logarithm
`Λ` with the end `L`. -/
theorem IsLevelDisc.exists_turned_end (hq : IsLevelDisc h T q Q O R) {D : ℝ → M}
    (hD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D) (hDt : ∀ x, h (D x) = T)
    (hDv : curveVelocity D 0 ≠ 0) (hD0 : D 0 = q 0) {i : ℝ} (hi : 0 < i)
    (hDi : ∀ x ∈ Icc 0 i, D x ∈ q '' ball 0 R) (hDc : ∀ x ∈ Ioc 0 i, D x ≠ q 0) {L : ℂ}
    (hL : Complex.exp L = Q (D i)) :
    ∃ (E : ℝ × ℝ → M) (ζ : ℝ) (Λ : ℝ → ℂ), ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ E ∧ 0 < ζ ∧ ζ < i ∧
      ζ < R ∧ (∀ p, h (E p) = T) ∧ (∀ x, E (1, x) = D x) ∧ (∀ s x, i ≤ |x| → E (s, x) = D x) ∧
      (∀ s, E (s, 0) = q 0) ∧ (∀ s, ∀ x ∈ Ioc 0 i, E (s, x) ≠ q 0) ∧
      (∀ x ∈ Icc 0 ζ, E (0, x) = q (x : ℂ)) ∧ (∀ s, InjOn (fun x => E (s, x)) (Icc 0 ζ)) ∧
      (∀ s, ∀ x ∈ Icc 0 ζ, curveVelocity (fun r => E (s, r)) x ≠ 0) ∧
      ContinuousOn Λ (Ioc 0 i) ∧ Λ i = L ∧
      (∀ x ∈ Ioc 0 i, E (0, x) = q (Complex.exp (Λ x)) ∧ (Λ x).re < Real.log R) ∧
      ∀ x ∈ Ioc 0 ζ, (Λ x).im = 0 := by
  classical
  obtain ⟨hUo, h0U, -, -⟩ := hq.preimage_ball_spec hq.pos
  obtain ⟨b, hb, hbU, hbi⟩ : ∃ b > 0, (∀ x ∈ Ioo (-b) b, D x ∈ O) ∧ b ≤ i := by
    obtain ⟨b, hb, hbs⟩ := Metric.mem_nhds_iff.1
      (hD.continuous.continuousAt.preimage_mem_nhds (hq.isOpen.mem_nhds (show D 0 ∈ O from
        hD0 ▸ (hq.mem 0 (mem_ball_self hq.pos)).2)))
    refine ⟨min b i, lt_min hb hi, fun x hx => hbs ?_, min_le_right _ _⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2, min_le_left b i]
  set z : ℝ → ℂ := fun x => Q (D x)
  have hzs : ContDiffOn ℝ ∞ z (Ioo (-b) b) := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp hD.contMDiffOn fun x hx => hbU x hx)
  have hqz : ∀ x ∈ Ioo (-b) b, z x ∈ ball (0 : ℂ) R ∧ q (z x) = D x := fun x hx =>
    hq.right_inv _ (hbU x hx) (hDt x)
  have h0b : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hz0 : z 0 = 0 := by
    show Q (D 0) = 0
    rw [hD0, hq.left_inv 0 (mem_ball_self hq.pos)]
  have hdz : deriv z 0 ≠ 0 := fun h0 => by
    have hd := ((hzs.contDiffAt (isOpen_Ioo.mem_nhds h0b)).differentiableAt (by simp)).hasDerivAt
    have hev : (fun x => q (z x)) =ᶠ[𝓝 0] D :=
      eventually_of_mem (isOpen_Ioo.mem_nhds h0b) fun x hx => (hqz x hx).2
    refine hDv ?_
    rw [← curveVelocity_congr hev, curveVelocity_comp
      ((hq.smooth.contMDiffAt (isOpen_ball.mem_nhds (hqz 0 h0b).1)).mdifferentiableAt (by simp))
      hd, h0]
    exact map_zero _
  obtain ⟨ε, G, m, hε, hεb, hm, hm0, hm1, hGk, hG⟩ := exists_end_twist hb hq.pos hzs hz0 hdz
  obtain ⟨hε1, hε2, hεi⟩ : ε / 4 < ε ∧ ε / 4 < ε / 2 ∧ ε ≤ i :=
    ⟨by linarith, by linarith, hεb.trans hbi⟩
  -- the first curve without extra turns and its logarithm
  set E : ℤ → ℝ × ℝ → M := fun k p => if |p.2| < ε then q (G k p) else D p.2
  have hEG : ∀ k s x, |x| < ε → E k (s, x) = q (G k (s, x)) := fun k s x hx => if_pos hx
  have hED : ∀ k s x, ε / 2 ≤ |x| → E k (s, x) = D x := fun k s x hx => by
    simp only [E]
    split_ifs with hlt
    · rw [(hG k).2.2.1 s x hlt hx]
      exact (hqz x ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩).2
    · rfl
  have hEmem : ∀ k s x, |x| ≤ i → 0 ≤ x → E k (s, x) ∈ q '' ball 0 R := fun k s x hx h0 => by
    rcases lt_or_ge |x| ε with h1 | h1
    · rw [hEG k s x h1]
      exact mem_image_of_mem q (mem_ball_zero_iff.2 ((hG k).2.1 s x (abs_lt.1 h1)))
    · rw [hED k s x (by linarith)]
      exact hDi x ⟨h0, (le_abs_self x).trans hx⟩
  have hEne : ∀ k s, ∀ x ∈ Ioc 0 i, E k (s, x) ≠ q 0 := fun k s x hx he => by
    rcases lt_or_ge |x| ε with h1 | h1
    · rw [hEG k s x h1] at he
      exact (hG k).2.2.2.2.2.1 s x (abs_lt.1 h1) hx.1.ne'
        (hq.injOn (mem_ball_zero_iff.2 ((hG k).2.1 s x (abs_lt.1 h1))) (mem_ball_self hq.pos) he)
    · exact hDc x hx ((hED k s x (by linarith)).symm.trans he)
  have hEs : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (E k) := fun k p => by
    by_cases hp : |p.2| < ε
    · have hU : IsOpen {p : ℝ × ℝ | |p.2| < ε} := isOpen_lt continuous_snd.abs continuous_const
      refine ((hq.smooth.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        ((hG k).2.1 p.1 p.2 (abs_lt.1 hp))))).comp p
        (((hG k).1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, abs_lt.1 hp⟩)).contMDiffAt)).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hU.mem_nhds hp) fun x hx => hEG k x.1 x.2 hx
    · refine ((hD.contMDiffAt).comp p contDiffAt_snd.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds
        (show p ∈ {p : ℝ × ℝ | ε / 2 < |p.2|} from by
          show ε / 2 < |p.2|
          linarith [not_lt.1 hp])] with x hx
      exact hED k x.1 x.2 (le_of_lt hx)
  set ζ := min (ε / 8) (R / 2)
  have hζ : 0 < ζ := lt_min (by linarith) (half_pos hq.pos)
  have hζε : ζ ≤ ε / 8 := min_le_left _ _
  have hζR : ζ < R := (min_le_right _ _).trans_lt (half_lt_self hq.pos)
  have hlin : ∀ k, ∀ x ∈ Icc 0 ζ, E k (0, x) = q (x : ℂ) := fun k x hx => by
    have hx' : |x| ≤ ε / 4 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    rw [hEG k 0 x (by linarith), (hG k).2.2.2.2.2.2.1 x hx']
  have hζi : ζ < i := by linarith
  obtain ⟨Lt, hLt, hLt0, hLtP⟩ := hq.exists_log_track (P := fun s => E 0 (0, ζ + s))
    (b := i - ζ) (sub_pos.2 hζi)
    ((hEs 0).continuous.comp (by fun_prop)).continuousOn
    (fun s hs => ⟨hEmem 0 0 _ (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2])
      (by linarith [hs.1]), hEne 0 0 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    (L₀ := (Real.log ζ : ℂ)) (by rw [Complex.ofReal_re]; exact Real.log_lt_log hζ hζR)
    (by rw [add_zero, hlin 0 ζ ⟨hζ.le, le_rfl⟩, ← Complex.ofReal_exp, Real.exp_log hζ])
  set Λ₀ : ℝ → ℂ := fun x => if x ≤ ζ then (Real.log x : ℂ) else Lt (x - ζ)
  have hΛ₀v : ∀ x ∈ Ioc 0 i, E 0 (0, x) = q (Complex.exp (Λ₀ x)) ∧
      (Λ₀ x).re < Real.log R := fun x hx => by
    simp only [Λ₀]
    split_ifs with hle
    · exact ⟨by rw [hlin 0 x ⟨hx.1.le, hle⟩, ← Complex.ofReal_exp, Real.exp_log hx.1],
        by rw [Complex.ofReal_re]; exact Real.log_lt_log hx.1 (hle.trans_lt hζR)⟩
    · obtain ⟨h1, h2⟩ := hLtP (x - ζ) ⟨by linarith [not_le.1 hle], by linarith [hx.2]⟩
      exact ⟨by simpa using h2, h1⟩
  have hΛ₀c : ContinuousOn Λ₀ (Ioc 0 i) := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
    · have hxe : x = ζ := (frontier_le_subset_eq continuous_id continuous_const hx.2)
      rw [hxe, sub_self, hLt0]
    · refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun x hx => ?_))
      exact (ne_of_gt hx.1.1)
    · refine hLt.comp (by fun_prop) fun x hx => ?_
      have h2 : ζ ≤ x := closure_lt_subset_le continuous_const continuous_id
        (by simpa [not_le] using hx.2)
      exact ⟨by linarith, by linarith [hx.1.2]⟩
  -- the turns
  have hDiO : Complex.exp (Λ₀ i) = Q (D i) := by
    obtain ⟨h1, h2⟩ := hΛ₀v i ⟨hi, le_rfl⟩
    rw [hED 0 0 i (by rw [abs_of_pos hi]; linarith)] at h1
    rw [h1, hq.left_inv _ (hq.exp_mem h2)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hL.trans hDiO.symm)
  set τ : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  refine ⟨E k, ζ, fun x => Λ₀ x + (m x : ℂ) * τ, hEs k, hζ, hζi, hζR,
    fun p => ?_, fun x => ?_,
    fun s x hx => hED k s x (by linarith), fun s => ?_, hEne k, hlin k, fun s => ?_,
    fun s x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hp : |p.2| < ε
    · rw [show E k p = _ from hEG k p.1 p.2 hp]
      exact (hq.mem _ (mem_ball_zero_iff.2 ((hG k).2.1 p.1 p.2 (abs_lt.1 hp)))).1
    · rw [show E k p = _ from hED k p.1 p.2 (by linarith [not_lt.1 hp])]
      exact hDt _
  · rcases lt_or_ge |x| ε with h1 | h1
    · rw [hEG k 1 x h1, (hG k).2.2.2.1 x]
      exact (hqz x ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩).2
    · exact hED k 1 x (by linarith)
  · rw [hEG k s 0 (by simpa using hε), (hG k).2.2.2.2.1 s]
  · intro x hx y hy he
    have hI : ∀ u ∈ Icc 0 ζ, |u| < ε ∧ u ∈ Icc (-(ε / 4)) (ε / 4) := fun u hu =>
      ⟨by rw [abs_of_nonneg hu.1]; linarith [hu.2], by linarith [hu.1], by linarith [hu.2]⟩
    simp only [hEG k s x (hI x hx).1, hEG k s y (hI y hy).1] at he
    exact (hG k).2.2.2.2.2.2.2.1 s (hI x hx).2 (hI y hy).2
      (hq.injOn (mem_ball_zero_iff.2 ((hG k).2.1 s x (abs_lt.1 (hI x hx).1)))
        (mem_ball_zero_iff.2 ((hG k).2.1 s y (abs_lt.1 (hI y hy).1))) he)
  · have hx' : x ∈ Ioo (-(ε / 4)) (ε / 4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxε : x ∈ Ioo (-ε) ε := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hev : (fun r => E k (s, r)) =ᶠ[𝓝 x] fun r => q (G k (s, r)) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hxε) fun r hr => hEG k s r (abs_lt.2 hr)
    rw [curveVelocity_congr hev]
    exact hq.curveVelocity_comp_ne_zero
      ((((hG k).1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (s, x) ∈ (univ : Set ℝ) ×ˢ Ioo (-ε) ε from ⟨mem_univ _, hxε⟩))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      ((hG k).2.2.2.2.2.2.2.2 s x hx') (mem_ball_zero_iff.2 ((hG k).2.1 s x hxε))
  · exact hΛ₀c.add ((Complex.continuous_ofReal.comp hm).mul continuous_const).continuousOn
  · simp only [hm1 i (by rw [abs_of_pos hi]; linarith), Complex.ofReal_one, one_mul, τ]
    exact hk.symm
  · obtain ⟨h1, h2⟩ := hΛ₀v x hx
    refine ⟨?_, by simpa [τ] using h2⟩
    show E k (0, x) = q (Complex.exp (Λ₀ x + (m x : ℂ) * τ))
    rcases lt_or_ge |x| ε with h3 | h3
    · rw [hEG 0 0 x h3] at h1
      have h4 := hq.injOn (mem_ball_zero_iff.2 ((hG 0).2.1 0 x (abs_lt.1 h3))) (hq.exp_mem h2) h1
      rw [hEG k 0 x h3, hGk k x, h4, Complex.exp_add, mul_comm]
    · have hτ : Complex.exp τ = 1 := Complex.exp_int_mul_two_pi_mul_I k
      rw [hm1 x (by linarith), Complex.ofReal_one, one_mul, Complex.exp_add, hτ, mul_one,
        hED k 0 x (by linarith), ← hED 0 0 x (by linarith), h1]
  · simp only [Λ₀, if_pos hx.2, hm0 x (by rw [abs_of_pos hx.1]; linarith [hx.2]),
      Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_im]

end Manifold3.SeifertIsotopy
