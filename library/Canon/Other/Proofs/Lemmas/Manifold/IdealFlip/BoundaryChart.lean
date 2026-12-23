import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Coordinates of a collar on a straightened domain

A parametrisation of a domain by the disc which is smooth up to an arc in the coordinates of a
collar stays so after composition with a conformal map of a half neighbourhood of a real point onto
one of the disc, and then keeps the directions of the axis and of the inner normal.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

namespace BoundaryCollar

variable {U : Set ℂ} (c : BoundaryCollar U)

/-- A coordinate change to a collar along a real interval, with positive Jacobian inside, is
positive along the interval and towards the interior. -/
lemma coord_signs (hU : IsOpen U) {H : ℂ → ℂ} {Φ : ℂ → ℝ × ℝ} {x : ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ (x : ℂ)) (hb : Bijective (fderiv ℝ Φ x))
    (hev : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → Φ z ∈ halfStrip ∧ c (Φ z) = H z)
    (hH : ∀ᶠ z in 𝓝 (x : ℂ), (z.im = 0 → H z ∈ frontier U) ∧ (0 < z.im →
      H z ∈ U ∧ DifferentiableAt ℝ H z ∧ 0 < planeWedge (fderiv ℝ H z 1) (fderiv ℝ H z I))) :
    0 < (fderiv ℝ Φ x 1).1 ∧ (fderiv ℝ Φ x 1).2 = 0 ∧ 0 < (fderiv ℝ Φ x I).2 := by
  have hdisj : Disjoint U (frontier U) := by
    rw [hU.frontier_eq]
    exact disjoint_sdiff_right
  have haxis : ∀ p ∈ halfStrip, c p ∈ frontier U → p.2 = 0 := fun p hp h =>
    le_antisymm (not_lt.1 fun h0 => disjoint_left.1 hdisj (c.mapsTo ⟨h0, hp.2⟩) h) hp.1
  have hdiff : ∀ᶠ z in 𝓝 (x : ℂ), DifferentiableAt ℝ Φ z :=
    ((hΦ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).eventually (by simp)).mono
      fun z hz => hz.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 (hev.and (hH.and hdiff))
  set J : ℂ → ℝ := fun z => (fderiv ℝ Φ z 1).1 * (fderiv ℝ Φ z I).2 -
    (fderiv ℝ Φ z 1).2 * (fderiv ℝ Φ z I).1
  have hJpos : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < J z := by
    intro z hz him
    obtain ⟨-, hHz, hΦz⟩ := hball z hz
    obtain ⟨hzU, hHd, hwedge⟩ := hHz.2 him
    obtain ⟨hzs, hzc⟩ := (hball z hz).1 him.le
    have hopen : Φ z ∈ openStrip := ⟨hzs.1.lt_of_ne' fun h0 => disjoint_left.1 hdisj hzU (by
      rw [← hzc, show Φ z = ((Φ z).1, 0) from Prod.ext rfl h0]
      exact c.base_mem_frontier _), hzs.2⟩
    have heq : H =ᶠ[𝓝 z] fun w => c (Φ w) := by
      filter_upwards [(isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
        ⟨hz, him⟩] with w hw
      exact ((hball w hw.1).1 (le_of_lt hw.2)).2.symm
    have hcd : DifferentiableAt ℝ c.toFun (Φ z) :=
      (c.contDiffOn.contDiffAt (isOpen_openStrip.mem_nhds hopen)).differentiableAt (by simp)
    have hcomp : fderiv ℝ H z = (fderiv ℝ c.toFun (Φ z)).comp (fderiv ℝ Φ z) := by
      rw [heq.fderiv_eq]
      exact fderiv_comp z hcd hΦz
    have hsplit : ∀ v : ℝ × ℝ, v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := fun v => by
      simp
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hsplit (fderiv ℝ Φ z 1), hsplit (fderiv ℝ Φ z I), planeWedge_map] at hwedge
    exact pos_of_mul_pos_left hwedge (c.det_pos _ hopen).le
  have hcD : ContinuousAt (fderiv ℝ Φ) (x : ℂ) := hΦ.continuousAt_fderiv (by simp)
  have hv : ∀ v : ℂ, ContinuousAt (fun z => fderiv ℝ Φ z v) (x : ℂ) := fun v =>
    hcD.clm_apply continuousAt_const
  have hJ : ContinuousAt J (x : ℂ) :=
    ((hv 1).fst.mul (hv I).snd).sub ((hv 1).snd.mul (hv I).fst)
  have hline : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hJx : 0 ≤ J x := ge_of_tendsto (hJ.tendsto.comp hline) <| by
    filter_upwards [hline.eventually_mem (ball_mem_nhds _ hr), self_mem_nhdsWithin] with t ht ht0
    exact (hJpos _ ht (by simpa using ht0)).le
  have hΦd := (hball (x : ℂ) (mem_ball_self hr)).2.2.hasFDerivAt
  have hsnd : ∀ v : ℂ, HasDerivAt (fun t : ℝ => (Φ (x + t * v)).2) (fderiv ℝ Φ x v).2 0 := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => (x : ℂ) + t * v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add (x : ℂ)
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((show HasFDerivAt Φ (fderiv ℝ Φ x) ((x : ℂ) + (0 : ℝ) * v) by
        simpa using hΦd).comp_hasDerivAt (0 : ℝ) hl)
  have h1 : (fderiv ℝ Φ x 1).2 = 0 := (hsnd 1).unique <| by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have : Tendsto (fun t : ℝ => (x : ℂ) + t * 1) (𝓝 0) (𝓝 (x : ℂ)) := by
      have h : Continuous fun t : ℝ => (x : ℂ) + t * 1 := by fun_prop
      simpa using h.tendsto 0
    filter_upwards [this.eventually_mem (ball_mem_nhds _ hr)] with t ht
    obtain ⟨hs, hc⟩ := (hball _ ht).1 (by simp)
    exact haxis _ hs (hc ▸ (hball _ ht).2.1.1 (by simp))
  have hI : 0 ≤ (fderiv ℝ Φ x I).2 := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hsnd I)).mono_left
      (nhdsWithin_mono _ fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)) ?_
    filter_upwards [hline.eventually_mem (ball_mem_nhds _ hr), self_mem_nhdsWithin] with t ht ht0
    have h0 : (Φ x).2 = 0 := by
      obtain ⟨hs, hc⟩ := (hball _ (mem_ball_self hr)).1 (by simp)
      exact haxis _ hs (hc ▸ (hball _ (mem_ball_self hr)).2.1.1 (by simp))
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [show (0 : ℝ) < t from ht0])
    simpa [h0] using ((hball _ ht).1 (by simpa using le_of_lt ht0)).1.1
  set a := (fderiv ℝ Φ x 1).1 with ha_def
  set d := (fderiv ℝ Φ x I).2 with hd_def
  have hJe : J x = a * d := by simp [J, h1, ← ha_def, ← hd_def]
  have hD1 : fderiv ℝ Φ x 1 = (a, 0) := Prod.ext rfl h1
  have ha : a ≠ 0 := fun h => one_ne_zero (hb.1 (by rw [hD1, h, map_zero]; rfl))
  have hd : d ≠ 0 := fun h => by
    set b := (fderiv ℝ Φ x I).1
    have e : fderiv ℝ Φ x (b • (1 : ℂ) - a • I) = 0 := by
      rw [map_sub, map_smul, map_smul, hD1, show fderiv ℝ Φ x I = (b, 0) from Prod.ext rfl h]
      simp [mul_comm]
    have := congrArg Complex.im (hb.1 (e.trans (map_zero _).symm))
    simp at this
    exact ha this
  have hdp : 0 < d := hI.lt_of_ne' hd
  have hap : 0 < a := lt_of_le_of_ne (by nlinarith) (Ne.symm ha)
  exact ⟨hap, h1, hdp⟩

/-- A straightened collar coordinate composed with a conformal map onto a half neighbourhood. -/
lemma exists_chart_comp (hU : IsOpen U) {F : ℂ → ℂ} (hF : MapsTo F (ball 0 1) U)
    (hF' : MapsTo F (sphere 0 1) (frontier U)) (hFs : ContDiffOn ℝ ∞ F (ball 0 1))
    (hFd : ∀ z ∈ ball (0 : ℂ) 1, 0 < planeWedge (fderiv ℝ F z 1) (fderiv ℝ F z I))
    (hG : ∀ ζ s, ‖ζ‖ = 1 → F ζ = c (s, 0) →
      ∃ G : ℂ → ℝ × ℝ, (∀ᶠ w in 𝓝 ζ, ContDiffAt ℝ ∞ G w) ∧ G ζ = (s, 0) ∧
        Bijective (fderiv ℝ G ζ) ∧
        ∀ᶠ w in 𝓝[closedBall 0 1] ζ, G w ∈ halfStrip ∧ c (G w) = F w)
    {Q : ℂ → ℂ} {x s : ℝ} (hQ : ∀ᶠ z in 𝓝 (x : ℂ), ContDiffAt ℝ ∞ Q z)
    (hQd : ∃ d, d ≠ 0 ∧ HasDerivAt Q d (x : ℂ))
    (hQb : ∀ᶠ z in 𝓝 (x : ℂ), (z.im = 0 → ‖Q z‖ = 1) ∧
      (0 < z.im → ‖Q z‖ < 1 ∧ ∃ d, d ≠ 0 ∧ HasDerivAt Q d z))
    (hx : F (Q x) = c (s, 0)) :
    ∃ Φ : ℂ → ℝ × ℝ, (∀ᶠ z in 𝓝 (x : ℂ), ContDiffAt ℝ ∞ Φ z) ∧ Φ x = (s, 0) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → Φ z ∈ halfStrip ∧ c (Φ z) = F (Q z)) ∧
      0 < (fderiv ℝ Φ x 1).1 ∧ (fderiv ℝ Φ x 1).2 = 0 ∧ 0 < (fderiv ℝ Φ x I).2 := by
  have hQx : ‖Q x‖ = 1 := hQb.self_of_nhds.1 (ofReal_im x)
  obtain ⟨G, hGs, hG0, hGb, hGe⟩ := hG _ s hQx hx
  have hQc : Tendsto Q (𝓝 (x : ℂ)) (𝓝 (Q x)) := hQ.self_of_nhds.continuousAt
  have hs : ∀ᶠ z in 𝓝 (x : ℂ), ContDiffAt ℝ ∞ (G ∘ Q) z := by
    filter_upwards [hQ, hQc.eventually hGs] with z h₁ h₂
    exact h₂.comp z h₁
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → (G ∘ Q) z ∈ halfStrip ∧ c ((G ∘ Q) z) = F (Q z) := by
    filter_upwards [hQb, hQc.eventually (eventually_nhdsWithin_iff.1 hGe)] with z hz hGz him
    refine hGz (mem_closedBall_zero_iff.2 ?_)
    rcases (show (0 : ℝ) ≤ z.im from him).eq_or_lt with h | h
    exacts [(hz.1 h.symm).le, (hz.2 h).1.le]
  obtain ⟨d, hd, hQ'⟩ := hQd
  have hsmul : ∀ e v : ℂ, (e • (1 : ℂ →L[ℝ] ℂ)) v = e * v := fun e v => by simp
  refine ⟨G ∘ Q, hs, by rw [comp_apply, hG0], hev,
    c.coord_signs hU (H := fun z => F (Q z)) hs.self_of_nhds ?_ hev ?_⟩
  · rw [fderiv_comp _ (hGs.self_of_nhds.differentiableAt (by simp))
      (hQ.self_of_nhds.differentiableAt (by simp)), hQ'.complexToReal_fderiv.fderiv,
      ContinuousLinearMap.coe_comp]
    refine hGb.comp ⟨fun u v h => ?_, fun v => ⟨v / d, ?_⟩⟩
    · simpa [hsmul, hd] using h
    · rw [hsmul, mul_div_cancel₀ _ hd]
  · filter_upwards [hQb, hQ] with z hz hzs
    refine ⟨fun h => hF' (mem_sphere_zero_iff_norm.2 (hz.1 h)), fun h => ?_⟩
    obtain ⟨hlt, e, he, hQe⟩ := hz.2 h
    have hmem := mem_ball_zero_iff.2 hlt
    have hFz : DifferentiableAt ℝ F (Q z) :=
      (hFs.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
    refine ⟨hF hmem, hFz.comp z (hzs.differentiableAt (by simp)), ?_⟩
    rw [show (fun z => F (Q z)) = F ∘ Q from rfl,
      fderiv_comp z hFz (hzs.differentiableAt (by simp)), hQe.complexToReal_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hsmul, mul_one]
    rw [show e = e.re • (1 : ℂ) + e.im • I by simp [Complex.re_add_im],
      show (e.re • (1 : ℂ) + e.im • I) * I = (-e.im) • (1 : ℂ) + e.re • I by
        apply Complex.ext <;> simp, planeWedge_map]
    refine mul_pos ?_ (hFd _ hmem)
    nlinarith [normSq_pos.2 he, normSq_apply e]

end BoundaryCollar

end Canon
