import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates at a tip

Where a function rises along the rays from the origin, it and the slope from the ray of a point
are coordinates near that point, in which the rays are lines of one slope.

## Main definitions

* `Canon.rayCoord`

## Main results

* `Canon.exists_tipChart`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Canon

/-- The slope of `w` from the ray of `p`. -/
def rayCoord (p w : ℂ) : ℝ := (w / p).im / (w / p).re

theorem rayCoord_self (p : ℂ) : rayCoord p p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp <;> simp [rayCoord, *]

theorem rayCoord_smul (p w : ℂ) {s : ℝ} (hs : s ≠ 0) : rayCoord p (s • w) = rayCoord p w := by
  rw [rayCoord, rayCoord, Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul,
    Complex.re_ofReal_mul, mul_div_mul_left _ _ hs]

/-- Near a tip `p`, a zero of `H` and `S` where `H` rises radially and `(H, S)` are coordinates,
`H` and the slope are coordinates in a small square, on whose middle line `S` is injective and to
whose points the segment from the origin stays where `f` is negative until it is in the chart,
if it does so to `p`. -/
theorem exists_tipChart {O : Set ℂ} (hO : IsOpen O) {H S : ℂ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hS : ContDiff ℝ ∞ S) {p : ℂ} (hp : p ∈ O) (hH0 : H p = 0) (hp0 : p ≠ 0)
    (hr : 0 < fderiv ℝ H p p) (hbij : Bijective (fderiv ℝ (fun w => (H w, S w)) p))
    {f : Circle × ℂ → ℝ} (hf : Continuous f) (hfH : ∀ θ, ∀ w ∈ O, f (θ, w) = H w)
    (hneg : ∀ θ, ∀ s ∈ Ico (0 : ℝ) 1, f (θ, s • p) < 0) :
    ∃ (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (ρ : ℝ), 0 < ρ ∧ p ∈ e.source ∧ e.source ⊆ O ∧
      e p = 0 ∧ (∀ w ∈ e.source, e w = (H w, rayCoord p w) ∧ 0 < fderiv ℝ H w w) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ ⊆ e.target ∧ InjOn (fun l => S (e.symm (0, l))) (Icc (-ρ) ρ) ∧
      ∀ θ : Circle, ∀ w ∈ e.source, e w ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ → ∀ s ∈ Icc (0 : ℝ) 1,
        0 ≤ f (θ, s • w) → s • w ∈ e.source ∧ 0 < s ∧ H (s • w) ∈ Icc 0 (H w) := by
  set D : Set ℂ := O ∩ {w | 0 < fderiv ℝ H w w} ∩ {w | 0 < (w / p).re}
  have hD : IsOpen D := (hO.inter (isOpen_lt continuous_const
    ((hH.continuous_fderiv (by simp)).clm_apply continuous_id))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const p)))
  have hpD : p ∈ D := ⟨⟨hp, hr⟩, by simp [hp0]⟩
  set q : ℂ → ℝ × ℝ := fun w => (H w, rayCoord p w)
  have hq : ContDiffOn ℝ ∞ q D := hH.contDiffOn.prodMk
    (((Complex.imCLM.contDiff.comp (contDiff_id.div_const p)).contDiffOn).div
      ((Complex.reCLM.contDiff.comp (contDiff_id.div_const p)).contDiffOn) fun w hw =>
        ne_of_gt hw.2)
  have hinj : Injective (fderiv ℝ q p) := by
    set M : ℂ →L[ℝ] ℂ := p⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have hM : ∀ v, M v = v / p := fun v => by simp [M, div_eq_mul_inv, mul_comm]
    have hdiv : HasFDerivAt (fun w : ℂ => w / p) M p :=
      M.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w => (hM w).symm)
    have hq' : HasFDerivAt q ((fderiv ℝ H p).prod (Complex.imCLM.comp M)) p := by
      refine (hH.differentiable (by simp) p).hasFDerivAt.prodMk ?_
      have h := (Complex.imCLM.hasFDerivAt.comp p hdiv).mul
        ((hasDerivAt_inv (show (p / p).re ≠ 0 by simp [hp0])).comp_hasFDerivAt p
          (Complex.reCLM.hasFDerivAt.comp p hdiv))
      refine (h.congr_of_eventuallyEq
        (Eventually.of_forall fun w => div_eq_mul_inv _ _)).congr_fderiv ?_
      ext v
      simp [hp0]
    rw [hq'.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have h1 : fderiv ℝ H p v = 0 := congrArg Prod.fst hv
    have h2 : (v / p).im = 0 := by rw [← hM]; exact congrArg Prod.snd hv
    have hv' : v = (v / p).re • p := by
      rw [Complex.real_smul]
      conv_lhs => rw [← div_mul_cancel₀ v hp0]
      congr 1
      exact Complex.ext rfl (by simp [h2])
    rw [hv', map_smul, smul_eq_mul] at h1
    rw [hv', (mul_eq_zero.1 h1).resolve_right hr.ne', zero_smul]
  obtain ⟨c, hpc, hcD, hcq, hce, hcs⟩ := exists_smoothChart hD hq hpD
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ q p : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp)).1 hinj⟩
  have hc0 : c p = 0 := by
    rw [hcq hpc]
    simp [q, hH0, rayCoord_self]
  have hsymm0 : c.symm 0 = p := by rw [← hc0, c.left_inv hpc]
  obtain ⟨c', hpc', -, hc'q, -, -⟩ :=
    exists_smoothChart isOpen_univ (hH.prodMk hS).contDiffOn (mem_univ p) hbij
  obtain ⟨ε, hε, hεc⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem (c.open_source.mem_nhds hpc) (c'.open_source.mem_nhds hpc'))
  -- segments are in the ball at the end and outside before
  set τ := min 1 (ε / (2 * (‖p‖ + ε)))
  have hden : 0 < ‖p‖ + ε := by positivity
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hlate : ∀ w ∈ ball p (ε / 2), ∀ s ∈ Icc (1 - τ) 1, s • w ∈ ball p ε := fun w hw s hs => by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have hs' : |s - 1| ≤ τ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
    calc ‖s • w - p‖ = ‖(s - 1) • w + (w - p)‖ := by rw [sub_smul, one_smul]; abel_nf
      _ ≤ |s - 1| * ‖w‖ + ‖w - p‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ε / (2 * (‖p‖ + ε)) * (‖p‖ + ε) + ‖w - p‖ := by
        gcongr
        · exact hs'.trans (min_le_right _ _)
        · linarith [norm_le_norm_add_norm_sub' w p]
      _ = ε / 2 + ‖w - p‖ := by field_simp
      _ < ε := by linarith
  obtain ⟨U, hU, hpU, hUearly⟩ : ∃ U, IsOpen U ∧ p ∈ U ∧
      ∀ w ∈ U, ∀ q ∈ (univ : Set Circle) ×ˢ Icc 0 (1 - τ), f (q.1, q.2 • w) < 0 := by
    have h := ((isCompact_univ (X := Circle)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1 - τ))).eventually_forall_of_forall_eventually
      (P := fun (w : ℂ) (q : Circle × ℝ) => f (q.1, q.2 • w) < 0) (x₀ := p)
      fun q hq => (hf.comp (continuous_snd.fst.prodMk
          (continuous_snd.snd.smul continuous_fst))).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (hneg q.1 q.2 ⟨hq.2.1, hq.2.2.trans_lt (by linarith)⟩))
    obtain ⟨U, hUp, hU, hpU⟩ := _root_.eventually_nhds_iff.1 h
    exact ⟨U, hU, hpU, hUp⟩
  have hmem : {z : ℝ × ℝ | z ∈ c.target ∧ c.symm z ∈ ball p (ε / 2) ∩ U} ∈ 𝓝 (0 : ℝ × ℝ) := by
    have ht : (0 : ℝ × ℝ) ∈ c.target := hc0 ▸ c.map_source hpc
    refine inter_mem (c.open_target.mem_nhds ht) ((c.continuousAt_symm ht).preimage_mem_nhds ?_)
    rw [hsymm0]
    exact inter_mem (ball_mem_nhds p (half_pos hε)) (hU.mem_nhds hpU)
  obtain ⟨ρ, hρ, hρc⟩ := nhds_basis_closedBall.mem_iff.1 hmem
  have hsquare : ∀ a b : ℝ, a ∈ Icc (-ρ) ρ → b ∈ Icc (-ρ) ρ →
      (a, b) ∈ c.target ∧ c.symm (a, b) ∈ ball p (ε / 2) ∩ U := fun a b ha hb => hρc <| by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le]
    exact ⟨ha, hb⟩
  have hball : ball p (ε / 2) ⊆ ball p ε := ball_subset_ball (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ.le⟩
  refine ⟨c, ρ, hρ, hpc, hcD.trans fun w hw => hw.1.1, hc0,
    fun w hw => ⟨hcq hw, (hcD hw).1.2⟩, hce, hcs,
    fun z hz => (hsquare z.1 z.2 hz.1 hz.2).1, fun a ha b hb hab => ?_,
    fun θ w hw hwρ s hs hfs => ?_⟩
  · obtain ⟨hta, hba⟩ := hsquare 0 a h0 ha
    obtain ⟨htb, hbb⟩ := hsquare 0 b h0 hb
    have hH' : ∀ l, (0, l) ∈ c.target → H (c.symm (0, l)) = 0 := fun l hl =>
      congrArg Prod.fst ((hcq (c.map_target hl)).symm.trans (c.right_inv hl))
    have hs' : c.symm (0, a) = c.symm (0, b) := c'.injOn (hεc (hball hba.1)).2 (hεc (hball hbb.1)).2
      (by
        rw [hc'q (hεc (hball hba.1)).2, hc'q (hεc (hball hbb.1)).2]
        exact Prod.ext ((hH' a hta).trans (hH' b htb).symm) hab)
    exact congrArg Prod.snd (c.symm.injOn hta htb hs')
  · obtain ⟨-, hwb, hwU⟩ := hsquare (c w).1 (c w).2 (Ioo_subset_Icc_self hwρ.1)
      (Ioo_subset_Icc_self hwρ.2)
    rw [c.left_inv hw] at hwb hwU
    have hlt : 1 - τ < s := by
      by_contra! hle
      exact (hUearly w hwU (θ, s) ⟨mem_univ _, hs.1, hle⟩).not_ge hfs
    have hs0 : 0 < s := lt_of_le_of_lt (by linarith [min_le_left (1 : ℝ) (ε / (2 * (‖p‖ + ε)))]) hlt
    have hin : ∀ u ∈ Icc s 1, u • w ∈ D := fun u hu =>
      hcD (hεc (hlate w hwb u ⟨hlt.le.trans hu.1, hu.2⟩)).1
    have hd : ∀ u, HasDerivAt (fun t : ℝ => H (t • w)) (fderiv ℝ H (u • w) w) u := fun u =>
      ((hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id' u).smul_const w)).congr_deriv (by rw [one_smul])
    have hmono : MonotoneOn (fun t : ℝ => H (t • w)) (Icc s 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc s 1)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [interior_Icc] at hu
          have h : 0 < fderiv ℝ H (u • w) (u • w) := (hin u (Ioo_subset_Icc_self hu)).1.2
          rw [map_smul, smul_eq_mul] at h
          rw [(hd u).deriv]
          exact ((mul_pos_iff_of_pos_left (hs0.trans hu.1)).1 h).le
    refine ⟨(hεc (hlate w hwb s ⟨hlt.le, hs.2⟩)).1, hs0, ?_, ?_⟩
    · rw [← hfH θ _ (hin s ⟨le_rfl, hs.2⟩).1.1]
      exact hfs
    · simpa using hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2

end Canon

end
