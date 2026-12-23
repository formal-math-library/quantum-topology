import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedHeight
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.GapCharts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightCap
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The children of a straight cap

On a wide chart a cut of a straight cap of small width is given by the formulas: in a gap of the
angle, between two levels, it is the cut of the piece outside a cylinder and a handle in it. The
film of a suture in a gap leads to the filled suture or to a rim circle parallel to it, and no
other film comes near, so the children of the cap are fillings of the children of the piece.

## Main results

* `Canon.Sutured.IsStraightCap.exists_children`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-! ### The model -/

/-- The gauge of the sheet at a level. -/
private def levelGauge (θ : ℝ → ℝ) (t : ℝ) : ℝ := Complex.normSq ((Circle.exp (θ t) : ℂ) - 1)

/-- The unit cylinder over `(-2, 2)` moved onto the edge of the cut of width `δ` in a gap. -/
private def gapMap (δ : ℝ) (θ m : ℝ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (Real.sqrt (1 + δ / levelGauge θ (m p.2)) • p.1, m p.2)

private theorem levelGauge_eq (θ : ℝ → ℝ) (t : ℝ) :
    levelGauge θ t = 2 - 2 * Real.cos (θ t) := by
  rw [levelGauge, normSq_sub_one_eq (Circle.norm_coe _), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  ring

private theorem levelGauge_nonneg (θ : ℝ → ℝ) (t : ℝ) : 0 ≤ levelGauge θ t :=
  Complex.normSq_nonneg _

private theorem levelGauge_pos {θ : ℝ → ℝ} {t : ℝ} (h : Circle.exp (θ t) ≠ 1) :
    0 < levelGauge θ t :=
  Complex.normSq_pos.2 fun h0 => h (Circle.ext (by simpa [sub_eq_zero] using h0))

private theorem sin_sq_eq (θ : ℝ → ℝ) (t : ℝ) :
    Real.sin (θ t) ^ 2 = levelGauge θ t * (1 - levelGauge θ t / 4) := by
  rw [levelGauge_eq, Real.sin_sq]
  ring

private theorem IsStraightAngle.contDiff_levelGauge {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) :
    ContDiff ℝ ∞ (levelGauge θ) := by
  rw [funext (levelGauge_eq θ)]
  exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hθ.contDiff))

/-- Small widths: the sutures of the cuts are near the axis and in the middle. -/
private def IsSmallWidth (θ : ℝ → ℝ) (C δ : ℝ) : Prop :=
  ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ w, levelGauge θ t * w ∈ Ioc 0 δ →
    levelGauge θ t * (C * t) = w * Real.sin (θ t) →
      |t| ≤ 1 / 2 ∧ 0 < w ∧ w ≤ 1 ∧
        (levelGauge θ t ≤ δ → w ^ 2 ≤ 2 * levelGauge θ t * C ^ 2)

private theorem IsStraightAngle.eventually_isSmallWidth {θ : ℝ → ℝ} (hθ : IsStraightAngle θ)
    {C : ℝ} (hC : 0 < C) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsSmallWidth θ C δ := by
  set G := levelGauge θ
  set c := min (G (-(1 / 2))) (G (1 / 2))
  have hc : 0 < c := lt_min (levelGauge_pos hθ.ne_one.1) (levelGauge_pos hθ.ne_one.2.2)
  have hη : 0 < min (1 / (2 * C ^ 2 + 1)) (c ^ 2 * C / 2) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ t ht w hw heq
  obtain ⟨hδ0, hδη⟩ := hδ
  have hδC : δ * (2 * C ^ 2 + 1) < 1 :=
    (lt_div_iff₀ (by positivity)).1 (hδη.trans_le (min_le_left _ _))
  have hG0 : 0 < G t := lt_of_le_of_ne (levelGauge_nonneg θ t)
    fun h => lt_irrefl (0 : ℝ) (by simpa [G, ← h] using hw.1)
  have hw0 : 0 < w := (mul_pos_iff_of_pos_left hG0).1 hw.1
  have ht2 : |t| ≤ 1 / 2 := by
    by_contra! h
    have hGc : c ≤ G t := by
      rcases lt_abs.1 h with h' | h'
      · exact (min_le_right _ _).trans_eq
          (by simp only [G, levelGauge, hθ.eq_of_ge t h'.le])
      · exact (min_le_left _ _).trans_eq
          (by simp only [G, levelGauge, hθ.eq_of_le t (by linarith)])
    have h1 : G t * (C * |t|) ≤ w := by
      rw [show G t * (C * |t|) = |G t * (C * t)| by
        rw [abs_mul, abs_mul, abs_of_pos hG0, abs_of_pos hC], heq, abs_mul, abs_of_pos hw0]
      exact mul_le_of_le_one_right hw0.le (Real.abs_sin_le_one _)
    have h2 : c ^ 2 * (C * (1 / 2)) ≤ G t * (G t * (C * |t|)) := by
      rw [← mul_assoc (G t), ← sq]
      gcongr
    have h3 := (mul_le_mul_of_nonneg_left h1 hG0.le).trans hw.2
    linarith [hδη.trans_le (min_le_right _ _)]
  have hkey : G t ≤ δ → w ^ 2 ≤ 2 * G t * C ^ 2 := fun hGδ => by
    have hGle : G t ≤ 1 := by nlinarith [sq_nonneg C]
    have hsq := congrArg (· ^ 2) heq
    simp only [mul_pow, sin_sq_eq] at hsq
    have h3 : G t * (C ^ 2 * t ^ 2) = w ^ 2 * (1 - G t / 4) :=
      mul_left_cancel₀ hG0.ne' (by linear_combination hsq)
    have ht4 : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_left hGle (sq_nonneg w),
      mul_le_mul_of_nonneg_left ht4 (show 0 ≤ G t * C ^ 2 by positivity),
      show 0 ≤ G t * C ^ 2 by positivity]
  refine ⟨ht2, hw0, ?_, hkey⟩
  rcases le_or_gt (G t) δ with h | h
  · have h1 := hkey h
    have h2 : G t * C ^ 2 ≤ δ * C ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg C)
    nlinarith
  · by_contra! h1
    nlinarith [hw.2]

/-- A gap of the cuts of width `δ`: the data of the child there. -/
private structure IsGap (δ C : ℝ) (τ θ m T : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ m
  deriv_pos : ∀ s, 0 < deriv m s
  isHandleProfile : IsHandleProfile T
  spec : ∀ s ∈ Ioo (-2 : ℝ) 2, m s ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * levelGauge θ (m s) ∧
    (0 < levelGauge θ (m s) ^ 2 * (C * m s) - δ * Real.sin (θ (m s)) ↔ 0 < s) ∧
    (levelGauge θ (m s) ^ 2 * (C * m s) - δ * Real.sin (θ (m s)) = 0 ↔ s = 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → (δ ≤ levelGauge θ (m s) *
        cappedHeight τ ((Real.sqrt (1 + δ / levelGauge θ (m s)) : ℂ) * z, m s) ↔
      0 ≤ handleHeight T (z, s))
  middle : ∀ s ∈ Ioo (-1 : ℝ) 1, m s ∈ Ioo (-1 : ℝ) 1
  exists_end : ∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ |a| < 1 ∧ (a = m 0 → a = 0) ∧
    ∀ t ∈ uIoo a (m 0), 0 < levelGauge θ t ∧
      0 < levelGauge θ t ^ 2 * (C * t) / Real.sin (θ t) ∧
      levelGauge θ t ^ 2 * (C * t) / Real.sin (θ t) ≤ δ

namespace IsGap

variable {δ C : ℝ} {τ θ m T : ℝ → ℝ} (h : IsGap δ C τ θ m T) (hδ : 0 < δ)
include h

theorem strictMono : StrictMono m := strictMono_of_deriv_pos h.deriv_pos

include hδ

theorem gauge_pos {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) : 0 < levelGauge θ (m s) := by
  linarith [(h.spec s hs).2.1]

theorem radius_sq {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) :
    levelGauge θ (m s) * Real.sqrt (1 + δ / levelGauge θ (m s)) ^ 2 =
      levelGauge θ (m s) + δ := by
  have hg := h.gauge_pos hδ hs
  rw [Real.sq_sqrt (by positivity), mul_add, mul_div_cancel₀ _ hg.ne', mul_one]

theorem radius_pos {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) :
    0 < Real.sqrt (1 + δ / levelGauge θ (m s)) := by
  have hg := h.gauge_pos hδ hs
  positivity

omit h hδ in
theorem norm_gapMap (p : ℂ × ℝ) :
    ‖(gapMap δ θ m p).1‖ = Real.sqrt (1 + δ / levelGauge θ (m p.2)) * ‖p.1‖ := by
  rw [gapMap, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The height of the cut of the piece in the gap. -/
theorem gauge_mul {p : ℂ × ℝ} (hp : p ∈ handleBox) :
    levelGauge θ (m p.2) * (‖(gapMap δ θ m p).1‖ ^ 2 - 1) - δ =
      (levelGauge θ (m p.2) + δ) * (‖p.1‖ ^ 2 - 1) := by
  rw [norm_gapMap, mul_pow, mul_sub, ← mul_assoc, h.radius_sq hδ hp.2]
  ring

theorem mapsTo : MapsTo (gapMap δ θ m) handleBox wideBox := fun p hp => by
  refine ⟨mem_ball_zero_iff.2 ?_, (h.spec p.2 hp.2).1⟩
  have hg := h.gauge_pos hδ hp.2
  have h5 : Real.sqrt (1 + δ / levelGauge θ (m p.2)) ≤ 5 / 2 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have : δ / levelGauge θ (m p.2) ≤ 4 :=
      (div_le_iff₀ hg).2 (h.spec p.2 hp.2).2.1.le
    linarith
  rw [norm_gapMap]
  have hp1 := mem_ball_zero_iff.1 hp.1
  nlinarith [norm_nonneg p.1, Real.sqrt_nonneg (1 + δ / levelGauge θ (m p.2))]

theorem injOn : InjOn (gapMap δ θ m) handleBox := fun p hp q hq he => by
  simp only [gapMap, Prod.mk.injEq] at he
  have hs : p.2 = q.2 := h.strictMono.injective he.2
  rw [hs] at he
  exact Prod.ext (smul_right_injective ℂ (h.radius_pos hδ hq.2).ne' he.1) hs

theorem contDiffAt (hθ : IsStraightAngle θ) {p : ℂ × ℝ} (hp : p ∈ handleBox) :
    ContDiffAt ℝ ∞ (gapMap δ θ m) p ∧ Bijective (fderiv ℝ (gapMap δ θ m) p) := by
  set ρ : ℝ → ℝ := fun s => Real.sqrt (1 + δ / levelGauge θ (m s))
  have hg := h.gauge_pos hδ hp.2
  have hρ : ContDiffAt ℝ ∞ ρ p.2 := by
    refine (contDiffAt_const.add (contDiffAt_const.div
      (hθ.contDiff_levelGauge.comp h.contDiff).contDiffAt hg.ne')).sqrt ?_
    exact (show 0 < 1 + δ / levelGauge θ (m p.2) by positivity).ne'
  refine ⟨((hρ.comp p contDiffAt_snd).smul contDiffAt_fst).prodMk
    (h.contDiff.contDiffAt.comp p contDiffAt_snd), ?_⟩
  have hm : HasFDerivAt (fun q : ℂ × ℝ => m q.2) _ p :=
    ((h.contDiff.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_snd
  have hr : HasFDerivAt (fun q : ℂ × ℝ => ρ q.2) _ p :=
    (hρ.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_snd
  have hF : HasFDerivAt (gapMap δ θ m) _ p := (hr.fun_smul hasFDerivAt_fst).prodMk hm
  rw [hF.fderiv]
  set L := fderiv ℝ ρ p.2
  refine (fun hi => ⟨hi, LinearMap.surjective_of_injective
    (f := (_ : ℂ × ℝ →L[ℝ] ℂ × ℝ).toLinearMap) hi⟩) ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  replace h2 : v.2 = 0 := (mul_eq_zero.1 (show v.2 * deriv m p.2 = 0 from h2)).resolve_right
    (h.deriv_pos p.2).ne'
  replace h1 : ρ p.2 • v.1 + L v.2 • p.1 = 0 := h1
  rw [h2, map_zero, zero_smul, add_zero, smul_eq_zero] at h1
  replace h1 : v.1 = 0 := h1.resolve_left (h.radius_pos hδ hp.2).ne'
  exact Prod.ext h1 h2

end IsGap

/-- A zero of the model is no minimum. -/
private theorem not_isLocalMin {T : ℝ → ℝ} (hT : IsHandleProfile T) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (h1 : ‖p.1‖ < 1) (h0 : handleHeight T p = 0) :
    ¬ IsLocalMin (handleHeight T) p := by
  intro hm
  have hpos : 0 < T p.2 := by rw [handleHeight] at h0; nlinarith [norm_nonneg p.1]
  rcases eq_or_ne p.1 0 with hz | hz
  · have hval : T p.2 = 1 := by rw [handleHeight, hz, norm_zero] at h0; linarith
    have hmin : IsLocalMin T p.2 := by
      have hc : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (show _ ∈ 𝓝 (p.1, p.2) from hm)] with t ht
      simpa [handleHeight, hz] using ht
    have hge : 1 ≤ |p.2| := by
      by_contra! hlt
      exact (hT.one_lt p.2 (abs_le.1 hlt.le)).ne' hval
    have := hT.deriv_neg p.2 hp.2 hge hpos
    rw [hmin.deriv_eq_zero, mul_zero] at this
    exact lt_irrefl 0 this
  · have hc : ContinuousAt (fun r : ℝ => (r • p.1, p.2)) 1 := by fun_prop
    have hev := hc.preimage_mem_nhds (show _ ∈ 𝓝 ((1 : ℝ) • p.1, p.2) by rw [one_smul]; exact hm)
    obtain ⟨r, hr, hr'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have hle : ‖p.1‖ ^ 2 - 1 + T p.2 ≤ ‖r • p.1‖ ^ 2 - 1 + T p.2 := hr
    rw [norm_smul, Real.norm_of_nonneg hr'.1.le, mul_pow] at hle
    nlinarith [mul_lt_mul_of_pos_right
      (show r ^ 2 < 1 by nlinarith [hr'.1, hr'.2]) (show 0 < ‖p.1‖ ^ 2 by positivity)]

/-- The points between a point of the disc and the circle are above the model as well. -/
private theorem exists_radial {T : ℝ → ℝ} {p : ℂ × ℝ} (hp : p ∈ handleBox) (h1 : ‖p.1‖ ≤ 1)
    (h0 : 0 ≤ handleHeight T p) :
    ∃ (S : Set (ℂ × ℝ)) (u : ℂ), IsPreconnected S ∧ p ∈ S ∧ (u, p.2) ∈ S ∧ ‖u‖ = 1 ∧
      ∀ q ∈ S, q ∈ handleBox ∧ ‖q.1‖ ≤ 1 ∧ 0 ≤ handleHeight T q := by
  obtain ⟨u, hu, hpu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖p.1‖ • u = p.1 := by
    rcases eq_or_ne p.1 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    · exact ⟨‖p.1‖⁻¹ • p.1, by simp [h], by simp [h]⟩
  refine ⟨(fun r : ℝ => (r • u, p.2)) '' Icc ‖p.1‖ 1, u,
    isPreconnected_Icc.image _ (by fun_prop), ⟨‖p.1‖, ⟨le_rfl, h1⟩, Prod.ext hpu rfl⟩,
    ⟨1, ⟨h1, le_rfl⟩, by simp⟩, hu, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr.1
  have hn : ‖r • u‖ = r := by simp [hu, abs_of_nonneg hr0]
  refine ⟨⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [hr.2]), hp.2⟩, hn.trans_le hr.2, ?_⟩
  rw [handleHeight] at h0
  simp only [handleHeight, hn]
  nlinarith [mul_self_le_mul_self (norm_nonneg p.1) hr.1]

/-- The outside of the unit cylinder in the box is connected. -/
private theorem isPreconnected_shell : IsPreconnected (handleBox ∩ {p : ℂ × ℝ | 1 ≤ ‖p.1‖}) := by
  have h : handleBox ∩ {p : ℂ × ℝ | 1 ≤ ‖p.1‖} =
      ((fun v : ℝ × ℂ => v.1 • v.2) '' (Ico 1 2 ×ˢ sphere 0 1)) ×ˢ Ioo (-2 : ℝ) 2 := by
    refine Set.ext fun ⟨z, s⟩ => ⟨fun ⟨hp, h1⟩ => ⟨⟨(‖z‖, ‖z‖⁻¹ • z),
      ⟨⟨h1, mem_ball_zero_iff.1 hp.1⟩, ?_⟩, ?_⟩, hp.2⟩, ?_⟩
    · have : ‖z‖ ≠ 0 := by have h1' : 1 ≤ ‖z‖ := h1; linarith
      simp [this]
    · have : ‖z‖ ≠ 0 := by have h1' : 1 ≤ ‖z‖ := h1; linarith
      simp [this]
    · rintro ⟨⟨⟨c, w⟩, ⟨hc, hw⟩, rfl⟩, hs⟩
      have hn : ‖c • w‖ = c := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans hc.1)]
      exact ⟨⟨mem_ball_zero_iff.2 (hn.trans_lt hc.2), hs⟩, hn.ge.trans' hc.1⟩
  rw [h]
  exact ((isPreconnected_Ico.prod (isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
    0 zero_le_one).isPreconnected).image _ (by fun_prop)).prod isPreconnected_Ioo

/-! ### A wide chart -/

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The chart `e` with the formulas of a straight cap. -/
private structure IsWideChart (ι : N → M) (P : Piece N) (φ : N → ℂ) (Q : Piece M) (ψ : M → ℂ)
    (C : ℝ) (e : ℂ × ℝ → M) (τ θ : ℝ → ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e wideBox
  injOn : InjOn e wideBox
  bijective : ∀ p ∈ wideBox, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p)
  apply_image : ∀ y ∈ P.side, ψ (ι y) = φ y
  spec : ∀ p ∈ wideBox, (e p ∈ ι '' P.side ↔ 1 ≤ ‖p.1‖) ∧
    Q.height (e p) = cappedHeight τ p ∧ Q.sign (e p) = C * p.2 ∧
    ψ (e p) = Circle.exp (θ p.2) ∧
    ∀ y ∈ P.side, ι y = e p → P.height y = ‖p.1‖ ^ 2 - 1 ∧ P.sign y = C * p.2

variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ} {C δ : ℝ}
  {e : ℂ × ℝ → M} {τ θ m T : ℝ → ℝ}

private theorem isOpen_wideBox : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo

namespace IsWideChart

variable (hw : IsWideChart ι P φ Q ψ C e τ θ)
include hw

theorem cut_apply {p : ℂ × ℝ} (hp : p ∈ wideBox) :
    Q.cutHeight ψ δ (e p) = levelGauge θ p.2 * cappedHeight τ p - δ ∧
      Q.cutSign ψ (e p) =
        levelGauge θ p.2 * (C * p.2) - cappedHeight τ p * Real.sin (θ p.2) := by
  obtain ⟨-, h1, h2, h3, -⟩ := hw.spec p hp
  simp [Piece.cutHeight, Piece.cutSign, Piece.cutGauge, levelGauge, h1, h2, h3]

theorem point_apply {p : ℂ × ℝ} (hp : p ∈ wideBox) {y : N} (hy : y ∈ P.side) (he : ι y = e p) :
    1 ≤ ‖p.1‖ ∧ P.height y = ‖p.1‖ ^ 2 - 1 ∧ φ y = Circle.exp (θ p.2) ∧
      Piece.cutGauge φ y = levelGauge θ p.2 ∧
      P.cutHeight φ δ y = levelGauge θ p.2 * (‖p.1‖ ^ 2 - 1) - δ ∧
      P.cutSign φ y =
        levelGauge θ p.2 * (C * p.2) - (‖p.1‖ ^ 2 - 1) * Real.sin (θ p.2) := by
  obtain ⟨h0, -, -, h3, h4⟩ := hw.spec p hp
  obtain ⟨h4, h5⟩ := h4 y hy he
  have hφ : φ y = Circle.exp (θ p.2) := by rw [← hw.apply_image y hy, he, h3]
  refine ⟨h0.1 ⟨y, hy, he⟩, h4, hφ, ?_⟩
  simp [Piece.cutHeight, Piece.cutSign, Piece.cutGauge, levelGauge, h4, h5, hφ]

/-- The film of a suture whose closure comes into the box stays in it. -/
theorem mem_image_of_mem_closure [T2Space M] (hsmall : IsSmallWidth θ C δ) {U : Set N}
    (hU : IsOpen U) (hPU : P.side ⊆ U) (hιc : ContinuousOn ι U) (ho : IsOpen (e '' wideBox))
    {y z : N} (hy : y ∈ P.sutureFilm φ δ)
    (hz : z ∈ closure (connectedComponentIn (P.sutureFilm φ δ) y)) (hzU : z ∈ U)
    (hzb : ι z ∈ e '' wideBox) : ι y ∈ e '' wideBox := by
  set B := closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)
  have hBw : B ⊆ wideBox := prod_mono (closedBall_subset_ball (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hB : IsClosed (e '' B) := (((isCompact_closedBall _ _).prod
    isCompact_Icc).image_of_continuousOn (hw.contMDiffOn.continuousOn.mono hBw)).isClosed
  set K := connectedComponentIn (P.sutureFilm φ δ) y
  have hside : ∀ k ∈ P.sutureFilm φ δ, k ∈ P.side := fun k hk =>
    (pos_of_mul_pos_right hk.1.1 (Complex.normSq_nonneg _)).le
  have hfilm : ∀ k ∈ P.sutureFilm φ δ, ι k ∈ e '' wideBox → ι k ∈ e '' B := by
    rintro k hk ⟨p, hp, hpk⟩
    obtain ⟨h1, h2, -, h4, -, h6⟩ := hw.point_apply (δ := δ) hp (hside k hk) hpk.symm
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    rw [h2, h4] at hk1 hk2
    rw [h6, sub_eq_zero] at hk3
    obtain ⟨ht, -, hle, -⟩ := hsmall p.2 hp.2 _ ⟨hk1, hk2⟩ hk3
    refine ⟨p, ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ht⟩, hpk⟩
    nlinarith [norm_nonneg p.1]
  have hu : IsOpen (U ∩ ι ⁻¹' (e '' wideBox)) := hιc.isOpen_inter_preimage hU ho
  have hv : IsOpen (U ∩ ι ⁻¹' (e '' B)ᶜ) := hιc.isOpen_inter_preimage hU hB.isOpen_compl
  by_contra hne
  obtain ⟨k, hk, hku⟩ := mem_closure_iff.1 hz _ hu ⟨hzU, hzb⟩ |>.imp fun k hk => And.symm hk
  obtain ⟨j, hj, ⟨-, hju⟩, -, hjv⟩ := isPreconnected_connectedComponentIn _ _ hu hv
    (fun j hj => by
      have hj' := connectedComponentIn_subset _ _ hj
      by_cases h : ι j ∈ e '' wideBox
      · exact .inl ⟨hPU (hside j hj'), h⟩
      · exact .inr ⟨hPU (hside j hj'), fun h' => h (image_mono hBw h')⟩)
    ⟨k, hk, hku⟩ ⟨y, mem_connectedComponentIn hy, hPU (hside y hy),
      fun h => hne (image_mono hBw h)⟩
  exact hjv (hfilm j (connectedComponentIn_subset _ _ hj) hju)

/-- The film of the suture of a gap leads to the filled suture or to a rim circle in the box. -/
theorem exists_filled [T2Space M] {x : N} (hθ : IsStraightAngle θ) (hδ : 0 < δ)
    (hsmall : IsSmallWidth θ C δ) (hgap : IsGap δ C τ θ m T) (hC : 0 < C)
    (hinj : InjOn ι P.side) (hcont : ContinuousOn ι P.side)
    (hcirc : e '' (sphere 0 1 ×ˢ {0}) = ι '' connectedComponentIn P.filled x)
    (hpar : ∀ y ∈ P.rim φ, ι y ∈ e '' wideBox → P.IsParallelToFilled φ y)
    {u : ℂ} (hu : ‖u‖ = 1) {y : N} (hy : y ∈ P.side) (hye : ι y = e (gapMap δ θ m (u, 0))) :
    ∃ z ∈ closure (connectedComponentIn (P.sutureFilm φ δ) y),
      z ∈ P.filled ∨ P.IsParallelToFilled φ z := by
  have : Nonempty N := ⟨y⟩
  set D := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set q : ℝ × ℝ → ℂ × ℝ := fun r => (Real.sqrt (1 + r.2) • u, r.1)
  have hq : ∀ r ∈ D, q r ∈ wideBox ∧ ‖(q r).1‖ ^ 2 - 1 = r.2 ∧ 1 ≤ ‖(q r).1‖ := by
    intro r hr
    have h1 : ‖(q r).1‖ = Real.sqrt (1 + r.2) := by
      simp [q, hu, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : Real.sqrt (1 + r.2) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith [hr.2.2])
    refine ⟨⟨mem_ball_zero_iff.2 (by linarith), by linarith [hr.1.1], by linarith [hr.1.2]⟩, ?_,
      by rw [h1]; exact Real.one_le_sqrt.2 (by linarith [hr.2.1])⟩
    rw [h1, Real.sq_sqrt (by linarith [hr.2.1])]
    ring
  set g := invFunOn ι P.side
  have hgc : ContinuousOn g (ι '' P.side) := continuousOn_invFunOn P.isCompact_side hcont hinj
  have hmem : ∀ r ∈ D, e (q r) ∈ ι '' P.side := fun r hr =>
    ((hw.spec _ (hq r hr).1).1).2 (hq r hr).2.2
  set a : ℝ × ℝ → N := fun r => g (e (q r))
  have hac : ContinuousOn a D := hgc.comp (hw.contMDiffOn.continuousOn.comp
    (((Real.continuous_sqrt.comp (continuous_const.add continuous_snd)).smul
      continuous_const).prodMk continuous_fst).continuousOn fun r hr => (hq r hr).1) hmem
  have ha : ∀ r ∈ D, a r ∈ P.side ∧ ι (a r) = e (q r) := fun r hr =>
    ⟨invFunOn_mem (hmem r hr), invFunOn_eq (hmem r hr)⟩
  have hfilm : ∀ r ∈ D, levelGauge θ r.1 * r.2 ∈ Ioc 0 δ →
      levelGauge θ r.1 * (C * r.1) = r.2 * Real.sin (θ r.1) → a r ∈ P.sutureFilm φ δ := by
    intro r hr h1 h2
    obtain ⟨-, hh, -, hg, -, hs⟩ := hw.point_apply (δ := δ) (hq r hr).1 (ha r hr).1 (ha r hr).2
    rw [(hq r hr).2.1] at hh hs
    exact ⟨by rw [hg, hh]; exact h1, hs.trans (sub_eq_zero.2 h2)⟩
  have hfix : ∀ r ∈ D, ι y = e (q r) → a r = y := fun r hr h =>
    hinj (ha r hr).1 hy ((ha r hr).2.trans h.symm)
  -- the end on the unit circle
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, t = 0 ∨ Circle.exp (θ t) = 1 →
      a (t, 0) ∈ P.filled ∨ P.IsParallelToFilled φ (a (t, 0)) := by
    intro t ht h
    have hD : (t, (0 : ℝ)) ∈ D := ⟨ht, by norm_num⟩
    obtain ⟨hb, hn, -⟩ := hq _ hD
    rcases h with rfl | h
    · obtain ⟨w, hw', hwe⟩ : e (q (0, 0)) ∈ ι '' connectedComponentIn P.filled x :=
        hcirc.le ⟨_, ⟨mem_sphere_zero_iff_norm.2 (by simpa [q] using hu), by simp [q]⟩, rfl⟩
      have hwF := connectedComponentIn_subset _ _ hw'
      rw [← hinj (show w ∈ P.side from ((P.filled_subset hwF).1 : P.height w = 0).ge) (ha _ hD).1
        (hwe.trans (ha _ hD).2.symm)]
      exact .inl hwF
    · obtain ⟨-, hh, hφ, -⟩ := hw.point_apply (δ := δ) hb (ha _ hD).1 (ha _ hD).2
      exact .inr (hpar _ ⟨hh.trans hn, hφ.trans (by simp [q, h])⟩ ⟨_, hb, (ha _ hD).2.symm⟩)
  set F := P.sutureFilm φ δ
  set K := connectedComponentIn F y
  -- the radial segment over the middle
  have hrad : ∀ w ∈ Ioc (0 : ℝ) 1, Real.sin (θ 0) = 0 → levelGauge θ 0 * w ≤ δ →
      a (0, w) ∈ K → a (0, 0) ∈ closure K := fun w hw hs hle hK => by
    have hsub : ({0} : Set ℝ) ×ˢ Ioc 0 w ⊆ D :=
      prod_mono (by simp) (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hw.2))
    have hcl : closure (({0} : Set ℝ) ×ˢ Ioc 0 w) = {0} ×ˢ Icc 0 w := by
      rw [closure_prod_eq, closure_singleton, closure_Ioc hw.1.ne]
    have hL : a '' ({0} ×ˢ Ioc 0 w) ⊆ F := by
      rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact hfilm (0, v) (hsub ⟨rfl, hv⟩) ⟨mul_pos (levelGauge_pos hθ.ne_one.2.1) hv.1,
        (mul_le_mul_of_nonneg_left hv.2 (levelGauge_nonneg _ _)).trans hle⟩ (by simp [hs])
    have hLK : a '' ({0} ×ˢ Ioc 0 w) ⊆ K := by
      have hwm : ((0 : ℝ), w) ∈ ({0} : Set ℝ) ×ˢ Ioc 0 w := ⟨rfl, hw.1, le_rfl⟩
      exact (((isPreconnected_singleton.prod isPreconnected_Ioc).image _ (hac.mono hsub)
        ).subset_connectedComponentIn (mem_image_of_mem a hwm) hL).trans
          (connectedComponentIn_eq hK).ge
    refine closure_mono hLK (ContinuousOn.image_closure (hac.mono ?_)
      (mem_image_of_mem a (show ((0 : ℝ), (0 : ℝ)) ∈ _ from hcl.ge ⟨rfl, le_rfl, hw.1.le⟩)))
    rw [hcl]
    exact prod_mono (by simp) (Icc_subset_Icc_right hw.2)
  -- the suture
  obtain ⟨ht₀, -, -, heq, -⟩ := hgap.spec 0 (by norm_num)
  have hg₀ := hgap.gauge_pos hδ (s := 0) (by norm_num)
  set t₀ := m 0
  set g₀ := levelGauge θ t₀
  have heq₀ : g₀ * (C * t₀) = δ / g₀ * Real.sin (θ t₀) := by
    rw [div_mul_eq_mul_div, eq_div_iff hg₀.ne']
    linear_combination heq.2 rfl
  obtain ⟨-, hw₀, hw₀1, -⟩ := hsmall t₀ ht₀ (δ / g₀)
    (by rw [mul_div_cancel₀ _ hg₀.ne']; exact ⟨hδ, le_rfl⟩) heq₀
  have ht₁ : t₀ ∈ Ioo (-1 : ℝ) 1 := hgap.middle 0 (by norm_num)
  have hD₀ : (t₀, δ / g₀) ∈ D := ⟨Ioo_subset_Icc_self ht₁, hw₀.le, hw₀1⟩
  have hy₀ : a (t₀, δ / g₀) = y := hfix _ hD₀ hye
  have hyF : y ∈ F := hy₀ ▸ hfilm _ hD₀
    (by rw [mul_div_cancel₀ _ hg₀.ne']; exact ⟨hδ, le_rfl⟩) heq₀
  have hyK : y ∈ K := mem_connectedComponentIn hyF
  by_cases h0 : t₀ = 0
  · refine ⟨_, hrad _ ⟨hw₀, hw₀1⟩ ?_ ?_ (h0 ▸ hy₀.symm ▸ hyK), hend 0 (by norm_num) (.inl rfl)⟩
    · have := heq₀.symm
      rw [h0, mul_zero, mul_zero, mul_eq_zero] at this
      exact this.resolve_left (by simpa [h0] using hw₀.ne')
    · rw [← h0, mul_div_cancel₀ _ hg₀.ne']
  obtain ⟨c, hc, hc1, hc0, hseg⟩ := hgap.exists_end
  have hne : c ≠ t₀ := fun h => h0 (h.symm.trans (hc0 h))
  have hs₀ : Real.sin (θ t₀) ≠ 0 := fun h => by
    rw [h, mul_zero] at heq₀
    exact mul_ne_zero hg₀.ne' (mul_ne_zero hC.ne' h0) heq₀
  set S := uIcc c t₀ \ {c}
  have hS : IsPreconnected S := by
    rcases hne.lt_or_gt with h | h
    · simpa [S, uIcc_of_le h.le] using isPreconnected_Ioc
    · simpa [S, uIcc_of_ge h.le] using isPreconnected_Ico
  have hcI : c ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc1.le
  have hSI : S ⊆ Icc (-1 : ℝ) 1 :=
    sdiff_subset.trans (Set.uIcc_subset_Icc hcI (Ioo_subset_Icc_self ht₁))
  set W : ℝ → ℝ := fun t => levelGauge θ t * (C * t) / Real.sin (θ t)
  have hspec : ∀ t ∈ S, Real.sin (θ t) ≠ 0 ∧ levelGauge θ t * W t ∈ Ioc 0 δ ∧
      levelGauge θ t * (C * t) = W t * Real.sin (θ t) := fun t ht => by
    have key : Real.sin (θ t) ≠ 0 ∧ levelGauge θ t * W t ∈ Ioc 0 δ := by
      by_cases h : t = t₀
      · subst h
        refine ⟨hs₀, ?_⟩
        simp only [W]
        rw [heq₀, mul_div_cancel_right₀ _ hs₀, mul_div_cancel₀ _ hg₀.ne']
        exact ⟨hδ, le_rfl⟩
      · have ht' : t ∈ uIoo c t₀ := by
          rcases hne.lt_or_gt with hl | hl
          · rw [uIoo_of_lt hl]
            exact ⟨lt_of_le_of_ne (uIcc_of_le hl.le ▸ ht.1).1 (Ne.symm ht.2),
              lt_of_le_of_ne (uIcc_of_le hl.le ▸ ht.1).2 h⟩
          · rw [uIoo_of_gt hl]
            exact ⟨lt_of_le_of_ne (uIcc_of_ge hl.le ▸ ht.1).1 (Ne.symm h),
              lt_of_le_of_ne (uIcc_of_ge hl.le ▸ ht.1).2 ht.2⟩
        obtain ⟨-, h2, h3⟩ := hseg t ht'
        have he : levelGauge θ t * W t = levelGauge θ t ^ 2 * (C * t) / Real.sin (θ t) := by
          simp only [W]; ring
        refine ⟨fun h' => ?_, he ▸ ⟨h2, h3⟩⟩
        rw [h', div_zero] at h2
        exact lt_irrefl _ h2
    exact ⟨key.1, key.2, by simp only [W]; rw [div_mul_cancel₀ _ key.1]⟩
  set G := (fun t => (t, W t)) '' S
  have hGD : G ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    have hI := hSI ht
    obtain ⟨-, h1, h2, -⟩ := hsmall t ⟨by linarith [hI.1], by linarith [hI.2]⟩ (W t)
      (hspec t ht).2.1 (hspec t ht).2.2
    exact ⟨hI, h1.le, h2⟩
  have hθc := hθ.contDiff.continuous
  have hgcont : Continuous (levelGauge θ) := hθ.contDiff_levelGauge.continuous
  have hGK : a '' G ⊆ K := by
    refine (IsPreconnected.image ?_ _ (hac.mono hGD)).subset_connectedComponentIn
      ⟨(t₀, W t₀), mem_image_of_mem _ ⟨right_mem_uIcc, hne.symm⟩, ?_⟩ ?_
    · refine hS.image _ (continuousOn_id.prodMk ?_)
      exact (hgcont.mul (continuous_const.mul continuous_id)).continuousOn.div
        (Real.continuous_sin.comp hθc).continuousOn fun t ht => (hspec t ht).1
    · rw [show W t₀ = δ / g₀ by simp only [W]; rw [heq₀, mul_div_cancel_right₀ _ hs₀]]
      exact hy₀
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact hfilm _ (hGD (mem_image_of_mem _ ht)) (hspec t ht).2.1 (hspec t ht).2.2
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hclD : closure G ⊆ D := hDc.isClosed.closure_subset_iff.2 hGD
  obtain ⟨⟨c', w₀⟩, hwG, hc'⟩ : c ∈ Prod.fst '' closure G := by
    have hcl : c ∈ closure S := by
      rcases hne.lt_or_gt with h | h
      · simp [S, closure_Ioc h.ne, h.le]
      · simp [S, closure_Ico h.ne, h.le]
    have hK : IsClosed (Prod.fst '' closure G) :=
      ((hDc.of_isClosed_subset isClosed_closure hclD).image continuous_fst).isClosed
    refine hK.closure_subset_iff.2 ?_ hcl
    exact fun t ht => ⟨(t, W t), subset_closure (mem_image_of_mem _ ht), rfl⟩
  obtain rfl : c = c' := hc'.symm
  have hmemK : a (c, w₀) ∈ closure K := closure_mono hGK
    (ContinuousOn.image_closure (hac.mono hclD) (mem_image_of_mem a hwG))
  have hwI := (hclD hwG).2
  have hclosed : levelGauge θ c * w₀ ∈ Icc 0 δ ∧
      levelGauge θ c * (C * c) = w₀ * Real.sin (θ c) ∧
      (δ ≤ levelGauge θ c ∨ w₀ ^ 2 ≤ 2 * levelGauge θ c * C ^ 2) := by
    have hZ : IsClosed {r : ℝ × ℝ | levelGauge θ r.1 * r.2 ∈ Icc 0 δ ∧
        levelGauge θ r.1 * (C * r.1) = r.2 * Real.sin (θ r.1) ∧
        (δ ≤ levelGauge θ r.1 ∨ r.2 ^ 2 ≤ 2 * levelGauge θ r.1 * C ^ 2)} :=
      (isClosed_Icc.preimage (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (f := fun _ : ℝ × ℝ => δ) (g := fun r => levelGauge θ r.1) (by fun_prop)
            (by fun_prop)).union (isClosed_le (f := fun r : ℝ × ℝ => r.2 ^ 2)
            (g := fun r => 2 * levelGauge θ r.1 * C ^ 2) (by fun_prop) (by fun_prop))))
    refine hZ.closure_subset_iff.2 ?_ hwG
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, h1, h2⟩ := hspec t ht
    have hI := hSI ht
    refine ⟨Ioc_subset_Icc_self h1, h2, ?_⟩
    rcases le_total δ (levelGauge θ t) with h | h
    · exact .inl h
    · exact .inr ((hsmall t ⟨by linarith [hI.1], by linarith [hI.2]⟩ (W t) h1 h2).2.2.2 h)
  obtain ⟨hgw, hgs, hgle⟩ := hclosed
  rcases hwI.1.eq_or_lt with hw0 | hw0
  · exact ⟨_, hw0 ▸ hmemK, hend c hcI hc⟩
  rcases hc with rfl | hlev
  · have hs0 : Real.sin (θ 0) = 0 := by
      have := hgs.symm
      rw [mul_zero, mul_zero, mul_eq_zero] at this
      exact this.resolve_left hw0.ne'
    have hF : a (0, w₀) ∈ F := hfilm _ ⟨hcI, hwI⟩
      ⟨mul_pos (levelGauge_pos hθ.ne_one.2.1) hw0, hgw.2⟩ hgs
    have hK : a (0, w₀) ∈ K :=
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hmemK subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ hyK) (insert_subset hF (connectedComponentIn_subset _ _))
        (mem_insert _ _)
    exact ⟨_, hrad w₀ ⟨hw0, hwI.2⟩ hs0 hgw.2 hK, hend 0 hcI (.inl rfl)⟩
  · have hgz : levelGauge θ c = 0 := by simp [levelGauge, hlev]
    rw [hgz] at hgle
    rcases hgle with h | h
    · linarith
    · nlinarith

/-! ### The chart of a gap -/

variable (hgap : IsGap δ C τ θ m T) (hδ : 0 < δ)
include hgap hδ

theorem gap_isChart [IsManifold (𝓡 3) ∞ M] (hθ : IsStraightAngle θ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e ∘ gapMap δ θ m) handleBox ∧
      IsOpenEmbedding (handleBox.domRestrict (e ∘ gapMap δ θ m)) ∧
      ∀ p ∈ handleBox, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ gapMap δ θ m) p) := by
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e ∘ gapMap δ θ m) handleBox :=
    hw.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.2 fun p hp =>
      (hgap.contDiffAt hδ hθ hp).1.contDiffWithinAt) (hgap.mapsTo hδ)
  have hi : InjOn (e ∘ gapMap δ θ m) handleBox :=
    hw.injOn.comp (hgap.injOn hδ) (hgap.mapsTo hδ)
  have hd : ∀ p ∈ handleBox,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ gapMap δ θ m) p) := fun p hp => by
    obtain ⟨h1, h2⟩ := hgap.contDiffAt hδ hθ hp
    rw [mfderiv_comp p ((hw.contMDiffOn.contMDiffAt (isOpen_wideBox.mem_nhds
      (hgap.mapsTo hδ hp))).mdifferentiableAt (by simp))
      (h1.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hw.bijective _ (hgap.mapsTo hδ hp)).comp h2
  refine ⟨hs, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 hs.continuousOn) hi.injective fun V hV => ?_, hd⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨-, -, ho, -⟩ := exists_leftInverse_mvfderiv (hbox.inter hW)
    (hs.mono inter_subset_left) (hi.mono inter_subset_left) fun p hp => hd p hp.1
  convert ho using 1
  exact Set.ext fun y => ⟨fun ⟨p, hp, he⟩ => ⟨p, ⟨p.2, hp⟩, he⟩,
    fun ⟨p, hp, he⟩ => ⟨⟨p, hp.1⟩, hp.2, he⟩⟩

theorem gap_point {p : ℂ × ℝ} (hp : p ∈ handleBox) {y : N} (hy : y ∈ P.side)
    (he : ι y = e (gapMap δ θ m p)) :
    P.cutHeight φ δ y = (levelGauge θ (m p.2) + δ) * (‖p.1‖ ^ 2 - 1) ∧
      (P.cutHeight φ δ y = 0 → levelGauge θ (m p.2) * P.cutSign φ y =
        levelGauge θ (m p.2) ^ 2 * (C * m p.2) - δ * Real.sin (θ (m p.2))) := by
  obtain ⟨-, -, -, -, h4, h5⟩ := hw.point_apply (δ := δ) (hgap.mapsTo hδ hp) hy he
  refine ⟨h4.trans (hgap.gauge_mul hδ hp), fun h0 => ?_⟩
  rw [h5]
  rw [h4, show (gapMap δ θ m p).2 = m p.2 from rfl] at h0
  rw [show (gapMap δ θ m p).2 = m p.2 from rfl]
  linear_combination -Real.sin (θ (m p.2)) * h0

/-- In a gap the cut of the piece is the outside of the unit cylinder. -/
theorem gap_mem_piece {p : ℂ × ℝ} (hp : p ∈ handleBox) :
    e (gapMap δ θ m p) ∈ ι '' {y | 0 ≤ P.cutHeight φ δ y} ↔ 1 ≤ ‖p.1‖ := by
  have hg := hgap.gauge_pos hδ hp.2
  constructor
  · rintro ⟨y, hy : 0 ≤ P.cutHeight φ δ y, he⟩
    rw [(hw.gap_point hgap hδ hp (show 0 ≤ P.height y from (P.cutHeight_nonneg_subset hδ hy).1.le)
      he).1] at hy
    nlinarith [norm_nonneg p.1, (mul_nonneg_iff_of_pos_left (add_pos hg hδ)).1 hy]
  · intro h1
    have h1' : 1 ≤ ‖p.1‖ ^ 2 := by nlinarith
    have h2 : 0 ≤ levelGauge θ (m p.2) * (‖(gapMap δ θ m p).1‖ ^ 2 - 1) - δ := by
      rw [hgap.gauge_mul hδ hp]
      exact mul_nonneg (add_pos hg hδ).le (sub_nonneg.2 h1')
    obtain ⟨y, hy, he⟩ := (hw.spec _ (hgap.mapsTo hδ hp)).1.2
      (by
        by_contra! h
        have : ‖(gapMap δ θ m p).1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gapMap δ θ m p).1]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.2 this)])
    refine ⟨y, show 0 ≤ P.cutHeight φ δ y from ?_, he⟩
    rw [(hw.gap_point hgap hδ hp hy he).1]
    exact mul_nonneg (add_pos hg hδ).le (sub_nonneg.2 h1')

theorem gap_mem_cap {p : ℂ × ℝ} (hp : p ∈ handleBox) (h1 : ‖p.1‖ ≤ 1) :
    0 ≤ Q.cutHeight ψ δ (e (gapMap δ θ m p)) ↔ 0 ≤ handleHeight T p := by
  rw [(hw.cut_apply (hgap.mapsTo hδ hp)).1, sub_nonneg]
  simp only [gapMap, Complex.real_smul]
  exact (hgap.spec p.2 hp.2).2.2.2.2 p.1 h1

theorem gap_cap_sign {p : ℂ × ℝ} (hp : p ∈ handleBox)
    (h0 : Q.cutHeight ψ δ (e (gapMap δ θ m p)) = 0) :
    (0 < Q.cutSign ψ (e (gapMap δ θ m p)) ↔ 0 < p.2) ∧
      (Q.cutSign ψ (e (gapMap δ θ m p)) = 0 ↔ p.2 = 0) := by
  have hg := hgap.gauge_pos hδ hp.2
  obtain ⟨h2, h3⟩ := hw.cut_apply (δ := δ) (hgap.mapsTo hδ hp)
  rw [h2] at h0
  obtain ⟨-, -, hpos, hzero, -⟩ := hgap.spec p.2 hp.2
  have key : levelGauge θ (m p.2) * Q.cutSign ψ (e (gapMap δ θ m p)) =
      levelGauge θ (m p.2) ^ 2 * (C * m p.2) - δ * Real.sin (θ (m p.2)) := by
    rw [h3]
    simp only [show (gapMap δ θ m p).2 = m p.2 from rfl] at h0 ⊢
    linear_combination -Real.sin (θ (m p.2)) * h0
  rw [← key] at hpos hzero
  exact ⟨(mul_pos_iff_of_pos_left hg).symm.trans hpos,
    (mul_eq_zero_iff_left hg.ne').symm.trans hzero⟩

theorem exists_segment [IsManifold (𝓡 3) ∞ M] (hθ : IsStraightAngle θ) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (h1 : ‖p.1‖ ≤ 1) (h0 : 0 ≤ handleHeight T p) :
    ∃ S ⊆ {w | 0 ≤ Q.cutHeight ψ δ w}, IsPreconnected S ∧ e (gapMap δ θ m p) ∈ S ∧
      ∃ u, ‖u‖ = 1 ∧ (u, p.2) ∈ handleBox ∧ e (gapMap δ θ m (u, p.2)) ∈ S := by
  obtain ⟨S, u, hS, hpS, huS, hu, hall⟩ := exists_radial hp h1 h0
  exact ⟨(e ∘ gapMap δ θ m) '' S, image_subset_iff.2 fun q hq =>
      (hw.gap_mem_cap hgap hδ (hall q hq).1 (hall q hq).2.1).2 (hall q hq).2.2,
    hS.image _ ((hw.gap_isChart hgap hδ hθ).1.continuousOn.mono fun q hq => (hall q hq).1),
    mem_image_of_mem _ hpS, u, hu, (hall _ huS).1, mem_image_of_mem _ huS⟩

/-- A zero of the model inside the cylinder is on the edge of the cut, with the sign of the
level. -/
theorem gap_cap_edge [IsManifold (𝓡 3) ∞ M] (hθ : IsStraightAngle θ) (hψ : Continuous ψ)
    {p : ℂ × ℝ} (hp : p ∈ handleBox) (h1 : ‖p.1‖ < 1) (h0 : handleHeight T p = 0)
    (hle : 0 ≤ Q.cutHeight ψ δ (e (gapMap δ θ m p))) :
    Q.cutHeight ψ δ (e (gapMap δ θ m p)) = 0 ∧
      (0 < Q.cutSign ψ (e (gapMap δ θ m p)) ↔ 0 < p.2) ∧
      Q.cutSign ψ (e (gapMap δ θ m p)) ≠ 0 := by
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have h00 : Q.cutHeight ψ δ (e (gapMap δ θ m p)) = 0 := by
    refine le_antisymm (not_lt.1 fun hgt => ?_) hle
    have hca : ContinuousAt (fun w => Q.cutHeight ψ δ (e (gapMap δ θ m w))) p :=
      (Piece.continuous_cutHeight hψ δ).continuousAt.comp
        ((hw.gap_isChart hgap hδ hθ).1.continuousOn.continuousAt (hbox.mem_nhds hp))
    refine not_isLocalMin hgap.isHandleProfile hp h1 h0 ?_
    filter_upwards [(hbox.inter (isOpen_lt continuous_fst.norm continuous_const)).mem_nhds
      ⟨hp, h1⟩, hca.eventually_const_lt hgt] with w hw' hw''
    exact h0.trans_le ((hw.gap_mem_cap hgap hδ hw'.1 (le_of_lt hw'.2)).1 hw''.le)
  obtain ⟨h2, h3⟩ := hw.gap_cap_sign hgap hδ hp h00
  refine ⟨h00, h2, fun hz => ?_⟩
  have h4 := hgap.isHandleProfile.one_lt 0 (by norm_num)
  rw [handleHeight, h3.1 hz] at h0
  nlinarith [norm_nonneg p.1]

/-- The core loop runs on the axis of the chart of a gap upwards. -/
theorem gap_core [IsManifold (𝓡 3) ∞ M] {x : N} (hθ : IsStraightAngle θ)
    (hch : IsHandleChart ι γ P Q x e τ) (hγ : Continuous γ) (hγP : ∀ s, γ s ∉ ι '' P.side)
    {s : ℝ} (hs : γ s ∈ (e ∘ gapMap δ θ m) '' handleSlab 1) :
    ∃ V ∈ 𝓝 s, ∃ f : ℝ → ℝ, StrictMonoOn f V ∧
      ∀ t ∈ V, f t ∈ Ioo (-1 : ℝ) 1 ∧ γ t = (e ∘ gapMap δ θ m) (0, f t) := by
  obtain ⟨p, hp, hps⟩ := hs
  have hsub : handleSlab 1 ⊆ handleBox :=
    prod_mono_right (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hq := hgap.mapsTo hδ (hsub hp)
  have hq1 : ‖(gapMap δ θ m p).1‖ < 1 := not_le.1 fun hle =>
    hγP s (hps ▸ (hw.spec _ hq).1.2 hle)
  obtain ⟨V, hV, f, hf, hfV⟩ := hch.core s
    ⟨gapMap δ θ m p, ⟨mem_ball_zero_iff.2 (hq1.trans one_lt_two), hgap.middle _ hp.2⟩, hps⟩
  have hopen : IsOpen ((e ∘ gapMap δ θ m) '' handleSlab 1) :=
    isOpen_image_of_domRestrict (hw.gap_isChart hgap hδ hθ).2.1 (isOpen_ball.prod isOpen_Ioo) hsub
  have key : ∀ t ∈ V ∩ γ ⁻¹' ((e ∘ gapMap δ θ m) '' handleSlab 1),
      ∃ σ ∈ Ioo (-1 : ℝ) 1, m σ = f t ∧ γ t = (e ∘ gapMap δ θ m) (0, σ) := by
    rintro t ⟨htV, ⟨z, σ⟩, hzσ, hzt⟩
    obtain ⟨hft, hfe⟩ := hfV t htV
    have he := hw.injOn (hgap.mapsTo hδ (hsub hzσ))
      (show ((0 : ℂ), f t) ∈ wideBox from ⟨mem_ball_self (by norm_num), by linarith [hft.1],
        by linarith [hft.2]⟩) (hzt.trans hfe)
    have hz : z = 0 := (smul_eq_zero.1 (congrArg Prod.fst he)).resolve_left
      (hgap.radius_pos hδ (hsub hzσ).2).ne'
    exact ⟨σ, hzσ.2, congrArg Prod.snd he, hz ▸ hzt.symm⟩
  choose! σ hσ1 hσ2 hσ3 using key
  refine ⟨_, inter_mem hV (hγ.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨p, hp, hps⟩)), σ,
    fun a ha b hb hab => hgap.strictMono.lt_iff_lt.1 ?_, fun t ht => ⟨hσ1 t ht, hσ3 t ht⟩⟩
  rw [hσ2 a ha, hσ2 b hb]
  exact hf ha.1 hb.1 hab

omit hgap in
/-- A point of a box in the cut of the cap is in the cut of the piece or inside the cylinder of a
gap. -/
theorem mem_piece_or_gap {n : ℕ} {mf Tf : Fin n → ℝ → ℝ}
    (hgaps : ∀ i, IsGap δ C τ θ (mf i) (Tf i))
    (hlast : ∀ p ∈ wideBox, δ ≤ levelGauge θ p.2 * cappedHeight τ p →
      levelGauge θ p.2 * (‖p.1‖ ^ 2 - 1) < δ → p.2 ∈ ⋃ i, mf i '' Ioo (-2) 2)
    {p : ℂ × ℝ} (hp : p ∈ wideBox) (hle : 0 ≤ Q.cutHeight ψ δ (e p)) :
    e p ∈ ι '' {y | 0 ≤ P.cutHeight φ δ y} ∨
      ∃ i, ∃ q ∈ handleBox, ‖q.1‖ < 1 ∧ e (gapMap δ θ (mf i) q) = e p := by
  rw [(hw.cut_apply hp).1, sub_nonneg] at hle
  set G := levelGauge θ p.2
  by_cases hin : δ ≤ G * (‖p.1‖ ^ 2 - 1)
  · have h1 : 1 ≤ ‖p.1‖ := by
      by_contra! h1
      have : ‖p.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.1]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (levelGauge_nonneg θ p.2) (sub_nonpos.2 this)]
    obtain ⟨a, ha, hae⟩ := (hw.spec p hp).1.2 h1
    refine .inl ⟨a, show 0 ≤ P.cutHeight φ δ a from ?_, hae⟩
    rw [(hw.point_apply hp ha hae).2.2.2.2.1]
    exact sub_nonneg.2 hin
  obtain ⟨i, σ, hσ, hσp⟩ := mem_iUnion.1 (hlast p hp hle (not_le.1 hin))
  have hR := (hgaps i).radius_pos hδ hσ
  set R := Real.sqrt (1 + δ / levelGauge θ (mf i σ))
  have hR2 : levelGauge θ (mf i σ) * R ^ 2 = levelGauge θ (mf i σ) + δ :=
    (hgaps i).radius_sq hδ hσ
  rw [show levelGauge θ (mf i σ) = G from congrArg (levelGauge θ) hσp] at hR2
  have hz : ‖R⁻¹ • p.1‖ < 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]
    by_contra! hle'
    have : G * R ^ 2 ≤ G * ‖p.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by gcongr) (levelGauge_nonneg _ _)
    nlinarith [not_le.1 hin]
  refine .inr ⟨i, (R⁻¹ • p.1, σ), ⟨mem_ball_zero_iff.2 (hz.trans one_lt_two), hσ⟩, hz,
    congrArg e (Prod.ext ?_ hσp)⟩
  show R • R⁻¹ • p.1 = p.1
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

end IsWideChart

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space M]
  [IsManifold (𝓡 3) ∞ M]

/-- Below some width each child of a straight cap is a filling of a child of the piece, by the same
map and loop. -/
theorem IsStraightCap.exists_children (h : IsStraightCap ι γ P φ Q ψ) :
    ∃ ε₁, Q.IsAdmissibleWidth ψ ε₁ ∧ ∀ δ ∈ Ioc 0 ε₁, ∀ Q', Q.IsChildOfWidth ψ δ Q' →
      ∃ P' : Piece N, P.IsChildOfWidth φ δ P' ∧ IsFilling ι γ P' Q' := by
  classical
  have : Nonempty N := P.isConnected.nonempty.to_type
  obtain ⟨e, τ, θ, C, hC, hch, hconst, hdisj, hcover, hout, hpar⟩ := h.exists_charts
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := h.isFilling.exists_nhds
  have hinj : InjOn ι P.side := (injOn_iff_injective.2 hιo.injective).mono hPU
  have hcont : ContinuousOn ι P.side := hιs.continuousOn.mono hPU
  have := P.finite_filledCircles.to_subtype
  choose r hr hrD using fun D : P.filledCircles => D.2
  have hwide : ∀ x ∈ P.filled, IsWideChart ι P φ Q ψ C (e x) (τ x) (θ x) := fun x hx =>
    ⟨(hch x hx).2.2.1, injOn_iff_injective.2 (hch x hx).2.2.2.1.injective, (hch x hx).2.2.2.2.1,
      h.apply_image, (hch x hx).2.2.2.2.2⟩
  have hrep : ∀ x ∈ P.filled, ∃ D, e x = e (r D) := fun x hx =>
    ⟨⟨_, mem_image_of_mem _ hx⟩, ((hconst _ (hr _) x
      (hrD ⟨_, mem_image_of_mem _ hx⟩ ▸ mem_connectedComponentIn hx)).1)⟩
  have hne : ∀ D D', D ≠ D' → Disjoint (e (r D) '' wideBox) (e (r D') '' wideBox) :=
    fun D D' hDD => hdisj _ (hr D) _ (hr D') fun hm => hDD (Subtype.ext
      (by rw [← hrD D, ← hrD D', connectedComponentIn_eq hm]))
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D, IsSmallWidth (θ (r D)) C δ ∧
      ∃ (n : ℕ) (m T : Fin n → ℝ → ℝ), (∀ i, IsGap δ C (τ (r D)) (θ (r D)) (m i) (T i)) ∧
        Pairwise (Disjoint on fun i => m i '' Ioo (-2) 2) ∧
        (∀ t ∈ Ioo (-2 : ℝ) 2, 0 < levelGauge (θ (r D)) t →
          levelGauge (θ (r D)) t ^ 2 * (C * t) - δ * Real.sin (θ (r D) t) = 0 → ∃ i, m i 0 = t) ∧
        ∀ p ∈ wideBox, δ ≤ levelGauge (θ (r D)) p.2 * cappedHeight (τ (r D)) p →
          levelGauge (θ (r D)) p.2 * (‖p.1‖ ^ 2 - 1) < δ →
            p.2 ∈ ⋃ i, m i '' Ioo (-2) 2 := by
    refine eventually_all.2 fun D => ((hch _ (hr D)).2.1.eventually_isSmallWidth hC).and ?_
    filter_upwards [exists_gapCharts (hch _ (hr D)).2.1 (hch _ (hr D)).1.isHandleProfile hC]
      with δ ⟨n, m, T, hi, hrest⟩
    exact ⟨n, m, T, fun i => ⟨(hi i).1, (hi i).2.1, (hi i).2.2.1, (hi i).2.2.2.1,
      (hi i).2.2.2.2.1, (hi i).2.2.2.2.2⟩, hrest⟩
  obtain ⟨η, hη, hηev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨εP, hεP, hP⟩ := h.isSheet_piece.exists_isAdmissibleWidth hη
  obtain ⟨εQ, hεQ, hQ⟩ := h.isSheet.exists_isAdmissibleWidth hP.1
  refine ⟨εQ, hQ, fun δ hδ Q' hQ' => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδP : P.IsAdmissibleWidth φ δ := hP.mono ⟨hδ0, hδ.2.trans hεQ⟩
  choose hsmall n m T hgap hmd hzero hlast using
    hηev ⟨hδ0, hδ.2.trans (hεQ.trans hεP)⟩
  -- the charts of all gaps
  let E : (Σ D : P.filledCircles, Fin (n D)) → ℂ × ℝ → M :=
    fun j => e (r j.1) ∘ gapMap δ (θ (r j.1)) (m j.1 j.2)
  have hgj := fun j : (Σ D : P.filledCircles, Fin (n D)) => hgap j.1 j.2
  have hwj := fun j : (Σ D : P.filledCircles, Fin (n D)) => hwide _ (hr j.1)
  have hEd : ∀ j k, ∀ p ∈ handleBox, ∀ q ∈ handleBox, E j p = E k q → j = k ∧ p = q := by
    rintro ⟨D, i⟩ ⟨D', i'⟩ p hp q hq he
    obtain rfl : D = D' := by_contra fun hDD => disjoint_left.1 (hne D D' hDD)
      (mem_image_of_mem _ ((hgap D i).mapsTo hδ0 hp)) ⟨_, (hgap D' i').mapsTo hδ0 hq, he.symm⟩
    have he' := (hwide _ (hr D)).injOn ((hgap D i).mapsTo hδ0 hp) ((hgap D i').mapsTo hδ0 hq) he
    obtain rfl : i = i' := by_contra fun hii => disjoint_left.1 (hmd D hii)
      (mem_image_of_mem _ hp.2) ⟨q.2, hq.2, (congrArg Prod.snd he').symm⟩
    exact ⟨rfl, (hgap D i).injOn hδ0 hp hq he'⟩
  have hEchart := fun j => (hwj j).gap_isChart (hgj j) hδ0 (hch _ (hr j.1)).2.1
  have hEc : ∀ j, ContinuousOn (E j) handleBox := fun j => (hEchart j).1.continuousOn
  have hbox : ∀ {p : ℂ × ℝ}, ‖p.1‖ ≤ 1 → p.2 ∈ Ioo (-2 : ℝ) 2 → p ∈ handleBox :=
    fun h1 h2 => ⟨mem_ball_zero_iff.2 (h1.trans_lt one_lt_two), h2⟩
  have h1box : ((1 : ℂ), (0 : ℝ)) ∈ handleBox := hbox norm_one.le (by norm_num)
  -- the cuts
  set X := {y | 0 ≤ P.cutHeight φ δ y}
  set XQ := {y | 0 ≤ Q.cutHeight ψ δ y}
  have hXs : X ⊆ P.side := fun y hy =>
    show 0 ≤ P.height y from (P.cutHeight_nonneg_subset hδ0 hy).1.le
  have hXsub : MapsTo ι X XQ := fun a ha => by
    by_cases hb : ∀ x ∈ P.filled, ι a ∉ e x '' wideBox
    · show 0 ≤ Q.cutHeight ψ δ (ι a)
      rw [Piece.cutHeight, Piece.cutGauge, h.apply_image a (hXs ha), (hout a (hXs ha) hb).1]
      exact ha
    push Not at hb
    obtain ⟨x, hx, p, hp, hpa⟩ := hb
    show 0 ≤ Q.cutHeight ψ δ (ι a)
    have ha' : 0 ≤ P.cutHeight φ δ a := ha
    rw [((hwide x hx).point_apply hp (hXs ha) hpa.symm).2.2.2.2.1] at ha'
    rw [← hpa, ((hwide x hx).cut_apply hp).1]
    exact ha'.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (sub_one_le_cappedHeight (hch x hx).1.isHandleProfile hp.2) (levelGauge_nonneg _ _)) _)
  have hcoverQ : ∀ y ∈ XQ, y ∈ ι '' X ∨
      ∃ j, ∃ p ∈ handleBox, ‖p.1‖ < 1 ∧ E j p = y := by
    intro y hy
    have hyQ : y ∈ Q.side :=
      show 0 ≤ Q.height y from (Q.cutHeight_nonneg_subset hδ0 hy).1.le
    by_cases hb : ∀ x ∈ P.filled, y ∉ e x '' wideBox
    · obtain ⟨a, ha, rfl⟩ : y ∈ ι '' P.side := by
        by_contra hn
        obtain ⟨x, hx, hyx⟩ := hcover y ⟨hyQ, hn⟩
        exact hb x hx hyx
      refine .inl ⟨a, ?_, rfl⟩
      have hy' : 0 ≤ Q.cutHeight ψ δ (ι a) := hy
      rw [Piece.cutHeight, Piece.cutGauge, h.apply_image a ha, (hout a ha hb).1] at hy'
      exact hy'
    push Not at hb
    obtain ⟨x, hx, hyx⟩ := hb
    obtain ⟨D, hD⟩ := hrep x hx
    rw [hD] at hyx
    obtain ⟨p, hp, rfl⟩ := hyx
    rcases (hwide _ (hr D)).mem_piece_or_gap hδ0 (hgap D) (hlast D) hp hy with
      h1 | ⟨i, q, hq, hq1, he⟩
    exacts [.inl h1, .inr ⟨⟨D, i⟩, q, hq, hq1, he⟩]
  -- the cylinder of a gap outside lies in one component
  set g := invFunOn ι P.side
  have hgl : ∀ a ∈ P.side, g (ι a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hgc : ContinuousOn g (ι '' P.side) := continuousOn_invFunOn P.isCompact_side hcont hinj
  have hgX : ∀ j, ∀ p ∈ handleBox, 1 ≤ ‖p.1‖ → g (E j p) ∈ X ∧ ι (g (E j p)) = E j p :=
    fun j p hp h1 => by
      obtain ⟨a, ha, hae⟩ := ((hwj j).gap_mem_piece (φ := φ) (hgj j) hδ0 hp).2 h1
      rw [show E j p = ι a from hae.symm, hgl a (hXs ha)]
      exact ⟨ha, rfl⟩
  set pt := fun j => g (E j (1, 0))
  have hann : ∀ j, ∀ p ∈ handleBox, 1 ≤ ‖p.1‖ →
      g (E j p) ∈ connectedComponentIn X (pt j) := fun j p hp h1 => by
    refine ((isPreconnected_shell.image _ (hgc.comp ((hEc j).mono inter_subset_left)
      fun q hq => ?_)).subset_connectedComponentIn (F := X)
        ⟨(1, 0), ⟨h1box, show (1 : ℝ) ≤ ‖(1 : ℂ)‖ from norm_one.ge⟩, rfl⟩
        (image_subset_iff.2 fun q hq => (hgX j q hq.1 hq.2).1)) (mem_image_of_mem _ ⟨hp, h1⟩)
    obtain ⟨hX, he⟩ := hgX j q hq.1 hq.2
    exact ⟨_, hXs hX, he⟩
  -- the children
  have hQc := hQ'
  obtain ⟨-, ⟨x₀, hx₀, hQs⟩, -, hQsign, hQfilled⟩ := hQ'
  obtain ⟨y₀, hy₀, hy₀Q⟩ : ∃ y₀ ∈ X, ι y₀ ∈ Q'.side := by
    rcases hcoverQ x₀ hx₀ with ⟨a, ha, rfl⟩ | ⟨j, p, hp, h1, rfl⟩
    · exact ⟨a, ha, hQs ▸ mem_connectedComponentIn hx₀⟩
    · obtain ⟨S, hSX, hS, hpS, u, hu, hub, huS⟩ := (hwj j).exists_segment (hgj j) hδ0
        (hch _ (hr j.1)).2.1 hp h1.le (((hwj j).gap_mem_cap (hgj j) hδ0 hp h1.le).1 hx₀)
      obtain ⟨hX, he⟩ := hgX j (u, p.2) hub hu.ge
      exact ⟨_, hX, hQs ▸ he.symm ▸ hS.subset_connectedComponentIn hpS hSX huS⟩
  obtain ⟨P', hc, hside⟩ := h.isSheet_piece.exists_isChildOfWidth hδP hy₀
  refine ⟨P', hc, ?_⟩
  have hAX : P'.side ⊆ X := hc.cutHeight_nonneg
  have hAP : P'.side ⊆ P.side := hAX.trans hXs
  have hAQ : ι '' P'.side ⊆ Q'.side := by
    rw [hQs, hside, connectedComponentIn_eq (hQs.le hy₀Q)]
    exact (isPreconnected_connectedComponentIn.image ι
      (hcont.mono ((connectedComponentIn_subset _ _).trans hXs))).subset_connectedComponentIn
      (mem_image_of_mem ι (mem_connectedComponentIn hy₀))
      (image_subset_iff.2 fun a ha => hXsub (connectedComponentIn_subset _ _ ha))
  let Att : (Σ D : P.filledCircles, Fin (n D)) → Prop := fun j => pt j ∈ P'.side
  have hatt : ∀ j, ∀ p ∈ handleBox, 1 ≤ ‖p.1‖ → (g (E j p) ∈ P'.side ↔ Att j) := by
    intro j p hp h1
    have hc1 := connectedComponentIn_eq (hann j p hp h1)
    have hpt : pt j ∈ X := (hgX j _ h1box norm_one.ge).1
    simp only [Att, hside]
    constructor <;> intro hm
    · rw [connectedComponentIn_eq hm, ← hc1]
      exact mem_connectedComponentIn hpt
    · rw [connectedComponentIn_eq hm]
      exact hann j p hp h1
  have hEside : ∀ j, ∀ p ∈ handleBox, E j p ∈ ι '' P'.side ↔ Att j ∧ 1 ≤ ‖p.1‖ := by
    intro j p hp
    constructor
    · rintro ⟨a, ha, hae⟩
      have h1 := ((hwj j).gap_mem_piece (φ := φ) (hgj j) hδ0 hp).1 ⟨a, hAX ha, hae⟩
      refine ⟨(hatt j p hp h1).1 ?_, h1⟩
      rw [← hae, hgl a (hAP ha)]
      exact ha
    · rintro ⟨hA, h1⟩
      exact ⟨_, (hatt j p hp h1).2 hA, (hgX j p hp h1).2⟩
  -- the child of the cap is its piece with the handles of its gaps
  choose za hza zb hzb hzab using fun j => (hgj j).isHandleProfile.exists_ends
  let Z : (Σ D : P.filledCircles, Fin (n D)) → Set (ℂ × ℝ) := fun j =>
    closedBall 0 1 ×ˢ Icc (za j) (zb j) ∩ handleHeight (T j.1 j.2) ⁻¹' Ici 0
  have hZbox : ∀ j, closedBall 0 1 ×ˢ Icc (za j) (zb j) ⊆ handleBox := fun j => prod_mono
    (closedBall_subset_ball one_lt_two) (Icc_subset_Ioo (hza j).1 (hzb j).2)
  have hZi : ∀ j, IsCompact (E j '' Z j) := fun j => by
    refine IsCompact.image_of_continuousOn ?_ ((hEc j).mono (inter_subset_left.trans (hZbox j)))
    refine ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_closedBall.prod isClosed_Icc)
        isClosed_Ici) inter_subset_left
    refine (((continuous_fst.norm.pow 2).sub continuous_const).continuousOn).add
      ((hgj j).isHandleProfile.contDiffOn.continuousOn.comp continuousOn_snd fun q hq => ?_)
    exact (hZbox j hq).2
  have hZmem : ∀ j, ∀ p ∈ handleBox, ‖p.1‖ < 1 → 0 ≤ handleHeight (T j.1 j.2) p → p ∈ Z j := by
    intro j p hp h1 h0
    have hT : T j.1 j.2 p.2 ≠ 0 := fun hT => by
      rw [handleHeight, hT] at h0
      nlinarith [norm_nonneg p.1]
    refine ⟨⟨mem_closedBall_zero_iff.2 h1.le, ?_, ?_⟩, h0⟩
    · by_contra! hlt
      exact hT ((hzab j p.2 hp.2).2 (.inl hlt.le))
    · by_contra! hlt
      exact hT ((hzab j p.2 hp.2).2 (.inr hlt.le))
  obtain ⟨O, hO, hOA⟩ : ∃ O : Set N, IsOpen O ∧ X ∩ O = P'.side := by
    have hh := (hδP.2 δ ⟨hδ0, le_rfl⟩).1
    have := hh.locallyPathConnectedSpace
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨y₀, hy₀⟩ : X)))
    refine ⟨O, hO, ?_⟩
    rw [hside, connectedComponentIn_eq_image hy₀, ← hOc, Subtype.image_preimage_coe]
  have hXc : IsCompact X := (hδP.2 δ ⟨hδ0, le_rfl⟩).1.isCompact
  have hsplit : Q'.side ⊆ ι '' P'.side ∪ ⋃ j ∈ {j | Att j}, E j '' Z j := by
    set u := ι '' P'.side ∪ ⋃ j ∈ {j | Att j}, E j '' Z j
    set v := ι '' (X \ O) ∪ ⋃ j ∈ {j | ¬ Att j}, E j '' Z j
    have hu : IsClosed u := ((P'.isCompact_side.image_of_continuousOn
      (hcont.mono hAP)).isClosed).union ((toFinite _).isClosed_biUnion fun j _ => (hZi j).isClosed)
    have hv : IsClosed v := (((hXc.diff hO).image_of_continuousOn
      (hcont.mono (sdiff_subset.trans hXs))).isClosed).union
        ((toFinite _).isClosed_biUnion fun j _ => (hZi j).isClosed)
    have hQsub : Q'.side ⊆ u ∪ v := by
      intro y hy
      have hyX : y ∈ XQ := connectedComponentIn_subset _ _ (hQs ▸ hy)
      rcases hcoverQ y hyX with ⟨a, ha, rfl⟩ | ⟨j, p, hp, h1, rfl⟩
      · by_cases haO : a ∈ O
        · exact .inl (.inl (mem_image_of_mem ι (hOA.le ⟨ha, haO⟩)))
        · exact .inr (.inl (mem_image_of_mem ι ⟨ha, haO⟩))
      · have hz := mem_image_of_mem (E j)
          (hZmem j p hp h1 (((hwj j).gap_mem_cap (hgj j) hδ0 hp h1.le).1 hyX))
        by_cases hA : Att j
        · exact .inl (.inr (mem_biUnion hA hz))
        · exact .inr (.inr (mem_biUnion hA hz))
    intro y hy
    by_contra hyu
    obtain ⟨w, -, hwu, hwv⟩ := isPreconnected_closed_iff.1 Q'.isConnected.isPreconnected u v hu hv
      hQsub ⟨ι y₀, hy₀Q, .inl (mem_image_of_mem ι (hside ▸ mem_connectedComponentIn hy₀))⟩
      ⟨y, hy, (hQsub hy).resolve_left hyu⟩
    rcases hwu with ⟨a, ha, rfl⟩ | hwu
    · rcases hwv with ⟨b, hb, hba⟩ | hwv
      · exact hb.2 ((hinj (hXs hb.1) (hAP ha) hba ▸ hOA.ge ha).2)
      · obtain ⟨j, hj, p, hp, hpa⟩ := mem_iUnion₂.1 hwv
        exact hj ((hEside j p (hZbox j hp.1)).1 ⟨a, ha, hpa.symm⟩).1
    · obtain ⟨j, hj, p, hp, rfl⟩ := mem_iUnion₂.1 hwu
      rcases hwv with ⟨b, hb, hba⟩ | hwv
      · have h1 := ((hwj j).gap_mem_piece (φ := φ) (hgj j) hδ0 (hZbox j hp.1)).1 ⟨b, hb.1, hba⟩
        obtain ⟨a, ha, hae⟩ := (hEside j p (hZbox j hp.1)).2 ⟨hj, h1⟩
        exact hb.2 ((hinj (hAP ha) (hXs hb.1) (hae.trans hba.symm) ▸ hOA.ge ha).2)
      · obtain ⟨k, hk, q, hq, hqp⟩ := mem_iUnion₂.1 hwv
        exact hk ((hEd k j q (hZbox k hq.1) p (hZbox j hp.1) hqp).1 ▸ hj)
  have hQedge : ∀ y ∈ Q'.edge, Q.cutHeight ψ δ y = 0 := fun y hy => (hQc.edge_eq.le hy).2
  -- the filled sutures
  let circle : (Σ D : P.filledCircles, Fin (n D)) → Set N := fun j =>
    g '' (E j '' (sphere 0 1 ×ˢ {0}))
  have hcirc : ∀ j, IsPreconnected (circle j) ∧ IsCompact (circle j) ∧
      ι '' circle j = E j '' (sphere 0 1 ×ˢ {0}) := fun j => by
    have hS : sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) ⊆ handleBox := fun p hp =>
      hbox (mem_sphere_zero_iff_norm.1 hp.1).le (by rw [hp.2]; norm_num)
    have hside' : E j '' (sphere 0 1 ×ˢ {0}) ⊆ ι '' P.side := image_subset_iff.2 fun p hp => by
      obtain ⟨hX, he⟩ := hgX j p (hS hp) (mem_sphere_zero_iff_norm.1 hp.1).ge
      exact ⟨_, hXs hX, he⟩
    refine ⟨((((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
      zero_le_one).isPreconnected.prod isPreconnected_singleton).image _ ((hEc j).mono hS)).image
      _ (hgc.mono hside')), ((((isCompact_sphere _ _).prod isCompact_singleton
        ).image_of_continuousOn ((hEc j).mono hS)).image_of_continuousOn (hgc.mono hside')), ?_⟩
    rw [image_image]
    exact (image_congr fun y hy => invFunOn_eq (hside' hy)).trans (image_id _)
  have hfilled : ∀ y, y ∈ P'.filled ↔ ∃ j, Att j ∧ y ∈ circle j := by
    intro y
    constructor
    · intro hy
      obtain ⟨hy0, hys⟩ := P'.filled_subset hy
      obtain ⟨hyh, hyc⟩ : P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0 :=
        ⟨(hc.edge_eq.le hy0).2, ((hc.2.2.2.1 y hy0).2).1 hys⟩
      have hyA : y ∈ P'.side := (show P'.height y = 0 from hy0).ge
      have hyF : y ∈ P.sutureFilm φ δ :=
        ⟨by rw [sub_eq_zero.1 hyh]; exact ⟨hδ0, le_rfl⟩, hyc⟩
      obtain ⟨z, hz, hzf⟩ := (hc.2.2.2.2 y ⟨hy0, hys⟩).1 hy
      obtain ⟨D, hzb, hzU⟩ : ∃ D, ι z ∈ e (r D) '' wideBox ∧ z ∈ U := by
        rcases hzf with hzf | hzf
        · obtain ⟨D, hD⟩ := hrep z hzf
          obtain ⟨p, hp, hpz⟩ := (hch z hzf).1.circle.ge
            (mem_image_of_mem ι (mem_connectedComponentIn hzf))
          refine ⟨D, ⟨p, ⟨mem_ball_zero_iff.2 ?_, by rw [hp.2]; norm_num⟩, hD ▸ hpz⟩,
            hPU (show 0 ≤ P.height z from (P.filled_subset hzf).1.ge)⟩
          rw [mem_sphere_zero_iff_norm.1 hp.1]; norm_num
        · obtain ⟨x, hx, hxz⟩ := (hpar z hzf.1).1 hzf
          obtain ⟨D, hD⟩ := hrep x hx
          exact ⟨D, hD ▸ hxz, hPU (show 0 ≤ P.height z from hzf.1.1.ge)⟩
      obtain ⟨p, hp, hpy⟩ := (hwide _ (hr D)).mem_image_of_mem_closure (hsmall D) hU hPU
        hιs.continuousOn
        (range_domRestrict (e (r D)) wideBox ▸ (hch _ (hr D)).2.2.2.1.isOpen_range) hyF hz hzU hzb
      · obtain ⟨-, hh, -, -, h4, h5⟩ :=
          (hwide _ (hr D)).point_apply (δ := δ) hp (hAP hyA) hpy.symm
        rw [h4] at hyh
        rw [h5] at hyc
        have hG : 0 < levelGauge (θ (r D)) p.2 := by
          refine lt_of_le_of_ne (levelGauge_nonneg _ _) fun h0 => hδ0.ne' ?_
          rw [← h0] at hyh
          linarith
        obtain ⟨i, hi⟩ := hzero D p.2 hp.2 hG
          (by linear_combination levelGauge (θ (r D)) p.2 * hyc + Real.sin (θ (r D) p.2) * hyh)
        have hR := (hgap D i).radius_pos hδ0 (s := 0) (by norm_num)
        set R := Real.sqrt (1 + δ / levelGauge (θ (r D)) (m D i 0))
        have hn : ‖R⁻¹ • p.1‖ = 1 := by
          have hR2 : levelGauge (θ (r D)) (m D i 0) * R ^ 2 =
              levelGauge (θ (r D)) (m D i 0) + δ := (hgap D i).radius_sq hδ0 (by norm_num)
          rw [congrArg (levelGauge _) hi] at hR2
          have hpR : ‖p.1‖ ^ 2 = R ^ 2 := mul_left_cancel₀ hG.ne' (by linarith)
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
            (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hpR, inv_mul_cancel₀ hR.ne']
        have hb : (R⁻¹ • p.1, (0 : ℝ)) ∈ handleBox := hbox hn.le (by norm_num)
        have hE : E ⟨D, i⟩ (R⁻¹ • p.1, 0) = ι y := by
          rw [← hpy]
          refine congrArg (e (r D)) (Prod.ext ?_ hi)
          show R • R⁻¹ • p.1 = p.1
          rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        exact ⟨⟨D, i⟩, ((hEside _ _ hb).1 ⟨y, hyA, hE.symm⟩).1, ι y,
          ⟨(R⁻¹ • p.1, 0), ⟨mem_sphere_zero_iff_norm.2 hn, rfl⟩, hE⟩, hgl y (hAP hyA)⟩
    · rintro ⟨j, hj, _, ⟨⟨u, s⟩, ⟨hu, rfl : s = 0⟩, rfl⟩, rfl⟩
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      have hb : (u, (0 : ℝ)) ∈ handleBox := hbox hu1.le (by norm_num)
      obtain ⟨hX, he⟩ := hgX j _ hb hu1.ge
      set y := g (E j (u, 0))
      have hyA : y ∈ P'.side := (hatt j _ hb hu1.ge).2 hj
      obtain ⟨h1, h2⟩ := (hwj j).gap_point (hgj j) hδ0 hb (hXs hX) he
      have hy0 : P.cutHeight φ δ y = 0 := by rw [h1, hu1]; ring
      have hys : P.cutSign φ y = 0 := by
        have h3 := h2 hy0
        rw [((hgj j).spec 0 (by norm_num)).2.2.2.1.2 rfl, mul_eq_zero] at h3
        exact h3.resolve_left ((hgj j).gauge_pos hδ0 (by norm_num)).ne'
      refine (hc.2.2.2.2 y (hc.sutures_eq.ge ⟨hc.edge_eq.ge ⟨hyA, hy0⟩, hys⟩)).2 ?_
      exact (hwj j).exists_filled (hch _ (hr j.1)).2.1 hδ0 (hsmall j.1) (hgj j) hC hinj hcont
        (hch _ (hr j.1)).1.circle (fun z hz hzb => (hpar z hz).2 ⟨_, hr j.1, hzb⟩) hu1 (hXs hX) he
  have hdisjc : ∀ j k y, y ∈ circle j → y ∈ circle k → j = k := by
    intro j k y hj hk
    obtain ⟨p, hp, hpy⟩ := (hcirc j).2.2.le (mem_image_of_mem ι hj)
    obtain ⟨q, hq, hqy⟩ := (hcirc k).2.2.le (mem_image_of_mem ι hk)
    exact (hEd j k p (hbox (mem_sphere_zero_iff_norm.1 hp.1).le (by rw [hp.2]; norm_num))
      q (hbox (mem_sphere_zero_iff_norm.1 hq.1).le (by rw [hq.2]; norm_num))
      (hpy.trans hqy.symm)).1
  have hcomp : ∀ j, Att j → ∀ y ∈ circle j, connectedComponentIn P'.filled y = circle j := by
    intro j hj y hy
    rw [show P'.filled = ⋃ k : {k // Att k}, circle k.1 from Set.ext fun z =>
      (hfilled z).trans (by simp only [mem_iUnion, Subtype.exists, exists_prop])]
    exact Floer.Heegaard.connectedComponentIn_iUnion_eq (P := fun k : {k // Att k} => circle k.1)
      (fun k => (hcirc k).2.1.isClosed) (fun k => (hcirc k).1) (fun k l hkl => disjoint_left.2
        fun z hzk hzl => hkl (Subtype.ext (hdisjc _ _ z hzk hzl))) (i := ⟨j, hj⟩) hy
  let e' : N → ℂ × ℝ → M := fun y => if hy : ∃ j, Att j ∧ y ∈ circle j then E hy.choose else
    fun _ => ι y
  let τ' : N → ℝ → ℝ := fun y => if hy : ∃ j, Att j ∧ y ∈ circle j then
    T hy.choose.1 hy.choose.2 else 0
  have he' : ∀ j, Att j → ∀ y ∈ circle j, e' y = E j ∧ τ' y = T j.1 j.2 := by
    intro j hj y hy
    have hex : ∃ j, Att j ∧ y ∈ circle j := ⟨j, hj, hy⟩
    obtain rfl := hdisjc _ _ y hex.choose_spec.2 hy
    exact ⟨dif_pos hex, dif_pos hex⟩
  have hmemQ : ∀ j, Att j → ∀ p ∈ handleBox,
      (E j p ∈ Q'.side ↔ 0 ≤ handleHeight (T j.1 j.2) p) := by
    intro j hj p hp
    rcases le_or_gt 1 ‖p.1‖ with h1 | h1
    · refine iff_of_true (hAQ ((hEside j p hp).2 ⟨hj, h1⟩)) ?_
      rw [handleHeight]
      nlinarith [(hgj j).isHandleProfile.nonneg _ hp.2]
    constructor
    · intro hm
      exact ((hwj j).gap_mem_cap (hgj j) hδ0 hp h1.le).1
        (connectedComponentIn_subset XQ x₀ (hQs.le hm) : _ ∈ XQ)
    · intro h0
      obtain ⟨S, hSX, hS, hpS, u, hu, hub, huS⟩ := (hwj j).exists_segment (hgj j) hδ0
        (hch _ (hr j.1)).2.1 hp h1.le h0
      have hm : E j (u, p.2) ∈ connectedComponentIn XQ x₀ :=
        hQs ▸ hAQ ((hEside j _ hub).2 ⟨hj, hu.ge⟩)
      rw [hQs, connectedComponentIn_eq hm]
      exact hS.subset_connectedComponentIn huS hSX hpS
  refine ⟨?_, h.isFilling.continuous_core, h.isFilling.periodic_core,
    fun s hs => h.isFilling.core_notMem s (image_mono hAP hs),
    ⟨U, hU, hAP.trans hPU, hιo, hιs, hιd⟩, hAQ, ⟨e', τ', fun y hy => ?_, fun y hy z hz => ?_,
      fun y hy z hz hnz => ?_, fun y hy => ?_⟩, fun a ha haQ => ?_⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨z, -, hz⟩ := (hQfilled y (Q'.filled_subset hy)).1 hy
    rcases hz with hz | ⟨-, c, -, -, -, -, hc1, -⟩
    · exact h.isFilling.filled.le hz
    · exact h.isFilling.filled.le (hc1 1)
  · obtain ⟨j, hj, hyj⟩ := (hfilled y).1 hy
    rw [(he' j hj y hyj).1, (he' j hj y hyj).2]
    obtain ⟨hs, ho, hb⟩ := hEchart j
    refine ⟨hs, ho, hb, by rw [hcomp j hj y hyj, (hcirc j).2.2],
      fun p hp => by simpa [hj] using hEside j p hp, fun p hp a ha hae => ?_, fun t ht => ?_,
      fun s hs' => ?_, (hgj j).isHandleProfile, hmemQ j hj, fun p hp h1 h0 => ?_⟩
    · have ha' := hc.edge_eq.le ha
      obtain ⟨h2, h3⟩ := (hwj j).gap_point (hgj j) hδ0 hp (hAP ha'.1) hae
      obtain ⟨-, -, hpos, hzero', -⟩ := (hgj j).spec p.2 hp.2
      rw [← h3 ha'.2] at hpos hzero'
      have hg := (hgj j).gauge_pos hδ0 hp.2
      exact ⟨(hc.2.2.2.1 a ha).1.trans ((mul_pos_iff_of_pos_left hg).symm.trans hpos),
        (hc.2.2.2.1 a ha).2.trans ((mul_eq_zero_iff_left hg.ne').symm.trans hzero')⟩
    · have : E j (0, t) = e (r j.1) (0, m j.1 j.2 t) := by simp [E, gapMap]
      rw [this]
      exact (hch _ (hr j.1)).1.axis _ ((hgj j).middle t ht)
    · exact (hwj j).gap_core (hgj j) hδ0 (hch _ (hr j.1)).2.1 (hch _ (hr j.1)).1
        h.isFilling.continuous_core h.isFilling.core_notMem hs'
    · have hm : E j p ∈ Q'.side := (hmemQ j hj p hp).2 h0.ge
      have hm' : 0 ≤ Q.cutHeight ψ δ (E j p) := connectedComponentIn_subset XQ x₀ (hQs.le hm)
      obtain ⟨h00, hs1, hs2⟩ := (hwj j).gap_cap_edge (hgj j) hδ0 (hch _ (hr j.1)).2.1
        h.isSheet.contMDiff.continuous hp h1 h0 hm'
      have hme : E j p ∈ Q'.edge := hQc.edge_eq.ge ⟨hm, h00⟩
      exact ⟨(hQsign _ hme).1.trans hs1, fun hz => hs2 ((hQsign _ hme).2.1 hz)⟩
  · obtain ⟨j, hj, hyj⟩ := (hfilled y).1 hy
    rw [hcomp j hj y hyj] at hz
    exact ⟨(he' j hj z hz).1.trans (he' j hj y hyj).1.symm,
      (he' j hj z hz).2.trans (he' j hj y hyj).2.symm⟩
  · obtain ⟨j, hj, hyj⟩ := (hfilled y).1 hy
    obtain ⟨k, hk, hzk⟩ := (hfilled z).1 hz
    rw [(he' j hj y hyj).1, (he' k hk z hzk).1]
    rw [hcomp j hj y hyj] at hnz
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact hnz ((hEd k j q hq p hp hqp).1 ▸ hzk)
  · rcases hsplit hy.1 with hy' | hy'
    · exact absurd hy' hy.2
    obtain ⟨j, hj, p, hp, rfl⟩ := mem_iUnion₂.1 hy'
    have hb : ((1 : ℂ), (0 : ℝ)) ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := ⟨by simp, rfl⟩
    have hpt : pt j ∈ circle j := mem_image_of_mem _ (mem_image_of_mem _ hb)
    refine ⟨_, (hfilled _).2 ⟨j, hj, hpt⟩, p, hZbox j hp.1, ?_⟩
    rw [(he' j hj _ hpt).1]
  · have ha' := hc.edge_eq.le ha
    have haP : a ∈ P.side := hAP ha'.1
    have hQ0 := hQedge _ haQ
    suffices heq : Q.cutSign ψ (ι a) = P.cutSign φ a by
      rw [(hc.2.2.2.1 a ha).1, (hc.2.2.2.1 a ha).2, (hQsign _ haQ).1, (hQsign _ haQ).2, heq]
      exact ⟨Iff.rfl, Iff.rfl⟩
    by_cases hb : ∀ x ∈ P.filled, ι a ∉ e x '' wideBox
    · obtain ⟨h1, h2⟩ := hout a haP hb
      rw [Piece.cutSign, Piece.cutSign, Piece.cutGauge, Piece.cutGauge, h.apply_image a haP, h1, h2]
    push Not at hb
    obtain ⟨x, hx, p, hp, hpa⟩ := hb
    obtain ⟨-, -, -, -, h4, h5⟩ := (hwide x hx).point_apply (δ := δ) hp haP hpa.symm
    obtain ⟨h6, h7⟩ := (hwide x hx).cut_apply (δ := δ) hp
    have hP0 : P.cutHeight φ δ a = 0 := ha'.2
    rw [h4] at hP0
    rw [← hpa, h6] at hQ0
    rw [h5, ← hpa, h7]
    have hG : levelGauge (θ x) p.2 ≠ 0 := fun h0 => by rw [h0] at hP0; linarith
    rw [mul_left_cancel₀ hG (show levelGauge (θ x) p.2 * cappedHeight (τ x) p =
      levelGauge (θ x) p.2 * (‖p.1‖ ^ 2 - 1) by linarith)]

end Canon.Sutured

end
