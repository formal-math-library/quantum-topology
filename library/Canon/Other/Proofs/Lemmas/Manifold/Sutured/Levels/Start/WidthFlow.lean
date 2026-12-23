import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# A flow across the sheet

Away from the edge the height of the rounded cut is the square of a signed width less `ε`. A flow
of the manifold moves this width at unit speed near the sheet, so it projects the collar of the
sheet to either copy of the sheet on the cut.

## Main definitions

* `Canon.Sutured.WidthFlow`

## Main results

* `Canon.Sutured.Piece.IsSheet.nonempty_widthFlow`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A positive function that is the identity above `a`. -/
def clipBelow (a t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a / 2) / (a / 2)) * t +
    (1 - Real.smoothTransition ((t - a / 2) / (a / 2)))

theorem contDiff_clipBelow (a : ℝ) : ContDiff ℝ ∞ (clipBelow a) :=
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a / 2) / (a / 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  (h.mul contDiff_id).add (contDiff_const.sub h)

theorem clipBelow_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < clipBelow a t := by
  rw [clipBelow]
  set s := Real.smoothTransition ((t - a / 2) / (a / 2)) with hs
  rcases le_or_gt t (a / 2) with h | h
  · rw [show s = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    norm_num
  · have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have h1 : s ≤ 1 := Real.smoothTransition.le_one _
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg h0 (show 0 ≤ t by linarith)]
    · rw [h1]
      linarith

theorem clipBelow_of_le {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : clipBelow a t = t := by
  rw [clipBelow, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [one_le_div (by linarith)]
    linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Continuous signed widths of the cut and a flow across the sheet that moves them at unit
speed, for heights from `c / 2` and widths up to `bound`. -/
structure WidthFlow (P : Piece N) (φ : N → ℂ) (c : ℝ) where
  /-- The signed width. -/
  width : N → ℝ
  continuous_width : Continuous width
  sq_width : ∀ x, c / 4 ≤ P.height x → 0 ≤ (φ x).re →
    width x ^ 2 = Piece.cutGauge φ x * P.height x
  /-- The flow. -/
  flow : ℝ → N → N
  continuous_flow : Continuous (uncurry flow)
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ s t x, flow (s + t) x = flow s (flow t x)
  /-- The range of the widths. -/
  bound : ℝ
  bound_pos : 0 < bound
  flow_spec : ∀ x, c / 2 ≤ P.height x → 0 ≤ (φ x).re → |width x| ≤ bound →
    ∀ t, |t| ≤ 2 * bound → width (flow t x) = width x + t ∧
      |P.height (flow t x) - P.height x| < c / 8 ∧ 0 < (φ (flow t x)).re

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A sheet has a flow across it. -/
theorem Piece.IsSheet.nonempty_widthFlow [CompactSpace N] {P : Piece N} {φ : N → ℂ}
    (hφ : P.IsSheet φ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : Nonempty (WidthFlow P φ c) := by
  have hh := P.isCompactSide.contMDiff
  have hu := hφ.contMDiff_im
  have hre : Continuous fun y => (φ y).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  set a := c / 4 with ha_def
  have ha : 0 < a := by positivity
  set q : N → ℝ := fun x => √(2 * clipBelow a (P.height x) / clipBelow a (1 + (φ x).re))
  have hqpos : ∀ x, 0 < q x := fun x => Real.sqrt_pos.2 <|
    div_pos (mul_pos two_pos (clipBelow_pos ha _)) (clipBelow_pos ha _)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := fun x =>
    ((Real.contDiffAt_sqrt (ne_of_gt (div_pos (mul_pos two_pos (clipBelow_pos ha _))
      (clipBelow_pos ha _)))).contMDiffAt).comp x
      ((((contDiff_const.mul (contDiff_clipBelow a)).contMDiff.comp hh) x).div₀
        (((contDiff_clipBelow a).contMDiff.comp
          (contMDiff_const.add (Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff))) x)
        (clipBelow_pos ha _).ne')
  set w : N → ℝ := fun x => (φ x).im * q x with hw_def
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := hu.mul hq
  have hsq : ∀ x, c / 4 ≤ P.height x → 0 ≤ (φ x).re →
      w x ^ 2 = Piece.cutGauge φ x * P.height x := by
    intro x hx hr
    have hn := hφ.norm_eq_one x (ha.le.trans hx)
    have h2 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    rw [hw_def, mul_pow, Piece.cutGauge, normSq_sub_one_eq hn]
    simp only [q]
    rw [clipBelow_of_le ha hx, clipBelow_of_le ha (show a ≤ 1 + (φ x).re by linarith),
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      mul_div_assoc', div_eq_iff (by linarith : 1 + (φ x).re ≠ 0)]
    linear_combination 2 * P.height x * h2
  -- on the sheet the width is regular
  have hwd : ∀ x, φ x = 1 → ∀ v,
      mvfderiv (𝓡 3) w x v = q x * mvfderiv (𝓡 3) (fun y => (φ y).im) x v := fun x h1 v => by
    have h := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((hq x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have hi : (φ x).im = 0 := by rw [h1, Complex.one_im]
    show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = _
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x = _ from h.mfderiv]
    show (φ x).im * mvfderiv (𝓡 3) q x v + q x * _ = _
    rw [hi, zero_mul, zero_add]
    rfl
  set C : Set N := {x | c / 2 ≤ P.height x ∧ φ x = 1}
  have hC : IsCompact C := ((isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)).isCompact
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y v = (1 : ℝ)}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y v hv u hu' s t _ _ hst => by
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w y (s • v + t • u) = (1 : ℝ)
    rw [map_add, map_smul, map_smul, show _ = _ from hv, show _ = _ from hu']
    exact (add_smul s t (1 : ℝ)).symm.trans (by rw [hst, one_smul])
  obtain ⟨G, X, V, hG, hV, hCV, hX⟩ := exists_flow_mem_of_local hC Q hQ fun x hx => by
    obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq_one isOpen_univ
      hw.contMDiffOn (mem_univ x) fun h => hφ.regular x (by linarith [hx.1]) hx.2
        (ContinuousLinearMap.ext fun v => (mul_eq_zero.1 ((hwd x hx.2 v).symm.trans
          (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h))).resolve_left
            (hqpos x).ne')
    exact ⟨U, Y, hU, hxU, hY, hYv⟩
  -- short orbits from near the sheet stay near it
  have hGc : Continuous (uncurry G) := hG.contMDiff.continuous
  have key : ∀ x : N, ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      c / 2 ≤ P.height p.2 → 0 ≤ (φ p.2).re → |w p.2| ≤ |p.1| →
        ∀ t, |t| ≤ 2 * |p.1| → G t p.2 ∈ V ∧
          |P.height (G t p.2) - P.height p.2| < c / 8 ∧ 0 < (φ (G t p.2)).re := by
    intro x
    by_cases hx : x ∈ C
    · have hd : ∀ {f : N → ℝ} {e : ℝ}, Continuous f → 0 < e →
          {p : ℝ × N | |f (G p.1 p.2) - f p.2| < e} ∈ 𝓝 ((0 : ℝ), x) := fun hf he =>
        (isOpen_lt ((hf.comp hGc).sub (hf.comp continuous_snd)).abs continuous_const).mem_nhds
          (by simpa [uncurry, hG.map_zero] using he)
      have h0 : {p : ℝ × N | G p.1 p.2 ∈ V ∧
          |P.height (G p.1 p.2) - P.height p.2| < c / 8 ∧ 0 < (φ (G p.1 p.2)).re} ∈
            𝓝 ((0 : ℝ), x) :=
        inter_mem ((hV.preimage hGc).mem_nhds (show G 0 x ∈ V by rw [hG.map_zero]; exact hCV hx))
          (inter_mem (hd P.continuous_height (by positivity))
           
            ((isOpen_lt continuous_const (hre.comp hGc)).mem_nhds (show 0 < (φ (G 0 x)).re by
              rw [hG.map_zero, hx.2, Complex.one_re]; exact one_pos)))
      obtain ⟨I, hI, U, hU, hsub⟩ := mem_nhds_prod_iff.1 h0
      obtain ⟨e, he, heI⟩ := Metric.mem_nhds_iff.1 hI
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos he)) hU] with p hp
      intro _ _ _ t ht
      refine hsub (mk_mem_prod (heI ?_) hp.2)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at *
      have := hp.1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this
      linarith
    · have hcl : IsClosed {p : ℝ × N | c / 2 ≤ P.height p.2 ∧ 0 ≤ (φ p.2).re ∧
          |w p.2| ≤ |p.1|} :=
        (isClosed_le continuous_const (P.continuous_height.comp continuous_snd)).inter
          ((isClosed_le continuous_const (hre.comp continuous_snd)).inter
            (isClosed_le (hw.continuous.comp continuous_snd).abs continuous_fst.abs))
      filter_upwards [hcl.isOpen_compl.mem_nhds (x := ((0 : ℝ), x)) fun ⟨h2, h3, h4⟩ => hx
        ⟨h2, hφ.eq_one_of_im_eq_zero (by linarith [show c / 2 ≤ P.height x from h2])
          ((mul_eq_zero.1 (abs_nonpos_iff.1 (show |w x| ≤ 0 by
            simpa only [abs_zero] using h4))).resolve_right (hqpos x).ne') h3⟩] with p hp h2 h3 h4
      exact absurd ⟨h2, h3, h4⟩ hp
  obtain ⟨d, hd, hdP⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ y => c / 2 ≤ P.height y → 0 ≤ (φ y).re → |w y| ≤ |τ| →
        ∀ t, |t| ≤ 2 * |τ| → G t y ∈ V ∧
          |P.height (G t y) - P.height y| < c / 8 ∧ 0 < (φ (G t y)).re) fun x _ => key x)
  refine ⟨{
    width := w
    continuous_width := hw.continuous
    sq_width := hsq
    flow := G
    continuous_flow := hGc
    flow_zero := hG.map_zero
    flow_add := hG.map_add
    bound := d / 2
    bound_pos := half_pos hd
    flow_spec := fun x h2 h3 h4 t ht => ?_ }⟩
  have h := hdP (y := d / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]; linarith) x (mem_univ x) h2 h3
      (h4.trans (le_abs_self _))
  have ht' : ∀ s ∈ uIcc 0 t, |s| ≤ 2 * |d / 2| := fun s hs =>
    (by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans
      (ht.trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two))
  refine ⟨?_, (h t (ht' t right_mem_uIcc)).2⟩
  rw [hG.apply_eq_add_mul hw (c := 1) fun s hs => hX _ (h s (ht' s hs)).1, one_mul]

end Canon.Sutured

end
