/-
The junction of a chord with the two legs of its arc: the curves of the family are embedded.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionNear
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionSep

/-!
# The curves of the junction are embedded

Let an arc cross the square of a chart along a chord (`RibbonGraphB.ArcJunction`), and suppose
that at the two corners, for all the paths of the family and all small widths, a linear form is
positive on the velocities of the spliced curves in a window of the times of the legs. Then for
all small widths every curve of the family of the junction is injective on a neighbourhood of
the arc that does not depend on the width, and over the moving parameters it lies in the open
cube and either in the image of the square or near one of the two corners.

* `RibbonGraphB.injOn_spliced_of_form_pos`: a spliced curve that a linear form increases along
  is injective.
* `RibbonGraphB.ArcJunction.exists_forall_injOn_curve`: the curves of the family.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- A spliced curve on whose velocity a linear form is positive on a window is injective on the
window. -/
theorem injOn_spliced_of_form_pos {g c : ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g)
    (hc : Differentiable ℝ c) {δ η : ℝ} (φ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ t ∈ Icc (-η) η, 0 < φ (deriv (spliced δ g c) t)) :
    InjOn (spliced δ g c) (Icc (-η) η) := by
  have hd : ∀ t, HasDerivAt (fun t => φ (spliced δ g c t)) (φ (deriv (spliced δ g c) t)) t := by
    intro t
    have h1 : HasDerivAt (spliced δ g c) (deriv (spliced δ g c) t) t :=
      (hasDerivAt_spliced (hg t).hasDerivAt (hc t).hasDerivAt).differentiableAt.hasDerivAt
    exact (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt t h1
  have hmono : StrictMonoOn (fun t => φ (spliced δ g c t)) (Icc (-η) η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact h t ⟨ht.1.le, ht.2.le⟩
  intro t ht t' ht' e
  exact hmono.injOn ht ht' (congrArg φ e)

namespace ArcJunction

variable (J : ArcJunction)

/-- **The curves of the junction are embedded, in the cube, and in the square or near its two
corners.** Suppose that the linear forms `φb`, `φt` are positive on the velocities, in the
windows `ηb`, `ηt` of the times of the two legs, of the arc spliced with the curve of the chart
over every path of the family, for all small widths. Then there is a margin `η > 0` such that
for every `ε > 0` and all small widths `δ`, every curve `J.curve δ (u, ·)`, `u ∈ [0, 1]`, is
injective on `[lo - η, hi + η]`, and its points over the moving parameters lie in the open cube
and in the image of the unit square or `ε`-near one of the two ends of the arc. -/
theorem exists_forall_injOn_curve {φb φt : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ} {ηb ηt : ℝ} (hηb : 0 < ηb)
    (hηt : 0 < ηt)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηb → ∀ t ∈ Icc (-ηb) ηb,
      0 < φb (deriv (spliced δ J.botArc fun t => J.K (J.path u (J.lo + t * J.botLen))) t))
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, ∀ δ, 0 < δ → 2 * δ ≤ ηt → ∀ t ∈ Icc (-ηt) ηt,
      0 < φt (deriv (spliced δ J.topArc fun t => J.K (J.path u (J.hi - t * J.topLen))) t)) :
    ∃ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun v => J.curve δ (u, v)) (Icc (J.lo - η) (J.hi + η)) ∧
      ∀ v ∈ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen),
        J.curve δ (u, v) ∈ openCube ∧ (J.curve δ (u, v) ∈ J.K '' unitSquare ∨
          dist (J.curve δ (u, v)) (J.γ J.lo) < ε ∨ dist (J.curve δ (u, v)) (J.γ J.hi) < ε) := by
  have hbl := J.botLen_pos
  have htl := J.topLen_pos
  have hL : 0 < J.hi - J.lo := sub_pos.2 J.lo_lt_hi
  -- the window of the two corners
  set η₁ : ℝ := min (min ηb ηt)
    (min ((J.hi - J.lo) / (4 * J.botLen)) ((J.hi - J.lo) / (4 * J.topLen))) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (lt_min hηb hηt) (lt_min (by positivity) (by positivity))
  have hη₁b : η₁ ≤ ηb := (min_le_left _ _).trans (min_le_left _ _)
  have hη₁t : η₁ ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₁bl : η₁ * J.botLen ≤ (J.hi - J.lo) / 4 := by
    have h1 : η₁ ≤ (J.hi - J.lo) / (4 * J.botLen) := (min_le_right _ _).trans (min_le_left _ _)
    calc η₁ * J.botLen ≤ (J.hi - J.lo) / (4 * J.botLen) * J.botLen :=
          mul_le_mul_of_nonneg_right h1 hbl.le
      _ = (J.hi - J.lo) / 4 := by field_simp
  have hη₁tl : η₁ * J.topLen ≤ (J.hi - J.lo) / 4 := by
    have h1 : η₁ ≤ (J.hi - J.lo) / (4 * J.topLen) := (min_le_right _ _).trans (min_le_right _ _)
    calc η₁ * J.topLen ≤ (J.hi - J.lo) / (4 * J.topLen) * J.topLen :=
          mul_le_mul_of_nonneg_right h1 htl.le
      _ = (J.hi - J.lo) / 4 := by field_simp
  -- balls of the cube around the two corners
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨rb, hrb, hrbs⟩ := Metric.isOpen_iff.1 hopen (J.γ J.lo) (by
    rw [← J.K_path_lo 0]
    exact J.mem_openCube _ (J.path_mem_unitSquare hu0 J.lo_mem))
  obtain ⟨rt, hrt, hrts⟩ := Metric.isOpen_iff.1 hopen (J.γ J.hi) (by
    rw [← J.K_path_hi 0]
    exact J.mem_openCube _ (J.path_mem_unitSquare hu0 J.hi_mem))
  -- the distance of the middle from the two corners
  obtain ⟨db, hdb, hdbs⟩ := J.exists_forall_le_dist_bot (mul_pos hη₁0 hbl)
  obtain ⟨dt, hdt, hdts⟩ := J.exists_forall_le_dist_top (mul_pos hη₁0 htl)
  set ε₀ : ℝ := min (min db dt) (min rb rt) / 3 with hε₀
  have hε₀0 : 0 < ε₀ := div_pos (lt_min (lt_min hdb hdt) (lt_min hrb hrt)) (by norm_num)
  have hε₀db : 3 * ε₀ ≤ db := by
    rw [hε₀]
    linarith [min_le_left (min db dt) (min rb rt), min_le_left db dt]
  have hε₀dt : 3 * ε₀ ≤ dt := by
    rw [hε₀]
    linarith [min_le_left (min db dt) (min rb rt), min_le_right db dt]
  have hε₀rb : 3 * ε₀ ≤ rb := by
    rw [hε₀]
    linarith [min_le_right (min db dt) (min rb rt), min_le_left rb rt]
  have hε₀rt : 3 * ε₀ ≤ rt := by
    rw [hε₀]
    linarith [min_le_right (min db dt) (min rb rt), min_le_right rb rt]
  -- the window in which the spliced curves stay near the corners
  obtain ⟨η₂b, hη₂b, hnb⟩ := J.exists_forall_dist_bot_lt hε₀0
  obtain ⟨η₂t, hη₂t, hnt⟩ := J.exists_forall_dist_top_lt hε₀0
  set η₃ : ℝ := min η₁ (min η₂b η₂t) with hη₃
  have hη₃0 : 0 < η₃ := lt_min hη₁0 (lt_min hη₂b hη₂t)
  have hη₃1 : η₃ ≤ η₁ := min_le_left _ _
  have hη₃b : η₃ ≤ η₂b := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃t : η₃ ≤ η₂t := (min_le_right _ _).trans (min_le_right _ _)
  have hηb' : η₃ * min J.botLen J.topLen ≤ η₃ * J.botLen :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hη₃0.le
  have hηt' : η₃ * min J.botLen J.topLen ≤ η₃ * J.topLen :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hη₃0.le
  have h31b : η₃ * J.botLen ≤ η₁ * J.botLen := mul_le_mul_of_nonneg_right hη₃1 hbl.le
  have h31t : η₃ * J.topLen ≤ η₁ * J.topLen := mul_le_mul_of_nonneg_right hη₃1 htl.le
  refine ⟨η₃ * min J.botLen J.topLen, mul_pos hη₃0 (lt_min hbl htl), fun ε hε => ?_⟩
  obtain ⟨η₄b, hη₄b, hεb⟩ := J.exists_forall_dist_bot_lt hε
  obtain ⟨η₄t, hη₄t, hεt⟩ := J.exists_forall_dist_top_lt hε
  refine ⟨min η₃ (min η₄b η₄t) / 2,
    div_pos (lt_min hη₃0 (lt_min hη₄b hη₄t)) (by norm_num), fun δ hδ u hu => ?_⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδ3 : 2 * δ < η₃ := by linarith [min_le_left η₃ (min η₄b η₄t)]
  have hδ4b : 2 * δ < η₄b := by
    linarith [min_le_right η₃ (min η₄b η₄t), min_le_left η₄b η₄t]
  have hδ4t : 2 * δ < η₄t := by
    linarith [min_le_right η₃ (min η₄b η₄t), min_le_right η₄b η₄t]
  have h2b : 2 * δ * J.botLen < η₃ * J.botLen := mul_lt_mul_of_pos_right hδ3 hbl
  have h2t : 2 * δ * J.topLen < η₃ * J.topLen := mul_lt_mul_of_pos_right hδ3 htl
  have hδb0 : 0 < δ * J.botLen := mul_pos hδ0 hbl
  have hδt0 : 0 < δ * J.topLen := mul_pos hδ0 htl
  set u' : ℝ := smoothStep (1 / 2) 1 u with hu'
  have hu'm : u' ∈ Icc (0 : ℝ) 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  -- the three zones
  have zb : ∀ v, v ≤ J.lo + η₁ * J.botLen → J.curve δ (u, v) =
      spliced δ J.botArc (fun t => J.K (J.path u' (J.lo + t * J.botLen)))
        ((v - J.lo) / J.botLen) := by
    intro v hv
    have e : J.lo + (v - J.lo) / J.botLen * J.botLen = v := by
      rw [div_mul_cancel₀ _ hbl.ne']
      ring
    have := J.curve_bot (t := (v - J.lo) / J.botLen) hδ0 u (by rw [e]; linarith)
    rw [e] at this
    exact this
  have zt : ∀ v, J.hi - η₁ * J.topLen ≤ v → J.curve δ (u, v) =
      spliced δ J.topArc (fun t => J.K (J.path u' (J.hi - t * J.topLen)))
        ((J.hi - v) / J.topLen) := by
    intro v hv
    have e : J.hi - (J.hi - v) / J.topLen * J.topLen = v := by
      rw [div_mul_cancel₀ _ htl.ne']
      ring
    have := J.curve_top (t := (J.hi - v) / J.topLen) hδ0 u (by rw [e]; linarith)
    rw [e] at this
    exact this
  have zm : ∀ v, J.lo + 2 * δ * J.botLen ≤ v → v ≤ J.hi - 2 * δ * J.topLen →
      J.curve δ (u, v) = J.K (J.path u' v) := fun v h1 h2 => J.curve_of_mem hδ0 u h1 h2
  -- the spliced curves of the two corners are injective on their windows
  have hAff : ∀ a b : ℝ, ContDiff ℝ ∞ fun t : ℝ => a + t * b := fun a b =>
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hAff' : ∀ a b : ℝ, ContDiff ℝ ∞ fun t : ℝ => a - t * b := fun a b =>
    contDiff_const.sub (contDiff_id.mul contDiff_const)
  have ib : InjOn (spliced δ J.botArc (fun t => J.K (J.path u' (J.lo + t * J.botLen))))
      (Icc (-η₁) η₁) :=
    injOn_spliced_of_form_pos (J.contDiff_botArc.differentiable (by simp))
      (((J.contDiff_K_path u').comp (hAff _ _)).differentiable (by simp)) φb
      fun t ht => hb u' hu'm δ hδ0 (by linarith) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have it : InjOn (spliced δ J.topArc (fun t => J.K (J.path u' (J.hi - t * J.topLen))))
      (Icc (-η₁) η₁) :=
    injOn_spliced_of_form_pos (J.contDiff_topArc.differentiable (by simp))
      (((J.contDiff_K_path u').comp (hAff' _ _)).differentiable (by simp)) φt
      fun t ht' => ht u' hu'm δ hδ0 (by linarith) t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  -- the times of the points below and above the middle
  have lowt : ∀ v ∈ Icc (J.lo - η₃ * min J.botLen J.topLen) (J.hi + η₃ * min J.botLen J.topLen),
      v < J.lo + 2 * δ * J.botLen → |(v - J.lo) / J.botLen| ≤ η₃ := by
    intro v hv h
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hbl]
      linarith [hv.1]
    · rw [div_le_iff₀ hbl]
      linarith
  have hight : ∀ v ∈ Icc (J.lo - η₃ * min J.botLen J.topLen)
      (J.hi + η₃ * min J.botLen J.topLen),
      J.hi - 2 * δ * J.topLen < v → |(J.hi - v) / J.topLen| ≤ η₃ := by
    intro v hv h
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ htl]
      linarith [hv.2]
    · rw [div_le_iff₀ htl]
      linarith
  have tb_le : ∀ v, |(v - J.lo) / J.botLen| ≤ η₃ → v ≤ J.lo + η₁ * J.botLen := by
    intro v hv
    have := (abs_le.1 hv).2
    rw [div_le_iff₀ hbl] at this
    linarith
  have tt_le : ∀ v, |(J.hi - v) / J.topLen| ≤ η₃ → J.hi - η₁ * J.topLen ≤ v := by
    intro v hv
    have := (abs_le.1 hv).2
    rw [div_le_iff₀ htl] at this
    linarith
  -- such points are near the corners
  have nb : ∀ v, |(v - J.lo) / J.botLen| ≤ η₃ → dist (J.curve δ (u, v)) (J.γ J.lo) < ε₀ := by
    intro v hv
    rw [zb v (tb_le v hv)]
    exact hnb u' hu'm δ _ (hv.trans hη₃b)
  have nt : ∀ v, |(J.hi - v) / J.topLen| ≤ η₃ → dist (J.curve δ (u, v)) (J.γ J.hi) < ε₀ := by
    intro v hv
    rw [zt v (tt_le v hv)]
    exact hnt u' hu'm δ _ (hv.trans hη₃t)
  -- the cases of injectivity
  have hLL : ∀ v₁ v₂, J.lo - η₃ * min J.botLen J.topLen ≤ v₁ →
      J.lo - η₃ * min J.botLen J.topLen ≤ v₂ → v₁ ≤ J.lo + η₁ * J.botLen →
      v₂ ≤ J.lo + η₁ * J.botLen → J.curve δ (u, v₁) = J.curve δ (u, v₂) → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 h1' h2' h
    rw [zb v₁ h1', zb v₂ h2'] at h
    have hm : ∀ v, J.lo - η₃ * min J.botLen J.topLen ≤ v → v ≤ J.lo + η₁ * J.botLen →
        (v - J.lo) / J.botLen ∈ Icc (-η₁) η₁ := by
      intro v hv hv'
      constructor
      · rw [le_div_iff₀ hbl]
        linarith
      · rw [div_le_iff₀ hbl]
        linarith
    have := ib (hm v₁ h1 h1') (hm v₂ h2 h2') h
    rw [div_left_inj' hbl.ne'] at this
    linarith
  have hHH : ∀ v₁ v₂, v₁ ≤ J.hi + η₃ * min J.botLen J.topLen →
      v₂ ≤ J.hi + η₃ * min J.botLen J.topLen → J.hi - η₁ * J.topLen ≤ v₁ →
      J.hi - η₁ * J.topLen ≤ v₂ → J.curve δ (u, v₁) = J.curve δ (u, v₂) → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 h1' h2' h
    rw [zt v₁ h1', zt v₂ h2'] at h
    have hm : ∀ v, v ≤ J.hi + η₃ * min J.botLen J.topLen → J.hi - η₁ * J.topLen ≤ v →
        (J.hi - v) / J.topLen ∈ Icc (-η₁) η₁ := by
      intro v hv hv'
      constructor
      · rw [le_div_iff₀ htl]
        linarith
      · rw [div_le_iff₀ htl]
        linarith
    have := it (hm v₁ h1 h1') (hm v₂ h2 h2') h
    rw [div_left_inj' htl.ne'] at this
    linarith
  have hmid : ∀ v, J.lo + 2 * δ * J.botLen ≤ v → v ≤ J.hi - 2 * δ * J.topLen →
      v ∈ Icc J.lo J.hi := fun v h1 h2 => ⟨by linarith, by linarith⟩
  have hMM : ∀ v₁ v₂, J.lo + 2 * δ * J.botLen ≤ v₁ → v₁ ≤ J.hi - 2 * δ * J.topLen →
      J.lo + 2 * δ * J.botLen ≤ v₂ → v₂ ≤ J.hi - 2 * δ * J.topLen →
      J.curve δ (u, v₁) = J.curve δ (u, v₂) → v₁ = v₂ := by
    intro v₁ v₂ h1 h1' h2 h2' h
    rw [zm v₁ h1 h1', zm v₂ h2 h2'] at h
    have hp := J.injOn_K (J.path_mem_unitSquare hu'm (hmid v₁ h1 h1'))
      (J.path_mem_unitSquare hu'm (hmid v₂ h2 h2')) h
    exact (J.strictMonoOn_path_snd hu'm).injOn (hmid v₁ h1 h1') (hmid v₂ h2 h2')
      (congrArg Prod.snd hp)
  have hLfar : ∀ v₁ v₂, |(v₁ - J.lo) / J.botLen| ≤ η₃ → J.lo + η₁ * J.botLen < v₂ →
      v₂ ≤ J.hi - 2 * δ * J.topLen → J.curve δ (u, v₁) ≠ J.curve δ (u, v₂) := by
    intro v₁ v₂ h1 h2 h2' h
    have e1 := nb v₁ h1
    rw [h, zm v₂ (by linarith) h2'] at e1
    have e2 := hdbs u' hu'm v₂ ⟨h2.le, by linarith⟩
    linarith
  have hHfar : ∀ v₁ v₂, |(J.hi - v₁) / J.topLen| ≤ η₃ → v₂ < J.hi - η₁ * J.topLen →
      J.lo + 2 * δ * J.botLen ≤ v₂ → J.curve δ (u, v₁) ≠ J.curve δ (u, v₂) := by
    intro v₁ v₂ h1 h2 h2' h
    have e1 := nt v₁ h1
    rw [h, zm v₂ h2' (by linarith)] at e1
    have e2 := hdts u' hu'm v₂ ⟨by linarith, h2.le⟩
    linarith
  have hLH : ∀ v₁ v₂, |(v₁ - J.lo) / J.botLen| ≤ η₃ → |(J.hi - v₂) / J.topLen| ≤ η₃ →
      J.curve δ (u, v₁) ≠ J.curve δ (u, v₂) := by
    intro v₁ v₂ h1 h2 h
    have e1 := nb v₁ h1
    have e2 := nt v₂ h2
    have e3 := hdbs u' hu'm J.hi ⟨by linarith, le_rfl⟩
    rw [J.K_path_hi] at e3
    have e4 : dist (J.γ J.hi) (J.γ J.lo) ≤
        dist (J.curve δ (u, v₂)) (J.γ J.hi) + dist (J.curve δ (u, v₁)) (J.γ J.lo) := by
      rw [h, dist_comm (J.curve δ (u, v₂)) (J.γ J.hi)]
      exact dist_triangle _ _ _
    linarith
  refine ⟨?_, fun v hv => ?_⟩
  · intro v₁ hv₁ v₂ hv₂ h
    simp only at h
    rcases lt_or_ge v₁ (J.lo + 2 * δ * J.botLen) with l1 | l1
    · rcases lt_or_ge v₂ (J.lo + 2 * δ * J.botLen) with l2 | l2
      · exact hLL v₁ v₂ hv₁.1 hv₂.1 (by linarith) (by linarith) h
      · rcases le_or_gt v₂ (J.hi - 2 * δ * J.topLen) with m2 | m2
        · rcases le_or_gt v₂ (J.lo + η₁ * J.botLen) with n2 | n2
          · exact hLL v₁ v₂ hv₁.1 hv₂.1 (by linarith) n2 h
          · exact absurd h (hLfar v₁ v₂ (lowt v₁ hv₁ l1) n2 m2)
        · exact absurd h (hLH v₁ v₂ (lowt v₁ hv₁ l1) (hight v₂ hv₂ m2))
    · rcases le_or_gt v₁ (J.hi - 2 * δ * J.topLen) with m1 | m1
      · rcases lt_or_ge v₂ (J.lo + 2 * δ * J.botLen) with l2 | l2
        · rcases le_or_gt v₁ (J.lo + η₁ * J.botLen) with n1 | n1
          · exact hLL v₁ v₂ hv₁.1 hv₂.1 n1 (by linarith) h
          · exact absurd h.symm (hLfar v₂ v₁ (lowt v₂ hv₂ l2) n1 m1)
        · rcases le_or_gt v₂ (J.hi - 2 * δ * J.topLen) with m2 | m2
          · exact hMM v₁ v₂ l1 m1 l2 m2 h
          · rcases le_or_gt (J.hi - η₁ * J.topLen) v₁ with n1 | n1
            · exact hHH v₁ v₂ hv₁.2 hv₂.2 n1 (by linarith) h
            · exact absurd h.symm (hHfar v₂ v₁ (hight v₂ hv₂ m2) n1 l1)
      · rcases lt_or_ge v₂ (J.lo + 2 * δ * J.botLen) with l2 | l2
        · exact absurd h.symm (hLH v₂ v₁ (lowt v₂ hv₂ l2) (hight v₁ hv₁ m1))
        · rcases le_or_gt v₂ (J.hi - 2 * δ * J.topLen) with m2 | m2
          · rcases le_or_gt (J.hi - η₁ * J.topLen) v₂ with n2 | n2
            · exact hHH v₁ v₂ hv₁.2 hv₂.2 (by linarith) n2 h
            · exact absurd h (hHfar v₁ v₂ (hight v₁ hv₁ m1) n2 l2)
          · exact hHH v₁ v₂ hv₁.2 hv₂.2 (by linarith) (by linarith) h
  · obtain ⟨hv1, hv2⟩ := hv
    rcases lt_or_ge v (J.lo + 2 * δ * J.botLen) with l | l
    · have hab : |(v - J.lo) / J.botLen| ≤ 2 * δ := by
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ hbl]
          linarith
        · rw [div_le_iff₀ hbl]
          linarith
      have e1 := nb v (hab.trans hδ3.le)
      refine ⟨hrbs (Metric.mem_ball.2 (by linarith)), Or.inr (Or.inl ?_)⟩
      rw [zb v (tb_le v (hab.trans hδ3.le))]
      exact hεb u' hu'm δ _ (hab.trans hδ4b.le)
    · rcases le_or_gt v (J.hi - 2 * δ * J.topLen) with m | m
      · rw [zm v l m]
        have hp := J.path_mem_unitSquare hu'm (hmid v l m)
        exact ⟨J.mem_openCube _ hp, Or.inl ⟨_, hp, rfl⟩⟩
      · have hab : |(J.hi - v) / J.topLen| ≤ 2 * δ := by
          rw [abs_le]
          constructor
          · rw [le_div_iff₀ htl]
            linarith
          · rw [div_le_iff₀ htl]
            linarith
        have e1 := nt v (hab.trans hδ3.le)
        refine ⟨hrts (Metric.mem_ball.2 (by linarith)), Or.inr (Or.inr ?_)⟩
        rw [zt v (tt_le v (hab.trans hδ3.le))]
        exact hεt u' hu'm δ _ (hab.trans hδ4t.le)

end ArcJunction

end RibbonGraphB

end
