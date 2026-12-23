import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.CleanEnds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.CarriedEnds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BaseCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Rays

/-!
# No clean end starts at the copy of the square of the base

The copy of a square on a slid ray shears off the discs onto the copy of the square of the base,
which a collar carries into a disc of the frame. So at a least frame no half disc of the sheet and
no bigon in the edge that misses the discs starts there: carried along, it would be a clean end.

## Main results

* `Canon.Sutured.Frame.IsSquareCollar.isCarrier`
* `Canon.Sutured.Frame.Slides.exists_isCarrier_baseSquare`
* `Canon.Sutured.Frame.IsLeast.false_of_halfDisc_copy`
* `Canon.Sutured.Frame.IsLeast.false_of_rimBigon_copy`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- The part of a disc under the top arc, with the arc, lies in the discs. -/
private theorem belowTop_union_topArc_subset {S : F.Slides φ} {b : S.Index} {m : ℝ} :
    S.belowTop b m ∪ S.topArc b m ⊆ discSet P F.core F.disc :=
  union_subset (fun _ hx => connectedComponentIn_subset _ _ hx.1) fun _ hx =>
    (connectedComponentIn_subset _ _ hx).1

/-- A square collar is a carrier. -/
theorem IsSquareCollar.isCarrier {Q Q₀ X A : Set N} {H : N × ℝ → N}
    (h : F.IsSquareCollar φ Q Q₀ X A H) : F.IsCarrier φ Q H where
  continuousOn := h.continuousOn
  injOn := h.injOn
  apply_zero := h.apply_zero
  core_neg := h.core_neg
  sheet_iff := h.sheet_iff
  pos z hz hpos u hu := by
    by_contra hle
    have hc : ContinuousOn (fun t => P.height (H (z, t))) (Icc 0 u) :=
      P.continuous_height.comp_continuousOn (h.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz, ht.1, ht.2.trans hu.2⟩)
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hu.1 hc
      ⟨not_lt.1 hle, by simpa only [h.apply_zero z hz] using hpos.le⟩
    exact hpos.ne' ((h.height_eq_zero z hz t ⟨ht.1, ht.2.trans hu.2⟩).1 h0)
  height_eq_zero z hz h0 u hu := (h.height_eq_zero z hz u hu).2 h0
  sign_ne_zero z hz h0 hs u hu h' := by
    rcases hs.lt_or_gt with hs' | hs'
    · have := (h.sign_iff z hz h0 u hu (-1)).2 (by linarith)
      simp [h'] at this
    · have := (h.sign_iff z hz h0 u hu 1).2 (by linarith)
      simp [h'] at this

/-- The copy of a square on a slid ray shears off the discs onto the copy of the square of the
base. -/
theorem Slides.exists_isCarrier_baseSquare (S : F.Slides φ) {b : S.Index} {m : ℝ}
    (hm : m ∈ S.slopes b) {A : Set N}
    (hA : A ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
      1 < (slidRay (S.shift b) m q).1.re ∧ q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re}) :
    ∃ K : N × ℝ → N, F.IsCarrier φ A K ∧
      (∀ z ∈ A, ∀ u ∈ Icc (0 : ℝ) 1, K (z, u) ∉ discSet P F.core F.disc) ∧
      MapsTo (fun z => K (z, 1)) A (S.baseSquare b) := by
  have he := S.isSlideChart b
  set e := S.chart b
  set mov : (ℂ × ℝ) × ℝ → ℂ × ℝ := fun w => (⟨w.1.1.re, (1 - w.2) * w.1.1.im⟩, w.1.2)
  have hmov : Continuous mov := by
    have : mov = fun w : (ℂ × ℝ) × ℝ =>
        (((w.1.1.re : ℝ) : ℂ) + (((1 - w.2) * w.1.1.im : ℝ) : ℂ) * Complex.I, w.1.2) :=
      funext fun w => Prod.ext (Complex.ext (by simp [mov]) (by simp [mov])) rfl
    rw [this]
    fun_prop
  -- the points of `A` and their moves, in the chart
  have key : ∀ z ∈ A, ∃ q ∈ slidStrip (S.shape b) m, z = e (slidRay (S.shift b) m q) ∧
      e.symm z = slidRay (S.shift b) m q ∧ 1 < (slidRay (S.shift b) m q).1.re ∧
      q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re ∧
      ∀ u ∈ Icc (0 : ℝ) 1, mov (slidRay (S.shift b) m q, u) ∈ slideBox (S.len b) := fun z hz => by
    obtain ⟨q, ⟨hq, h1, ha⟩, rfl⟩ := hA hz
    obtain ⟨hbox, -⟩ := he.slidRay_mem hm hq
    refine ⟨q, hq, rfl, e.left_inv (he.box_subset hbox), h1, ha, fun u hu => ⟨hbox.1, ?_, hbox.2.2⟩⟩
    refine le_trans ?_ hbox.2.1
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hAt : A ⊆ e.target := fun z hz => by
    obtain ⟨q, hq, rfl, -⟩ := key z hz
    exact e.map_source (he.box_subset (he.slidRay_mem hm hq).1)
  refine ⟨fun w => e (mov (e.symm w.1, w.2)),
    ⟨e.continuousOn.comp (hmov.comp_continuousOn
      ((e.continuousOn_symm.comp continuousOn_fst fun w hw => hAt hw.1).prodMk continuousOn_snd))
      fun w hw => ?_, fun w hw w' hw' e' => ?_, fun z hz => ?_, fun z hz u hu i => ?_,
      fun z hz u hu => ?_, fun z hz hpos u hu => ?_, fun z hz h0 u hu => ?_,
      fun z hz h0 hs u hu => ?_⟩, fun z hz u hu hd => ?_, fun z hz => ?_⟩
  · obtain ⟨q, -, -, hsq, -, -, hbox⟩ := key w.1 hw.1
    rw [hsq]
    exact he.box_subset (hbox w.2 hw.2)
  · obtain ⟨⟨t, x⟩, hq, hz, hsq, -, -, hbox⟩ := key w.1 hw.1
    obtain ⟨⟨t', x'⟩, hq', hz', hsq', -, -, hbox'⟩ := key w'.1 hw'.1
    simp only [hsq, hsq'] at e'
    have hp := e.injOn (he.box_subset (hbox w.2 hw.2)) (he.box_subset (hbox' w'.2 hw'.2)) e'
    obtain rfl : x = x' := congrArg Prod.snd hp
    have hre : (slidRay (S.shift b) m (t, x)).1.re = (slidRay (S.shift b) m (t', x)).1.re := by
      simpa [mov] using congrArg (fun p : ℂ × ℝ => p.1.re) hp
    obtain rfl : t = t' := by
      rcases lt_trichotomy t t' with ht | ht | ht
      exacts [absurd hre (he.re_slidRay_lt hm ht).ne', ht,
        absurd hre (he.re_slidRay_lt hm ht).ne]
    have ht : 0 < t := (he.norm_ray_mem (m := m)).1.trans_le hq.1.1
    have him : (1 - w.2) * t = (1 - w'.2) * t := congrArg (fun p : ℂ × ℝ => p.1.im) hp
    exact Prod.ext (hz.trans hz'.symm) (by linarith [mul_right_cancel₀ ht.ne' him])
  · obtain ⟨q, hq, rfl, hsq, -⟩ := key z hz
    simp only [hsq]
    exact congrArg e (Prod.ext (Complex.ext rfl (by simp [mov])) rfl)
  · obtain ⟨q, hq, rfl, hsq, h1, -, hbox⟩ := key z hz
    simp only [hsq]
    by_cases hi : i = S.core b
    · subst hi
      by_contra hcon
      have h := (he.core_small _ (((he.core_iff _ (hbox u hu) hq.2.1).1).1 (not_lt.1 hcon))).1
      linarith [(abs_lt.1 h).2, show (mov (slidRay (S.shift b) m q, u)).1.re =
        (slidRay (S.shift b) m q).1.re from rfl]
    · exact he.core_neg i hi _ (hbox u hu) hq.2.1
  · obtain ⟨q, hq, rfl, hsq, -, -, hbox⟩ := key z hz
    simp only [hsq]
    rw [he.sheet_iff _ (hbox u hu) hq.2.1, he.sheet_iff _ (he.slidRay_mem hm hq).1 hq.2.1]
  · obtain ⟨q, hq, rfl, hsq, -, -, hbox⟩ := key z hz
    simp only [hsq]
    exact (he.isLevelChart.pos_iff _ (he.box_subset (hbox u hu))).2
      ((he.isLevelChart.pos_iff _ (he.box_subset (he.slidRay_mem hm hq).1)).1 hpos)
  · obtain ⟨q, hq, rfl, hsq, -, -, hbox⟩ := key z hz
    simp only [hsq]
    exact (he.isLevelChart.eq_zero_iff _ (he.box_subset (hbox u hu))).2
      ((he.isLevelChart.eq_zero_iff _ (he.box_subset (he.slidRay_mem hm hq).1)).1 h0)
  · obtain ⟨q, hq, rfl, hsq, -, -, hbox⟩ := key z hz
    simp only [hsq]
    have hx : q.2 = 0 :=
      (he.isLevelChart.eq_zero_iff _ (he.box_subset (he.slidRay_mem hm hq).1)).1 h0
    rw [ne_eq, he.suture_iff _ (hbox u hu) hx]
    exact fun hc => hs ((he.suture_iff _ (he.slidRay_mem hm hq).1 hx).2 hc)
  · obtain ⟨q, hq, rfl, hsq, h1, -, hbox⟩ := key z hz
    simp only [hsq] at hd
    obtain ⟨-, him, s, hs, hre⟩ := (he.disc_iff _ (hbox u hu) hq.2.1).1 hd
    nlinarith [(he.slopes s hs).1, show (mov (slidRay (S.shift b) m q, u)).1.re =
      (slidRay (S.shift b) m q).1.re from rfl]
  · obtain ⟨q, hq, rfl, hsq, h1, ha, hbox⟩ := key z hz
    refine ⟨mov (slidRay (S.shift b) m q, 1),
      ⟨hbox 1 (right_mem_Icc.2 zero_le_one), by simp [mov], ⟨h1.le, not_lt.1 fun h => ?_⟩,
        hq.2.1, ha⟩, by simp only [hsq]; rfl⟩
    exact (he.top_edge.2.2 _ h).not_ge (hq.2.1.trans ha)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **At a least frame no half disc of the sheet that misses the discs starts at the copy of the
square of the base.** -/
theorem IsLeast.false_of_halfDisc_copy [SimplyConnectedSpace N] (h : F.IsLeast φ)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) {S : F.Slides φ} {b : S.Index}
    {m m₀ : ℝ} {H : N × ℝ → N} (hH : F.IsSquareCollar φ (S.baseSquare b)
      (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
      (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
    (hm₁ : m ∈ S.slopes b) {F₂ : Frame O P} {D : Set N} {s : ℝ} {f : ℂ → N}
    (hf : F₂.IsHalfDisc φ D s f)
    (hup : f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
      1 < (slidRay (S.shift b) m q).1.re ∧ q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re})
    (hneg : ∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hd : Disjoint (f '' closedBall 0 1) (discSet P F.core F.disc)) : False := by
  obtain ⟨K, hK, hKd, hK1⟩ := S.exists_isCarrier_baseSquare hm₁ hup
  have hedge : ∀ w ∈ closedBall (0 : ℂ) 1, P.height (f w) = 0 → ‖w‖ = 1 ∧ w.im ≤ 0 :=
    fun w hw h0 => by
      obtain ⟨w', hw', e⟩ := hf.inter_edge.le ⟨mem_image_of_mem f hw, h0⟩
      rwa [← hf.isDiscMap.injOn (mem_closedBall_zero_iff.2 hw'.1.le) hw e]
  have hpos : ∀ w ∈ closedBall (0 : ℂ) 1, ¬ (‖w‖ = 1 ∧ w.im ≤ 0) →
      f w ∈ {x | x ∈ P.sheet φ ∧ 0 < P.height x} := fun w hw hn =>
    ⟨hf.subset_sheet (mem_image_of_mem f hw),
      (hf.subset_sheet (mem_image_of_mem f hw)).1.lt_of_ne fun e => hn (hedge w hw e.symm)⟩
  obtain ⟨f₁, hf₁, hb₁, ho₁, hl₁, hneg₁, hoff₁, hcb₁, hU₁⟩ :=
    hK.exists_sheetDisc hφ hf.isDiscMap
      (fun w hw => hpos w (ball_subset_closedBall hw) fun h =>
        (mem_ball_zero_iff.1 hw).ne h.1)
      (fun w hw => hpos w (mem_closedBall_zero_iff.2 hw.1.le) fun h => hw.2.not_ge h.2)
      (fun w hw => ⟨(hf.inter_edge.ge (mem_image_of_mem f hw)).2,
        (hf.subset_sheet (mem_image_of_mem f (mem_closedBall_zero_iff.2 hw.1.le))).2⟩)
      hneg hf.off_sutures
  have hbase : f₁ '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.baseSquare b := hU₁ ▸ hK1.image_subset
  obtain ⟨f₂, hf₂, hb₂, ho₂, hl₂, hneg₂, hoff₂, hcb₂, hU₂⟩ :=
    (hH.isCarrier.mono hbase).exists_sheetDisc hφ hf₁ hb₁ ho₁ hl₁ hneg₁ hoff₁
  have hdisc : f₂ '' closedBall 0 1 ∩ discSet P F.core F.disc =
      f₂ '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
    refine Subset.antisymm ?_ (subset_inter (image_mono fun w hw =>
      mem_closedBall_zero_iff.2 hw.1.le) ?_)
    · rintro x ⟨hx, hxd⟩
      rcases hcb₂ hx with h₁ | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      · rcases hcb₁ h₁ with h₀ | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
        exacts [absurd hxd (disjoint_left.1 hd h₀), absurd hxd (hKd z hz u hu)]
      · rcases hu.2.eq_or_lt with rfl | hu1
        exacts [hU₂.ge (mem_image_of_mem (fun z => H (z, 1)) hz),
          absurd hxd (hH.off_discs z (hbase hz) u ⟨hu.1, hu1⟩)]
    · rw [hU₂]
      rintro _ ⟨z, hz, rfl⟩
      exact belowTop_union_topArc_subset (hH.apply_one z (hbase hz)).1
  obtain ⟨D', s', hD'⟩ :=
    exists_isHalfDisc hφ h.transverse h.transverse_edge hf₂ hb₂ ho₂ hl₂ hdisc hneg₂ hoff₂
  exact h.false_of_halfDisc hφ hm hN hP hne hE hD'

/-- **At a least frame no bigon in the edge that misses the discs starts at the bottom of the copy
of the square of the base.** -/
theorem IsLeast.false_of_rimBigon_copy (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    {S : F.Slides φ} {b : S.Index} {m m₀ : ℝ} {H : N × ℝ → N}
    (hH : F.IsSquareCollar φ (S.baseSquare b)
      (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
      (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
    (hm₁ : m ∈ S.slopes b) {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hsheet : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hup : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
      1 < (slidRay (S.shift b) m q).1.re ∧ q.2 = 0})
    (hinter : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {g 1, g (-1)})
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hd : Disjoint (g '' closedBall 0 1) (discSet P F.core F.disc)) : False := by
  have he := S.isSlideChart b
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  -- the ends are left of the end of the top arc, hence so is the whole upper side
  set ρ : ℂ → ℝ := fun w => ((S.chart b).symm (g w)).1.re
  have hpt : ∀ w ∈ U, ∃ q ∈ slidStrip (S.shape b) m, g w = S.point b m q ∧ q.2 = 0 ∧
      ρ w = (slidRay (S.shift b) m q).1.re ∧ 1 < ρ w := fun w hw => by
    obtain ⟨q, ⟨hq, h1, h0⟩, e⟩ := hup (mem_image_of_mem g hw)
    have hρ : ρ w = (slidRay (S.shift b) m q).1.re := by
      simp only [ρ, ← e, Slides.point]
      rw [(S.chart b).left_inv (he.box_subset (he.slidRay_mem hm₁ hq).1)]
    exact ⟨q, hq, e.symm, h0, hρ, hρ ▸ h1⟩
  have hρi : InjOn ρ U := fun v hv w hw e => by
    obtain ⟨⟨t, x⟩, -, hgv, hx, hρv, -⟩ := hpt v hv
    obtain ⟨⟨t', x'⟩, -, hgw, hx', hρw, -⟩ := hpt w hw
    obtain rfl : x = x' := hx.trans hx'.symm
    obtain rfl : t = t' := by
      rcases lt_trichotomy t t' with ht | ht | ht
      exacts [absurd (hρv.symm.trans (e.trans hρw)) (he.re_slidRay_lt hm₁ ht).ne', ht,
        absurd (hρv.symm.trans (e.trans hρw)) (he.re_slidRay_lt hm₁ ht).ne]
    exact hg.injOn (hUb hv) (hUb hw) (hgv.trans hgw.symm)
  have hρc : ContinuousOn ρ U := Complex.continuous_re.comp_continuousOn
    (continuous_fst.comp_continuousOn ((S.chart b).continuousOn_symm.comp
      (hg.continuousOn.mono hUb) fun w hw => by
        obtain ⟨q, hq, e, -⟩ := hpt w hw
        exact e ▸ (S.chart b).map_source (he.box_subset (he.slidRay_mem hm₁ hq).1)))
  have hends : ∀ w ∈ U, φ (g w) = 1 → ρ w ≤ S.reach b := fun w hw h1 => by
    obtain ⟨q, hq, e, hx, hρ, -⟩ := hpt w hw
    refine not_lt.1 fun hlt => ?_
    have ha := he.top_edge.2.2 _ (hρ ▸ hlt)
    rw [e, Slides.point, he.sheet_slidRay_iff hm₁ hq (ha.le.trans_eq hx.symm), hx] at h1
    exact ha.ne h1.symm
  have hle : ∀ w ∈ U, ρ w ≤ S.reach b := fun w hw => not_lt.1 fun hlt => by
    set c : ℝ → ℂ := fun s => Circle.exp (Real.pi * s)
    have hc : Continuous c :=
      continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
    have hcU : MapsTo c (Icc 0 1) U := fun s hs => ⟨Circle.norm_coe _, by
      simp only [c, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hs.1,
        mul_le_of_le_one_right Real.pi_pos.le hs.2⟩⟩
    obtain ⟨s, hs, hsw⟩ : ∃ s ∈ Icc (0 : ℝ) 1, c s = w := ⟨w.arg / Real.pi,
      ⟨div_nonneg (Complex.arg_nonneg_iff.2 hw.2) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Complex.arg_le_pi w)⟩, by
      simp only [c, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
      simpa [hw.1] using Complex.norm_mul_exp_arg_mul_I w⟩
    have hρc' : ContinuousOn (fun s => ρ (c s)) (Icc 0 1) := hρc.comp hc.continuousOn hcU
    have h0 : c 0 = 1 := by simp [c]
    have h1 : c 1 = -1 := by simp [c, Circle.coe_exp, Complex.exp_pi_mul_I]
    have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s = c t → s = t := fun s hs t ht e => by
      have h := congrArg Complex.arg e
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, Real.pi * s ∈ Ioc (-Real.pi) Real.pi := fun s hs =>
        ⟨by nlinarith [hs.1, Real.pi_pos], mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
      rw [Circle.arg_exp (hmem s hs).1 (hmem s hs).2, Circle.arg_exp (hmem t ht).1 (hmem t ht).2]
        at h
      exact mul_left_cancel₀ Real.pi_ne_zero h
    have hmax : max (ρ (c 0)) (ρ (c 1)) ≤ S.reach b := max_le
      (hends _ (hcU (left_mem_Icc.2 zero_le_one)) (hsheet (h0 ▸ ⟨norm_one, le_rfl⟩)))
      (hends _ (hcU (right_mem_Icc.2 zero_le_one))
        (hsheet (h1 ▸ ⟨by simp, by simp⟩)))
    obtain ⟨hr0, hr1⟩ := max_le_iff.1 hmax
    obtain ⟨y, hy, hy'⟩ := exists_between hlt
    rw [← hsw] at hy'
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hs.1 (hρc'.mono (Icc_subset_Icc le_rfl hs.2))
      ⟨(hr0.trans_lt hy).le, hy'.le⟩
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc' hs.2 (hρc'.mono (Icc_subset_Icc hs.1 le_rfl))
      ⟨(hr1.trans_lt hy).le, hy'.le⟩
    have huv : u = v := hin u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hs.1.trans hv.1, hv.2⟩
      (hρi (hcU ⟨hu.1, hu.2.trans hs.2⟩) (hcU ⟨hs.1.trans hv.1, hv.2⟩) (hue.trans hve.symm))
    obtain rfl : u = s := le_antisymm hu.2 (huv ▸ hv.1)
    exact hy'.ne hue.symm
  have hup' : g '' U ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
      1 < (slidRay (S.shift b) m q).1.re ∧ q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq, e, hx, hρ, h1⟩ := hpt w hw
    refine ⟨q, ⟨hq, hρ ▸ h1, ?_⟩, e.symm⟩
    rw [hx, ← he.top_edge.2.1]
    exact he.antitone_top (hρ ▸ hle w hw)
  obtain ⟨K, hK, hKd, hK1⟩ := S.exists_isCarrier_baseSquare hm₁ hup'
  have hinter' : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → φ (g w) ≠ 1 := fun w hw hi h1 => by
    rcases hinter.le ⟨mem_image_of_mem g (show w ∈ U from ⟨hw, hi.le⟩), h1⟩ with e | e <;>
      · obtain rfl := hg.injOn (mem_closedBall_zero_iff.2 hw.le)
          (mem_closedBall_zero_iff.2 (by simp)) e
        simp at hi
  obtain ⟨g₁, hg₁, he₁, hs₁, hi₁, hneg₁, hcb₁, hU₁⟩ :=
    hK.exists_edgeBigon hφ hg hedge hsheet hinter' hneg
  have hbase : g₁ '' U ⊆ S.baseSquare b := hU₁ ▸ hK1.image_subset
  obtain ⟨g₂, hg₂, he₂, hs₂, -, hneg₂, hcb₂, hU₂⟩ :=
    (hH.isCarrier.mono hbase).exists_edgeBigon hφ hg₁ he₁ hs₁ hi₁ hneg₁
  refine h.false_of_rimBigon hφ hm hg₂ he₂ hneg₂ (Subset.antisymm ?_ (subset_inter
    (image_mono hUb) ?_)) hs₂
  · rintro x ⟨hx, hxd⟩
    rcases hcb₂ hx with h₁ | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    · rcases hcb₁ h₁ with h₀ | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      exacts [absurd hxd (disjoint_left.1 hd h₀), absurd hxd (hKd z hz u hu)]
    · rcases hu.2.eq_or_lt with rfl | hu1
      exacts [hU₂.ge (mem_image_of_mem (fun z => H (z, 1)) hz),
        absurd hxd (hH.off_discs z (hbase hz) u ⟨hu.1, hu1⟩)]
  · rw [hU₂]
    rintro _ ⟨z, hz, rfl⟩
    exact belowTop_union_topArc_subset (hH.apply_one z (hbase hz)).1

end Canon.Sutured.Frame

end
