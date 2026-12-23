/-
A null segment gives a bigon with the bottom circle.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullSegment

/-!
# The bigon of an innermost null segment

Blow the spot of a null segment up to the circle of its bank. The segment becomes a chord of the
unit disc, and the cell that it cuts off away from the centre goes into the cell of the segment.
If that is innermost the blown-up frame is a chart near this cell and shows a bigon between the
curve and the bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_bigon_of_nullSegment`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point of the plane less `p` with the direction of `w` and the inverted radius. -/
private def blowDown (p w : ℂ) : ℂ :=
  p + ((‖w‖⁻¹ - 1 : ℝ) : ℂ) * (w / (‖w‖ : ℂ))

/-- The inverse of `blowDown`, with values in the unit disc less the centre. -/
private def blowUp (p z : ℂ) : ℂ :=
  (z - p) / ((‖z - p‖ * (1 + ‖z - p‖) : ℝ) : ℂ)

private theorem norm_blowUp {p z : ℂ} (h : z ≠ p) : ‖blowUp p z‖ = (1 + ‖z - p‖)⁻¹ := by
  have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [blowUp, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_div,
    div_self h0.ne', one_div]

private theorem norm_blowUp_lt {p z : ℂ} (h : z ≠ p) : ‖blowUp p z‖ < 1 := by
  rw [norm_blowUp h]
  exact inv_lt_one_of_one_lt₀ (by linarith [norm_pos_iff.2 (sub_ne_zero.2 h)])

private theorem blowUp_ne_zero {p z : ℂ} (h : z ≠ p) : blowUp p z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_blowUp h]
  positivity

private theorem blowDown_blowUp {p z : ℂ} (h : z ≠ p) : blowDown p (blowUp p z) = z := by
  have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [blowDown, norm_blowUp h, inv_inv, add_sub_cancel_left, blowUp]
  have h1 : ((‖z - p‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have h2 : ((1 + ‖z - p‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  push_cast at h2 ⊢
  field_simp
  ring

private theorem blowUp_blowDown {p w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) :
    blowDown p w ≠ p ∧ blowUp p (blowDown p w) = w := by
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hr : 0 < ‖w‖⁻¹ - 1 := by linarith [one_lt_inv_iff₀.2 ⟨hw, h1⟩]
  have hd : ‖blowDown p w - p‖ = ‖w‖⁻¹ - 1 := by
    rw [blowDown, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_div, Complex.norm_real,
      norm_norm, div_self hw.ne', mul_one, Real.norm_of_nonneg hr.le]
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, sub_self, norm_zero] at hd
    linarith
  · rw [blowUp, hd, blowDown, add_sub_cancel_left, add_sub_cancel]
    have h2 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
    have h3 : ((‖w‖⁻¹ - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    push_cast at h3 ⊢
    have h4 : 1 - ((‖w‖ : ℝ) : ℂ) ≠ 0 := fun e => h3 (by rw [(sub_eq_zero.1 e).symm]; simp)
    field_simp

private theorem continuousOn_blowUp (p : ℂ) : ContinuousOn (blowUp p) {p}ᶜ := by
  intro z hz
  have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  exact ((continuousAt_id.sub continuousAt_const).div
    (Complex.continuous_ofReal.continuousAt.comp
      (by fun_prop : ContinuousAt (fun z => ‖z - p‖ * (1 + ‖z - p‖)) z))
    (Complex.ofReal_ne_zero.2 (by positivity))).continuousWithinAt

private theorem continuousAt_blowDown (p : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (blowDown p) w := by
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  exact continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
    ((continuous_norm.continuousAt.inv₀ h0).sub continuousAt_const)).mul (continuousAt_id.div
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt (Complex.ofReal_ne_zero.2 h0)))

/-- The spots form a closed set. -/
theorem isClosed_spots : IsClosed spots := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨p, hp, hpz⟩ := Metric.mem_closure_iff.1 hz (1 / 8) (by norm_num)
  by_contra hcon
  obtain ⟨q, hq, hqz⟩ :=
    Metric.mem_closure_iff.1 hz (dist z p) (dist_pos.2 fun e => hcon (e ▸ hp))
  have hqp : q = p := by
    refine eq_of_mem_spots hp hq ?_
    rw [← dist_eq_norm]
    linarith [dist_triangle q z p, dist_comm q z]
  rw [hqp] at hqz
  exact lt_irrefl _ hqz

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

private theorem bankMap_eq_blowDown {p w : ℂ} (h : ‖w‖ < 1) :
    F.bankMap p w = F.chart (blowDown p w) :=
  F.bankMap_inside h

variable {F} {γ : C(ℝ, L)} {a b : ℝ} {c : ℝ → ℂ}

/-- The lift of a null segment near an end is the blown down side at that crossing. -/
private theorem exists_end (hγ : IsCrossingCircle (D := D) γ)
    (h : F.IsNullSegment (fun t => (γ t : M)) a b c) {t : ℝ} {l : Filter ℝ}
    (hl : (t = a ∧ l = 𝓝[>] a) ∨ (t = b ∧ l = 𝓝[<] b)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ F.bankMap (c a) u = γ t ∧ Tendsto (fun s => blowUp (c a) (c s)) l (𝓝 u) := by
  set p := c a
  have htD : (γ t : M) ∈ D := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h.mem_left, h.mem_right]
  have hlt : l ≤ 𝓝 t := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact nhdsWithin_le_nhds
  have hin : ∀ᶠ s in l, s ∈ Ioo a b := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Ioo_mem_nhdsGT h.lt, Ioo_mem_nhdsLT h.lt]
  have hcp : Tendsto c l (𝓝 p) := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h.continuousOn _ (left_mem_Icc.2 h.lt.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT h.lt))
    · have := (h.continuousOn _ (right_mem_Icc.2 h.lt.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h.lt))
      rwa [← h.eq_end] at this
  obtain ⟨w, hw, hwt, hmem, hcases⟩ := hγ.exists_sides_cases F h.mem_start htD
  have hinner : ∀ᶠ s in l, ‖w s‖ < 1 := by
    rcases hcases with ⟨h1, -, hh⟩ | ⟨h1, -, hh⟩ <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd (tendsto_nhds_unique hh h.tendsto_left) (latticeClass_half_ne _)
    · exact absurd (tendsto_nhds_unique hh h.tendsto_right) (latticeClass_half_ne _)
    · exact h1
  refine ⟨w t, hwt, hmem.self_of_nhds.2, (hw.tendsto.mono_left hlt).congr' ?_⟩
  filter_upwards [hinner, hmem.filter_mono hlt, hin,
    hcp.eventually (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2))] with s h1 h2 h3 h4
  have hw0 : w s ≠ 0 := fun e => by
    have := h2.1.1
    rw [e, norm_zero] at this
    norm_num at this
  have hns : blowDown p (w s) ∉ spots := notMem_inside h.mem_start h2.1 h1
  have heq : blowDown p (w s) = c s := by
    refine F.eq_of_chart_eq hns (h.lift s h3).1
      ((F.bankMap_eq_blowDown h1).symm.trans (h2.2.trans (h.lift s h3).2.symm)) ?_
    have hr : ‖blowDown p (w s) - p‖ < 1 / 4 := by
      have hb : (4 / 5 : ℝ) < ‖w s‖ := h2.1.1
      have hpos : 0 < ‖w s‖ := by linarith
      rw [blowDown, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        norm_norm, div_self hpos.ne', mul_one,
        Real.norm_of_nonneg (by linarith [one_lt_inv_iff₀.2 ⟨hpos, h1⟩])]
      have : ‖w s‖⁻¹ < (4 / 5 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hb
      norm_num at this ⊢
      linarith
    have h4' : ‖c s - p‖ < 1 / 2 := by rw [← dist_eq_norm]; exact h4
    calc ‖c s - blowDown p (w s)‖ = ‖(c s - p) - (blowDown p (w s) - p)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖c s - p‖ + ‖blowDown p (w s) - p‖ := norm_sub_le _ _
      _ < 1 := by linarith
  rw [← heq, (blowUp_blowDown hw0 h1).2]

/-- **The bigon.** A null segment gives a chart of the level in which the bottom circle is the
unit circle and the curve cuts off an empty cell inside. -/
theorem exists_bigon_of_nullSegment [T2Space M] (hγ : IsCrossingCircle (D := D) γ)
    (hnull : F.IsNullSegment (fun t => (γ t : M)) a b c) :
    ∃ (e : OpenPartialHomeomorph L ℂ) (Γ₁ Γ₂ σ : Set ℂ) (u v : ℂ),
      Jordan.IsCut (sphere 0 1) Γ₁ Γ₂ σ u v ∧ Jordan.cell (Γ₁ ∪ σ) ⊆ e.target ∧
      (∀ x ∈ e.source, x ∈ Subtype.val ⁻¹' D ↔ e x ∈ sphere (0 : ℂ) 1) ∧
      ∀ z ∈ Jordan.cell (Γ₁ ∪ σ), e.symm z ∈ range γ ↔ z ∈ σ := by
  classical
  obtain ⟨a, b, c, h, hempty⟩ := exists_empty_nullSegment hγ hnull
  clear hnull
  set p := c a
  set J := c '' Icc a b
  have hp : p ∈ spots := h.mem_start
  have hpJ : p ∈ J := mem_image_of_mem c (left_mem_Icc.2 h.lt.le)
  have hJ := h.isJordanCurve hγ
  obtain ⟨u, hu1, huγ, hut⟩ := exists_end hγ h (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨v, hv1, hvγ, hvt⟩ := exists_end hγ h (Or.inr ⟨rfl, rfl⟩)
  -- the blown up segment
  set g : ℝ → ℂ := fun t => if t ≤ a then u else if b ≤ t then v else blowUp p (c t)
  have hga : g a = u := by simp [g]
  have hgb : g b = v := by simp [g, not_le.2 h.lt]
  have hgm : ∀ t ∈ Ioo a b, g t = blowUp p (c t) := fun t ht => by
    simp [g, not_le.2 ht.1, not_le.2 ht.2]
  have hne : ∀ t ∈ Ioo a b, c t ≠ p := fun t ht e => (h.lift t ht).1 (e ▸ hp)
  have hgc : ContinuousOn g (Icc a b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hat
    · refine continuousWithinAt_Icc_iff_Ici h.lt |>.2 (continuousWithinAt_Ioi_iff_Ici.1 ?_)
      show Tendsto g _ _
      rw [hga]
      exact hut.congr' (eventually_of_mem (Ioo_mem_nhdsGT h.lt) fun s hs => (hgm s hs).symm)
    rcases ht.2.eq_or_lt with rfl | htb
    · refine continuousWithinAt_Icc_iff_Iic hat |>.2 (continuousWithinAt_Iio_iff_Iic.1 ?_)
      show Tendsto g _ _
      rw [hgb]
      exact hvt.congr' (eventually_of_mem (Ioo_mem_nhdsLT hat) fun s hs => (hgm s hs).symm)
    refine (ContinuousAt.congr ?_ (eventually_of_mem (Ioo_mem_nhds hat htb)
      fun s hs => (hgm s hs).symm)).continuousWithinAt
    exact ((continuousOn_blowUp p).continuousAt (isOpen_compl_singleton.mem_nhds
      (hne t ⟨hat, htb⟩))).comp (h.continuousOn.continuousAt (Icc_mem_nhds hat htb))
  have hcases : ∀ t ∈ Icc a b, t = a ∨ t = b ∨ t ∈ Ioo a b := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact Or.inl rfl
    rcases ht.2.eq_or_lt with rfl | h2
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h1, h2⟩)]
  have hgn : ∀ t ∈ Ioo a b, ‖g t‖ < 1 := fun t ht => hgm t ht ▸ norm_blowUp_lt (hne t ht)
  have hgi : InjOn g (Icc a b) := by
    have huv : u ≠ v := fun e => h.ne_ends hγ (Subtype.ext (huγ.symm.trans (e ▸ hvγ)))
    intro t ht s hs e
    rcases hcases t ht with rfl | rfl | ht' <;> rcases hcases s hs with rfl | rfl | hs'
    · rfl
    · exact absurd (by rwa [hga, hgb] at e) huv
    · exact absurd (congrArg norm e) (by rw [hga, hu1]; exact (hgn s hs').ne')
    · exact absurd (by rwa [hga, hgb] at e) huv.symm
    · rfl
    · exact absurd (congrArg norm e) (by rw [hgb, hv1]; exact (hgn s hs').ne')
    · exact absurd (congrArg norm e) (by rw [hga, hu1]; exact (hgn t ht').ne)
    · exact absurd (congrArg norm e) (by rw [hgb, hv1]; exact (hgn t ht').ne)
    · rw [hgm t ht', hgm s hs'] at e
      have e' := congrArg (blowDown p) e
      rw [blowDown_blowUp (hne t ht'), blowDown_blowUp (hne s hs')] at e'
      exact h.injOn hγ ⟨ht'.1.le, ht'.2⟩ ⟨hs'.1.le, hs'.2⟩ e'
  set σ := g '' Icc a b
  have harc : Jordan.IsArc σ u v := hga ▸ hgb ▸ Jordan.IsArc.of_Icc h.lt hgc hgi
  have hσmem : ∀ z ∈ σ, z = u ∨ z = v ∨ ∃ t ∈ Ioo a b, z = blowUp p (c t) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hcases t ht with rfl | rfl | ht'
    exacts [Or.inl hga, Or.inr (Or.inl hgb), Or.inr (Or.inr ⟨t, ht', hgm t ht'⟩)]
  have h0σ : (0 : ℂ) ∉ σ := fun hz => by
    rcases hσmem 0 hz with e | e | ⟨t, ht, e⟩
    · rw [← e, norm_zero] at hu1; norm_num at hu1
    · rw [← e, norm_zero] at hv1; norm_num at hv1
    · exact blowUp_ne_zero (hne t ht) e.symm
  have hΓ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun z : Circle => (z : ℂ), continuous_subtype_val, Subtype.val_injective,
      Jordan.range_coe_circle⟩
  have huΓ : u ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hu1
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, hun, hint⟩ :=
    hΓ.exists_arcs huΓ (mem_sphere_zero_iff_norm.2 hv1) harc.ne
  have hσsub : σ ⊆ Jordan.inside (sphere 0 1) ∪ {u, v} := by
    rw [Jordan.inside_sphere one_pos]
    intro z hz
    rcases hσmem z hz with e | e | ⟨t, ht, rfl⟩
    exacts [Or.inr (Or.inl e), Or.inr (Or.inr e),
      Or.inl (mem_ball_zero_iff.2 (norm_blowUp_lt (hne t ht)))]
  -- the centre is outside the cell that is cut off
  obtain ⟨Γ₁, Γ₂, hcut, h0⟩ : ∃ G₁ G₂, Jordan.IsCut (sphere 0 1) G₁ G₂ σ u v ∧
      (0 : ℂ) ∈ Jordan.inside (G₂ ∪ σ) := by
    have hcut : Jordan.IsCut (sphere 0 1) Γ₁ Γ₂ σ u v :=
      ⟨hΓ, hΓ₁, hΓ₂, hun, hint, harc, hσsub⟩
    have h0 : (0 : ℂ) ∈ Jordan.inside (sphere 0 1) := by simp [Jordan.inside_sphere one_pos]
    rw [hcut.inside_eq] at h0
    rcases h0 with (h0 | h0) | h0
    exacts [⟨_, _, hcut.symm, h0⟩, ⟨_, _, hcut, h0⟩, absurd h0.1 h0σ]
  clear hΓ₁ hΓ₂ hun hint
  set C := Jordan.cell (Γ₁ ∪ σ)
  have h0C : (0 : ℂ) ∉ C := fun hz => hcut.symm.disjoint_inside_cell.le_bot ⟨h0, hz⟩
  have hC : IsCompact C := hcut.isJordanCurve_left.isCompact_cell
  obtain ⟨r, hr, hrC⟩ : ∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖ := by
    obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl 0 h0C
    exact ⟨r, hr, fun z hz => not_lt.1 fun hlt => hrC (mem_ball_zero_iff.2 hlt) hz⟩
  have hball : ∀ w ∈ Jordan.inside (Γ₁ ∪ σ), w ≠ 0 ∧ ‖w‖ < 1 := fun w hw =>
    ⟨fun e => h0C (Or.inl (e ▸ hw)), mem_ball_zero_iff.1 (by
      rw [← Jordan.inside_sphere one_pos]; exact hcut.inside_left_subset hw)⟩
  -- the cut off cell goes inside the segment
  have hin : ∀ w ∈ Jordan.inside (Γ₁ ∪ σ), blowDown p w ∈ Jordan.inside J := by
    intro w hw
    obtain ⟨hw0, hw1⟩ := hball w hw
    obtain ⟨hxp, hxw⟩ := blowUp_blowDown (p := p) hw0 hw1
    set x := blowDown p w
    have hxJ : x ∉ J := by
      intro hx
      rcases h.mem_curve_cases hx with e | ⟨t, ht, e⟩
      · exact hxp e
      · refine (Jordan.disjoint_inside _).le_bot ⟨hw, Or.inr ⟨t, Ioo_subset_Icc_self ht, ?_⟩⟩
        rw [hgm t ht, e, hxw]
    refine ⟨hxJ, ?_⟩
    set K := connectedComponentIn Jᶜ x
    have hKp : K ⊆ {p}ᶜ := (connectedComponentIn_subset _ _).trans
      (compl_subset_compl.2 (singleton_subset_iff.2 hpJ))
    have hdisj : Disjoint (blowUp p '' K) (Γ₁ ∪ σ) := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hh
      have hn := norm_blowUp_lt (hKp hz)
      rcases hh with hh | hh
      · exact hn.ne (mem_sphere_zero_iff_norm.1 (hcut.left_subset hh))
      · rcases hσmem _ hh with e | e | ⟨t, ht, e⟩
        · exact hn.ne (e ▸ hu1)
        · exact hn.ne (e ▸ hv1)
        · have e' := congrArg (blowDown p) e
          rw [blowDown_blowUp (hKp hz), blowDown_blowUp (hne t ht)] at e'
          exact connectedComponentIn_subset _ _ hz
            (e' ▸ mem_image_of_mem c (Ioo_subset_Icc_self ht))
    have hsub := Jordan.subset_inside_of_isPreconnected
      (isPreconnected_connectedComponentIn.image _ ((continuousOn_blowUp p).mono hKp)) hdisj
      ⟨x, mem_connectedComponentIn hxJ, hxw⟩ hw
    refine (isBounded_closedBall (x := p) (r := r⁻¹)).subset fun z hz => ?_
    have h1 := hrC _ (Or.inl (hsub (mem_image_of_mem _ hz)))
    rw [norm_blowUp (hKp hz)] at h1
    rw [mem_closedBall, dist_eq_norm]
    linarith [le_inv_of_le_inv₀ (by positivity) h1]
  -- the blown up chart near the cell
  set U₀ := bankBand ∪ (ball 0 1 \ {0}) ∩ blowDown p ⁻¹' spotsᶜ
  have hball' : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hU₀ : IsOpen U₀ := by
    refine isOpen_bankBand.union (ContinuousOn.isOpen_inter_preimage ?_ hball'
      isClosed_spots.isOpen_compl)
    exact fun w hw => (continuousAt_blowDown p hw.2).continuousWithinAt
  have hσspot : ∀ t ∈ Ioo a b, blowDown p (g t) = c t := fun t ht => by
    rw [hgm t ht, blowDown_blowUp (hne t ht)]
  have hcell : ∀ w ∈ C, ‖w‖ = 1 ∨ (w ≠ 0 ∧ ‖w‖ < 1 ∧ blowDown p w ∈ Jordan.cell J ∧
      blowDown p w ∉ spots) := by
    rintro w (hw | hw | hw)
    · exact Or.inr ⟨(hball w hw).1, (hball w hw).2, Or.inl (hin w hw), (hempty _ (hin w hw)).1⟩
    · exact Or.inl (mem_sphere_zero_iff_norm.1 (hcut.left_subset hw))
    · rcases hσmem w hw with rfl | rfl | ⟨t, ht, rfl⟩
      · exact Or.inl hu1
      · exact Or.inl hv1
      · refine Or.inr ⟨blowUp_ne_zero (hne t ht), norm_blowUp_lt (hne t ht), ?_⟩
        rw [blowDown_blowUp (hne t ht)]
        exact ⟨Or.inr (mem_image_of_mem c (Ioo_subset_Icc_self ht)), (h.lift t ht).1⟩
  have hband : ∀ w : ℂ, ‖w‖ = 1 → w ∈ bankBand := fun w hw => by
    show ‖w‖ ∈ Ioo _ _
    rw [hw]
    constructor <;> norm_num
  have hCU₀ : C ⊆ U₀ := fun w hw => (hcell w hw).elim (fun e => Or.inl (hband w e))
    fun ⟨h1, h2, _, h4⟩ => Or.inr ⟨⟨mem_ball_zero_iff.2 h2, h1⟩, h4⟩
  have hinner : ∀ w ∈ (ball (0 : ℂ) 1 \ {0}) ∩ blowDown p ⁻¹' spotsᶜ,
      F.bankMap p w = F.chart (blowDown p w) ∧ F.bankMap p w ∈ L \ D := fun w hw => by
    have e := F.bankMap_eq_blowDown (p := p) (mem_ball_zero_iff.1 hw.1.1)
    exact ⟨e, e ▸ F.chart_mem hw.2⟩
  have hmap : ∀ w ∈ U₀, F.bankMap p w ∈ L ∧ (F.bankMap p w ∈ D ↔ ‖w‖ = 1) := by
    rintro w (hw | hw)
    · exact F.bankMap_mem hp hw
    · exact ⟨(hinner w hw).2.1,
        iff_of_false (hinner w hw).2.2 (mem_ball_zero_iff.1 hw.1.1).ne⟩
  have hcont : ∀ w ∈ U₀, ContinuousAt (F.bankMap p) w := by
    rintro w (hw | hw)
    · exact (F.continuousOn_bankMap hp).continuousAt (isOpen_bankBand.mem_nhds hw)
    · refine ((F.continuousAt_chart hw.2).comp (continuousAt_blowDown p hw.1.2)).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hw.1.1] with v hv
      exact (F.bankMap_eq_blowDown (mem_ball_zero_iff.1 hv)).symm
  have hinj : InjOn (F.bankMap p) C := by
    intro z hz w hw e
    have hD : ‖z‖ = 1 ↔ ‖w‖ = 1 := by rw [← (hmap z (hCU₀ hz)).2, ← (hmap w (hCU₀ hw)).2, e]
    rcases hcell z hz with hz1 | ⟨hz0, hz1, hzJ, hzs⟩ <;>
      rcases hcell w hw with hw1 | ⟨hw0, hw1, hwJ, hws⟩
    · exact F.injOn_bankMap hp (hband z hz1) (hband w hw1) e
    · exact absurd (hD.1 hz1) hw1.ne
    · exact absurd (hD.2 hw1) hz1.ne
    · rw [F.bankMap_eq_blowDown hz1, F.bankMap_eq_blowDown hw1] at e
      have := congrArg (blowUp p) (h.eq_of_class hγ hzJ hwJ (F.class_eq_of_chart hzs hws e))
      rwa [(blowUp_blowDown hz0 hz1).2, (blowUp_blowDown hw0 hw1).2] at this
  have hloc : ∀ w ∈ C, ∃ V ∈ 𝓝 w, InjOn (F.bankMap p) V := by
    intro w hw
    rcases hCU₀ hw with hw | ⟨hwb, hws⟩
    · exact ⟨bankBand, isOpen_bankBand.mem_nhds hw, F.injOn_bankMap hp⟩
    refine ⟨((ball 0 1 \ {0}) ∩ blowDown p ⁻¹' spotsᶜ) ∩
      blowDown p ⁻¹' ball (blowDown p w) (1 / 2), inter_mem ?_ ?_, ?_⟩
    · exact inter_mem (hball'.mem_nhds hwb)
        ((continuousAt_blowDown p hwb.2).preimage_mem_nhds
          (isClosed_spots.isOpen_compl.mem_nhds hws))
    · exact (continuousAt_blowDown p hwb.2).preimage_mem_nhds (ball_mem_nhds _ (by norm_num))
    · rintro z ⟨hz, hzw⟩ z' ⟨hz', hzw'⟩ e
      rw [(hinner z hz).1, (hinner z' hz').1] at e
      have := congrArg (blowUp p) (F.eq_of_chart_eq hz.2 hz'.2 e (by
        rw [← dist_eq_norm]
        linarith [dist_triangle (blowDown p z') (blowDown p w) (blowDown p z),
          mem_ball.1 hzw', (dist_comm _ _).trans_lt (mem_ball.1 hzw)]))
      rwa [(blowUp_blowDown hz.1.2 (mem_ball_zero_iff.1 hz.1.1)).2,
        (blowUp_blowDown hz'.1.2 (mem_ball_zero_iff.1 hz'.1.1)).2] at this
  obtain ⟨N, hN, hNi⟩ := hinj.exists_mem_nhdsSet hC (fun w hw => hcont w (hCU₀ hw)) hloc
  obtain ⟨V, hV, hCV, hVN⟩ := mem_nhdsSet_iff_exists.1 hN
  set U := V ∩ U₀
  have hU : IsOpen U := hV.inter hU₀
  let f : ℂ → L := fun w => if hw : F.bankMap p w ∈ L then ⟨_, hw⟩ else γ a
  have hf : ∀ w ∈ U, (f w : M) = F.bankMap p w := fun w hw => by simp [f, (hmap w hw.2).1]
  have hfc : ContinuousOn f U := IsInducing.subtypeVal.continuousOn_iff.2
    (ContinuousOn.congr (fun w hw => (hcont w hw.2).continuousWithinAt) hf)
  have hfi : InjOn f U := fun z hz w hw e => hNi (hVN hz.1) (hVN hw.1) <| by
    rw [← hf z hz, ← hf w hw, e]
  have hopen : IsOpenMap (U.domRestrict f) := fun O hO => by
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_comm]
    exact Port.isOpen_image_of_planeCharts Port.hasPlaneCharts_plane hγ.planeCharts (hO'.inter hU)
      (hfc.mono inter_subset_right) (hfi.mono inter_subset_right)
  set e :=
    (OpenPartialHomeomorph.ofContinuousOpenRestrict (hfi.toPartialEquiv f U) hfc hopen hU).symm
  have hCe : C ⊆ U := fun w hw => ⟨hCV hw, hCU₀ hw⟩
  have he : ∀ w ∈ U, (e.symm w : M) = F.bankMap p w := hf
  refine ⟨e, Γ₁, Γ₂, σ, u, v, hcut, hCe, fun x hx => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have hxU : e x ∈ U := e.map_source hx
    have h2 := (hmap _ hxU.2).2
    rw [← he _ hxU, e.left_inv hx] at h2
    exact h2.trans mem_sphere_zero_iff_norm.symm
  · rintro ⟨s, hs⟩
    have hval : F.bankMap p z = γ s := by rw [← he z (hCe hz), hs]
    rcases hz with hzi | hzΓ | hzσ
    · rw [F.bankMap_eq_blowDown (hball z hzi).2] at hval
      exact absurd hval ((hempty _ (hin z hzi)).2 s)
    · by_contra hzσ
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hcut.left_subset hzΓ)
      obtain ⟨w, hw, hwt, hmem, hsides⟩ := hγ.exists_sides_cases F hp
        (show (γ s : M) ∈ D from hval ▸ (hmap z (hCU₀ (Or.inr (Or.inl hzΓ)))).2.2 hz1)
      have hwz : w s = z := F.injOn_bankMap hp hmem.self_of_nhds.1 (hband z hz1)
        (hmem.self_of_nhds.2.trans hval.symm)
      have hz2 : z ∉ Jordan.cell (Γ₂ ∪ σ) := by
        rintro (hh | hh | hh)
        · exact absurd hz1 (mem_ball_zero_iff.1 (by
            rw [← Jordan.inside_sphere one_pos]; exact hcut.inside_right_subset hh)).ne
        · exact hzσ (by
            rcases (hcut.inter_eq ▸ ⟨hzΓ, hh⟩ : z ∈ ({u, v} : Set ℂ)) with rfl | rfl
            exacts [harc.left_mem, harc.right_mem])
        · exact hzσ hh
      have hnear : ∀ᶠ t in 𝓝 s, w t ∉ Jordan.cell (Γ₂ ∪ σ) ∧ w t ∈ bankBand ∧
          F.bankMap p (w t) = γ t :=
        (hw.eventually (hcut.isJordanCurve_right.isCompact_cell.isClosed.isOpen_compl.mem_nhds
          (hwz.symm ▸ hz2))).and hmem
      obtain ⟨l, hl, hle, hlt⟩ : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 s ∧ ∀ᶠ t in l, ‖w t‖ < 1 := by
        rcases hsides with ⟨h1, -⟩ | ⟨h1, -⟩
        exacts [⟨_, inferInstance, nhdsWithin_le_nhds, h1⟩,
          ⟨_, inferInstance, nhdsWithin_le_nhds, h1⟩]
      obtain ⟨t, ⟨ht2, -, htγ⟩, ht1⟩ := ((hnear.filter_mono hle).and hlt).exists
      have hwin : w t ∈ Jordan.inside (sphere 0 1) := by
        rw [Jordan.inside_sphere one_pos]
        exact mem_ball_zero_iff.2 ht1
      rw [hcut.inside_eq] at hwin
      rcases hwin with (hh | hh) | hh
      · rw [F.bankMap_eq_blowDown ht1] at htγ
        exact (hempty _ (hin _ hh)).2 t htγ
      · exact ht2 (Or.inl hh)
      · exact ht2 (Or.inr (Or.inr hh.1))
    · exact hzσ
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, Subtype.ext ((he _ (hCe hz)).trans ?_).symm⟩
    rcases hcases t ht with rfl | rfl | ht'
    · rw [hga, huγ]
    · rw [hgb, hvγ]
    · rw [F.bankMap_eq_blowDown (hgn t ht'), hσspot t ht', (h.lift t ht').2]

end LevelFrame

end Manifold3.SeifertIsotopy
