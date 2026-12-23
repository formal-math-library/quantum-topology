/-
The equations of a sheet at nearby times and points.
-/
import Canon.Lemmas.SurfaceKnot.SheetSide

/-!
# The equations of a sheet at nearby times

Equations of a sheet found at a nearby time and point give the same sheet and the same sides as
the original ones.

## Main results

* `SurfaceKnot.Family.eventually_inner_normal_pos_prod`: normals vary continuously in direction.
* `SurfaceKnot.Family.SheetData.eventually_agree`: the sides agree.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ} {d : M}

/-- At nearby times and points the normals still make an acute angle with a vector with which the
normal makes one. -/
theorem eventually_inner_normal_pos_prod {η : E3} (hη : 0 < ⟪e.normal t d, η⟫) :
    ∀ᶠ p in 𝓝 (t, d), 0 < ⟪e.normal p.1 p.2, η⟫ := by
  obtain ⟨c₀, hc₀, h₀⟩ := e.exists_normal_eq_smul (a := d) (A.mem_source d) t
  rw [h₀, real_inner_smul_left] at hη
  have hc : ContinuousAt (fun p : ℝ × M => ⟪e.chartNormal d (p.1, A.chart d p.2), η⟫) (t, d) := by
    refine ContinuousAt.inner (ContinuousAt.comp (g := e.chartNormal d)
      (f := fun p : ℝ × M => (p.1, A.chart d p.2)) ?_ ?_) continuousAt_const
    · exact (e.continuousOn_chartNormal d).continuousAt
        ((isOpen_univ.prod (A.chart d).open_target).mem_nhds
          ⟨mem_univ _, (A.chart d).map_source (A.mem_source d)⟩)
    · exact continuousAt_fst.prodMk
        (ContinuousAt.comp' (g := A.chart d) ((A.chart d).continuousAt (A.mem_source d))
          continuousAt_snd)
  filter_upwards [continuousAt_const.eventually_lt hc ((pos_iff_pos_of_mul_pos hη).1 hc₀),
    continuousAt_snd.eventually ((A.chart d).open_source.mem_nhds (A.mem_source d))] with p hp hps
  obtain ⟨c, hc', h⟩ := e.exists_normal_eq_smul (a := d) hps p.1
  rw [h, real_inner_smul_left]
  exact mul_pos hc' hp

/-- The normals at nearby times and points are not zero if the normal is not. -/
theorem eventually_isImmersedAt_prod (hd : e.IsImmersedAt t d) :
    ∀ᶠ p in 𝓝 (t, d), e.IsImmersedAt p.1 p.2 := by
  have h : 0 < ⟪e.normal t d, e.normal t d⟫ := real_inner_self_nonneg.lt_of_ne fun h0 =>
    (e.isImmersedAt_iff t d).1 hd (inner_self_eq_zero.1 h0.symm)
  filter_upwards [eventually_inner_normal_pos_prod h] with p hp
  exact (e.isImmersedAt_iff p.1 p.2).2 fun h0 => by simp [h0] at hp

namespace SheetData

variable (S : e.SheetData t d)

/-- At nearby times the side increases along every vector with which the normal makes an acute
angle. -/
theorem eventually_side_lt_prod {η : E3} (hη : 0 < ⟪e.normal t d, η⟫) :
    ∀ᶠ q : (ℝ × E3) × ℝ in 𝓝 ((t, e.shadow t d), 0),
      0 < q.2 → S.side q.1 < S.side (q.1.1, q.1.2 + q.2 • η) := by
  obtain ⟨D, c, hc, hD, hDη⟩ := S.side_deriv
  have hk : (0 : ℝ) < c * ⟪e.normal t d, η⟫ / (2 * (‖η‖ + 1)) := by positivity
  have h := (hasStrictFDerivAt_iff_isLittleO.1 hD).def hk
  have hT : Tendsto (fun q : (ℝ × E3) × ℝ => ((q.1.1, q.1.2 + q.2 • η), q.1))
      (𝓝 ((t, e.shadow t d), 0)) (𝓝 ((t, e.shadow t d), (t, e.shadow t d))) := by
    have hcont : Continuous fun q : (ℝ × E3) × ℝ => ((q.1.1, q.1.2 + q.2 • η), q.1) := by fun_prop
    simpa using hcont.tendsto ((t, e.shadow t d), (0 : ℝ))
  filter_upwards [hT.eventually h] with q hq hs
  have hDq : D ((q.1.1, q.1.2 + q.2 • η) - q.1) = q.2 * (c * ⟪e.normal t d, η⟫) := by
    rw [show ((q.1.1, q.1.2 + q.2 • η) - q.1 : ℝ × E3) = (0, q.2 • η) by ext <;> simp,
      hDη, real_inner_smul_right]
    ring
  have hn : ‖((q.1.1, q.1.2 + q.2 • η) - q.1 : ℝ × E3)‖ = q.2 * ‖η‖ := by
    simp [Prod.norm_def, norm_smul, abs_of_pos hs, mul_nonneg hs.le (norm_nonneg η)]
  simp only [hDq, hn, Real.norm_eq_abs] at hq
  have h1 : c * ⟪e.normal t d, η⟫ / (2 * (‖η‖ + 1)) * (q.2 * ‖η‖) <
      q.2 * (c * ⟪e.normal t d, η⟫) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg η, mul_pos hs (mul_pos hc hη)]
  linarith [(abs_le.1 hq).1]

variable [CompactSpace M] [T2Space M]

/-- **Agreement of sheets.**  Equations of the sheet found at a nearby time and point have the
same zeros and the same sides near that point. -/
theorem eventually_agree (hd : e.IsImmersedAt t d) :
    ∀ᶠ p in 𝓝 (t, d), ∀ S' : e.SheetData p.1 p.2, ∀ᶠ x in 𝓝 (e.shadow p.1 p.2),
      SignType.sign (S'.side (p.1, x)) = SignType.sign (S.side (p.1, x)) := by
  have hn : 0 < ⟪e.normal t d, e.normal t d⟫ := real_inner_self_nonneg.lt_of_ne fun h0 =>
    (e.isImmersedAt_iff t d).1 hd (inner_self_eq_zero.1 h0.symm)
  have hpair : Tendsto (fun p : ℝ × M => ((p.1, e.shadow p.1 p.2), (0 : ℝ))) (𝓝 (t, d))
      (𝓝 ((t, e.shadow t d), 0)) :=
    ((continuous_fst.prodMk e.continuous_shadow).tendsto (t, d)).prodMk_nhds tendsto_const_nhds
  filter_upwards [eventually_inner_normal_pos_prod hn, S.eventually_point.eventually_nhds,
    hpair.eventually (S.eventually_side_lt_prod hn).eventually_nhds] with ⟨τ, b⟩ hbn hbS hbmono
  intro S'
  have hin : Tendsto (fun x : E3 => (τ, x)) (𝓝 (e.shadow τ b)) (𝓝 (τ, e.shadow τ b)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hbS' : ∀ᶠ d' in 𝓝 b, S.side (τ, e.shadow τ d') = 0 :=
    ((Continuous.prodMk_right τ).tendsto b).eventually (hbS.mono fun p hp => hp.2.1)
  have hL : Tendsto (fun x : E3 => (τ, lift x (S'.sheetLevel (τ, x)))) (𝓝 (e.shadow τ b))
      (𝓝 (τ, e.toFun τ b)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h1 : ContinuousAt (fun x : E3 => lift x (S'.sheetLevel (τ, x))) (e.shadow τ b) :=
      continuous_lift.continuousAt.comp (f := fun x : E3 => (x, S'.sheetLevel (τ, x)))
        (continuousAt_id.prodMk (S'.sheetLevel_continuous.self_of_nhds.comp
          (f := fun x : E3 => (τ, x)) hin))
    have h2 := h1.tendsto
    rwa [S'.sheetLevel_self, shadow, level, lift_proj_lastCoord] at h2
  have hzero : ∀ᶠ x in 𝓝 (e.shadow τ b), S'.side (τ, x) = 0 → S.side (τ, x) = 0 := by
    filter_upwards [hL.eventually (e.eventually_mem_of_toFun_eq hbS'),
      hin.eventually S'.eventually_shadow] with x hx hx' h0
    obtain ⟨h1, h2⟩ := hx' h0
    have h3 := hx (S'.point (τ, x))
      (eq_of_proj_lastCoord (h1.trans (proj_lift _ _).symm) (h2.trans (lastCoord_lift _ _).symm))
    rwa [h1] at h3
  have hslice : Tendsto (fun q : E3 × ℝ => ((τ, q.1), q.2)) (𝓝 (e.shadow τ b, 0))
      (𝓝 ((τ, e.shadow τ b), 0)) := by
    have hc : Continuous fun q : E3 × ℝ => ((τ, q.1), q.2) := by fun_prop
    exact hc.tendsto (e.shadow τ b, 0)
  have hcS' : ∀ᶠ x in 𝓝 (e.shadow τ b), ContinuousAt (fun x => S'.side (τ, x)) x :=
    (hin.eventually S'.side_continuous).mono fun x hx =>
      hx.comp (f := fun x : E3 => (τ, x)) (continuousAt_const.prodMk continuousAt_id)
  have hpos := eventually_pos_iff_of_zero_imp (f := fun x => S'.side (τ, x))
    (g := fun x => S.side (τ, x)) (S'.eventually_side_lt hbn) (hslice.eventually hbmono)
    hcS' S'.side_self hzero
  set η := e.normal t d
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (nhds_prod_eq (x := e.shadow τ b) (y := (0 : ℝ)) ▸ hslice.eventually hbmono)
  filter_upwards [hzero, hpos.eventually_nhds, hpos, hcS', hP] with x hx0 hnb hx hcx hPx
  rcases lt_trichotomy (S'.side (τ, x)) 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    refine lt_of_le_of_ne (not_lt.1 fun hp => (hx.2 hp).not_gt h) fun h0 => ?_
    have hline : Tendsto (fun s : ℝ => x + s • η) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun s : ℝ => x + s • η := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, hs⟩ := (((hline.eventually hnb).and
      (hline.eventually (hcx.eventually_lt continuousAt_const h))).and
      (nhdsWithin_le_nhds hQ) |>.and eventually_mem_nhdsWithin).exists
    have h4 : S.side (τ, x) < S.side (τ, x + s • η) := hPQ hPx h3 hs
    rw [h0] at h4
    exact (h1.2 h4).not_gt h2
  · rw [h, hx0 h]
  · rw [sign_pos h, sign_pos (hx.1 h)]

end SheetData

end Family

end SurfaceKnot
