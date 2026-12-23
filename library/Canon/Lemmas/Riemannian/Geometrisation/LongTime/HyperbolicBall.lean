/-
Small drop of the normalised volume makes controlled points almost hyperbolic.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.DefectRigidity
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance

/-!
# Almost hyperbolic points along a history

* `Riemannian.Coord.IsFlowOn.scale`: a flow scaled in space and time.
* `Riemannian.Surgery.History.exists_hyperbolic_at`: at a late time `t` with a small drop of the
  normalised volume from `a t` to `t`, a point with coordinates of bounded geometry unscathed
  back to `a t` is almost hyperbolic of level `k` in `g (t) / (4 (t + d))`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian

open Coord (Space)

/-- **A flow scaled in space and time** is a flow. -/
theorem Coord.IsFlowOn.scale {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {I J : Set ℝ} {U : Set (Space n)} {c : ℝ} (hG : Coord.IsFlowOn G I U) (hc : 0 < c)
    (hJ : ∀ r ∈ J, c * r ∈ I) :
    Coord.IsFlowOn (fun r y => c⁻¹ • G (c * r) y) J U where
  isMetricOn r :=
    { isOpen := (hG.isMetricOn (c * r)).isOpen
      contDiffOn := (hG.isMetricOn (c * r)).contDiffOn.const_smul c⁻¹
      symm := fun y u v => by simp [(hG.isMetricOn (c * r)).symm y u v]
      pos := fun y hy u hu =>
        smul_pos (inv_pos.2 hc) ((hG.isMetricOn (c * r)).pos y hy u hu) }
  contDiffOn := (hG.contDiffOn.comp (f := fun p : ℝ × Space n => (c * p.1, p.2))
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun p hp => ⟨hJ _ hp.1, hp.2⟩).const_smul c⁻¹
  hasDerivWithinAt r hr y hy i j := by
    have h1 := ((hG.hasDerivWithinAt _ (hJ r hr) y hy i j).comp (h := fun s : ℝ => c * s) r
      ((hasDerivAt_id r).const_mul c).hasDerivWithinAt hJ).const_mul c⁻¹
    have e : Coord.ric (fun z => c⁻¹ • G (c * r) z) i j y = Coord.ric (G (c * r)) i j y :=
      (hG.isMetricOn (c * r)).ricci_const_smul hy (inv_pos.2 hc) _ _
    rw [e]
    refine (h1.congr_deriv ?_).congr (fun s _ => ?_) ?_
    · field_simp
    · simp [Coord.gram]
    · simp [Coord.gram]

namespace Surgery

universe u

/-- **Almost hyperbolic points.** For `0 < a < 1`, a radius `ρ` and bounds `κ`, `B` there are
`ε > 0` and an order `N` such that the following holds along every bubbling-off history with caps
of non-negative scalar curvature that starts with `R ≥ -3/(2d)`. If `d ≤ ε t`, the normalised
volume drops by at most `ε` from `a t` to `t`, and `y` is the centre of an immersed coordinate
ball of radius `ρ` of points unscathed back to `a t`, in which the flow scaled by `t` has the
bounds `κ`, `B` up to the order `N`, then `g (t) / (4 (t + d))` has at `y` sectional curvature
within `1 / (k + 1)` of `-1` and derivatives of the curvature of order `1` to `k` that small. -/
theorem History.exists_hyperbolic_at {a ρ κ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hκ : 0 < κ) (B : ℕ → ℝ) (k : ℕ) :
    ∃ ε > 0, ∃ N : ℕ, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}
      [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] {d t : ℝ},
      H.IsBubblingOff P → H.CapsNonneg → 0 < d → H.first.HasScalBound d 0 →
      t ∈ Icc S.start S.finish → 0 < t → d ≤ ε * t →
      H.volumeAt (a * t) * (a * t + d) ^ (-(3 : ℝ) / 2) - S.volume t * (t + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      ∀ (y : S.space.carrier) (φ : Space 3 → S.space.carrier),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (Metric.ball 0 ρ) →
        (∀ z ∈ Metric.ball (0 : Space 3) ρ, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
        InjOn φ (Metric.closedBall 0 (ρ / 2)) → φ 0 = y →
        (∀ z ∈ Metric.ball (0 : Space 3) ρ, H.IsUnscathed (a * t) (φ z)) →
        (∀ z ∈ Metric.ball (0 : Space 3) ρ, ∀ v,
          κ * ‖v‖ ^ 2 ≤ t⁻¹ * pullback (S.metric t) φ z v v) →
        (∀ l ≤ N, ∀ z ∈ Metric.ball (0 : Space 3) ρ,
          ‖iteratedFDeriv ℝ l (fun w => t⁻¹ • pullback (S.metric t) φ w) z‖ ≤ B l) →
        (∀ r ∈ Icc a 1, ∀ z ∈ Metric.ball (0 : Space 3) ρ, ∀ l ≤ N,
          Coord.compSq (fun w => t⁻¹ • H.family φ (t * r) w)
            (Coord.covIter (fun w => t⁻¹ • H.family φ (t * r) w) l
              (Coord.ricComp fun w => t⁻¹ • H.family φ (t * r) w)) z ≤ B l) →
        Geometrisation.CurvatureMemOn (scaleMetric (S.metric t) (4 * (t + d))⁻¹) {y}
            (Icc (-1 - 1 / (k + 1)) (-1 + 1 / (k + 1))) ∧
          ∀ j, 1 ≤ j → j ≤ k →
            Global.derivSq (scaleMetric (S.metric t) (4 * (t + d))⁻¹) j y ≤ 1 / (k + 1) := by
  set δ : ℝ := 1 / (k + 1) with hδdef
  have hδ : 0 < δ := by positivity
  set η : ℝ := min (δ / 16) (δ / 8 ^ (2 + k)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε, N, hN⟩ := Coord.exists_defect_imp_hyperbolic (ρ := ρ) ha ha1 hρ hκ B hη k
  refine ⟨min ε (min (δ / 2) 1), lt_min hε (lt_min (half_pos hδ) one_pos), N, ?_⟩
  intro P S H _ _ d t hbo hcaps hd h0 ht ht0 hdt hdrop y φ hφ hinj hKinj hφ0 hun hlo hB hR
  have hdt' : d / t ≤ min ε (min (δ / 2) 1) := (div_le_iff₀ ht0).2 hdt
  simp only [le_min_iff] at hdt'
  obtain ⟨hdε, hdδ, hd1⟩ := hdt'
  set p := d / t with hp
  have hp0 : 0 < p := div_pos hd ht0
  set c := (4 * (1 + p))⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have hct : (4 * (t + d))⁻¹ = c * t⁻¹ := by
    rw [hcdef, hp]
    field_simp
  have hm : 0 < (4 * (t + d))⁻¹ := by positivity
  -- curvature and derivatives at the point
  have key : (∀ e ∈ atlas (Space 3) S.space.carrier, y ∈ e.source → ∀ u v,
        LinearIndependent ℝ ![u, v] → |sectionalCurvature
          (chartMetric (scaleMetric (S.metric t) (4 * (t + d))⁻¹).inner e) (e y) u v + 1| ≤ δ) ∧
      ∀ j, 1 ≤ j → j ≤ k →
        Global.derivSq (scaleMetric (S.metric t) (4 * (t + d))⁻¹) j y ≤ δ := by
    set U := Metric.ball (0 : Space 3) ρ
    have hU : IsOpen U := Metric.isOpen_ball
    have h0U : (0 : Space 3) ∈ U := Metric.mem_ball_self hρ
    have hat : a * t ≤ t := mul_le_of_le_one_left ht0.le ha1.le
    have hfam := (hbo.isFlowOn_family hU hφ hinj hun).scale (J := Icc a 1) ht0 fun r hr =>
      ⟨by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hr.1 ht0.le,
        (mul_le_of_le_one_right ht0.le hr.2).trans ht.2⟩
    set G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ :=
      fun r z => t⁻¹ • H.family φ (max (a * t) (t * r)) z with hG
    have hmax : ∀ r ∈ Icc a 1, max (a * t) (t * r) = t * r := fun r hr =>
      max_eq_right (by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hr.1 ht0.le)
    have hG1 : G 1 = fun z => t⁻¹ • pullback (S.metric t) φ z := by
      funext z
      simp only [hG, mul_one, max_eq_right hat, H.family_eq_of_start_le ht.1]
    have hKU : Metric.closedBall (0 : Space 3) (ρ / 2) ⊆ U :=
      Metric.closedBall_subset_ball (half_lt_self hρ)
    have hscalG : ∀ r ∈ Icc a 1, ∀ z ∈ U,
        Coord.scal (G r) z = t * Coord.scal (H.family φ (t * r)) z := by
      intro r hr z hz
      have hf := (hbo.isFlowOn_family hU hφ hinj hun).isMetricOn (t * r)
      simp only [hG, hmax r hr] at hf ⊢
      rw [hf.scal_const_smul hz (inv_pos.2 ht0), inv_inv]
    have hbound := hN G p (by rwa [abs_of_pos hp0]) hfam
      (fun z hz v => by rw [hG1]; simpa using hlo z hz v)
      (fun l hl z hz => by rw [hG1]; exact hB l hl z hz)
      (fun r hr z hz l hl => by simp only [hG, hmax r hr]; exact hR r hr z hz l hl) ?_ ?_
    · obtain ⟨hsec, hder⟩ := hbound
      have hmp := isMetricOn_pullback_of_injective_mfderiv (S.metric t) hU hφ hinj
      have hm1 : IsMetricOn (G 1) U := hfam.isMetricOn 1
      have hsc : scaleMetric (S.metric t) (4 * (t + d))⁻¹ =
          scaleMetric (S.metric t) (c * t⁻¹) := by rw [hct]
      refine ⟨fun e he hye u v huv => ?_, fun j hj hjk => ?_⟩
      · subst hφ0
        obtain ⟨hτ, hpn⟩ := pullsBackNear_pullback_of_contMDiffOn (S.metric t) hU hφ h0U he hye
        have hinjτ := injective_fderiv_of_pullsBack hmp h0U hpn
        have hsurj : Function.Surjective (fderiv ℝ (e ∘ φ) 0) :=
          LinearMap.surjective_of_injective (f := (fderiv ℝ (e ∘ φ) 0).toLinearMap) hinjτ
        obtain ⟨u', rfl⟩ := hsurj u
        obtain ⟨v', rfl⟩ := hsurj v
        have huv' : LinearIndependent ℝ ![u', v'] := by
          refine LinearIndependent.pair_iff.2 fun r s h => LinearIndependent.pair_iff.1 huv r s ?_
          rw [← map_smul, ← map_smul, ← map_add, h, map_zero]
        have hm' := isMetricOn_chartMetric (S.metric t) he
        have hy' : e (φ 0) ∈ e.target := e.map_source hye
        rw [show chartMetric (scaleMetric (S.metric t) (4 * (t + d))⁻¹).inner e =
          fun z => (4 * (t + d))⁻¹ • chartMetric (S.metric t).inner e z from
            funext fun z => chartMetric_scaleMetric hm e z,
          hm'.sectionalCurvature_smul hy' hm, show (e (φ 0)) = (e ∘ φ) 0 from rfl]
        rw [sectionalCurvature_pullback hmp hm' h0U hy'
          (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hpn]
        have h1 := hsec u' v' huv'
        rw [hG1, hmp.sectionalCurvature_smul h0U (inv_pos.2 ht0)] at h1
        have hse : ∀ s : ℝ, (4 * (t + d))⁻¹⁻¹ * s + 1 =
            4 * (1 + p) * (t⁻¹⁻¹ * s + 1 / (4 * 1)) - p := fun s => by
          rw [hp]
          field_simp
          ring
        rw [hse]
        set q := t⁻¹⁻¹ * sectionalCurvature (pullback (S.metric t) φ) 0 u' v' + 1 / (4 * 1)
        calc |4 * (1 + p) * q - p| ≤ |4 * (1 + p) * q| + |p| := abs_sub _ _
          _ = 4 * (1 + p) * |q| + p := by
              rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 * (1 + p) by positivity), abs_of_pos hp0]
          _ ≤ 8 * (δ / 16) + δ / 2 := by
              refine add_le_add (mul_le_mul (by linarith) (h1.le.trans (min_le_left _ _))
                (abs_nonneg _) (by norm_num)) hdδ
          _ = δ := by ring
      · subst hφ0
        have he := chart_mem_atlas (Space 3) (φ 0)
        have hye := mem_chart_source (Space 3) (φ 0)
        obtain ⟨hτ, hpn⟩ := pullsBackNear_pullback_of_contMDiffOn (S.metric t) hU hφ h0U he hye
        have hm' := isMetricOn_chartMetric (S.metric t) he
        have hd0 : Coord.derivSq (G 1) j 0 =
            (t⁻¹ ^ (2 + j))⁻¹ * Global.derivSq (S.metric t) j (φ 0) := by
          rw [hG1, Coord.derivSq_smul (inv_pos.2 ht0) hmp h0U,
            Coord.derivSq_pullback hmp hm' h0U ((chartAt (Space 3) (φ 0)).map_source hye)
              (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hpn]
          rfl
        rw [hsc, Global.derivSq_scaleMetric (by positivity), mul_pow, mul_inv, mul_assoc, ← hd0]
        have hcj : (c ^ (2 + j))⁻¹ ≤ 8 ^ (2 + k) := by
          rw [← inv_pow, hcdef, inv_inv]
          exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have hdj := (hder j hj hjk).trans (min_le_right _ _)
        calc (c ^ (2 + j))⁻¹ * Coord.derivSq (G 1) j 0
            ≤ (c ^ (2 + j))⁻¹ * (δ / 8 ^ (2 + k)) :=
              mul_le_mul_of_nonneg_left hdj (by positivity)
          _ ≤ 8 ^ (2 + k) * (δ / 8 ^ (2 + k)) :=
              mul_le_mul_of_nonneg_right hcj (by positivity)
          _ = δ := by field_simp
    · intro r hr z hz
      rw [hscalG r hr z (hKU hz)]
      have hr0 : 0 < r := ha.trans_le hr.1
      have hb := History.IsBubblingOff.neg_div_le_scal_family hd hbo hcaps h0 hU hφ hinj
        (mul_nonneg ha.le ht0.le) (by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hr.1 ht0.le)
        ((mul_le_of_le_one_right ht0.le hr.2).trans ht.2) hun z (hKU hz)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb ht0.le)
      rw [hp]
      field_simp
    · refine le_trans ?_ ((History.setIntegral_rescaled_defect_le hd hbo hcaps h0 hU hφ hinj
        (isCompact_closedBall _ _) hKU hKinj (a := a) (b := 1) (T := t) ha ha1 ht0
        (by rwa [mul_one]) (by rwa [mul_comm]) ).trans ?_)
      · exact le_of_eq (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_closedBall)
          fun q hq => by simp only [Coord.normalisedDefect, hG, hmax q.1 hq.1, hp])
      · rw [mul_comm t a, mul_one]
        exact hdrop.trans (min_le_left _ _)
  refine ⟨fun z hz e he hye u v huv => ?_, key.2⟩
  rw [mem_singleton_iff.1 hz] at hye ⊢
  have h := abs_le.1 (key.1 e he hye u v huv)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Surgery

end Riemannian

end
