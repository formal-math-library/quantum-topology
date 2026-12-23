/-
Flows in coordinates of small defect are almost hyperbolic.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CurvatureNear
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit
import Canon.Lemmas.Riemannian.ThreeDim.FirstDerivative

/-!
# Rigidity of the defect in coordinates

* `Riemannian.Coord.IsFlowOn.ric_eq_of_scal_eq`: a flow in dimension three with `R = -3 / (2 t)`
  has `Ric = -g / (2 t)`, up to the final time.
* `Riemannian.Coord.derivSq_eq_zero_of_ric_eq`: an Einstein metric in dimension three has
  `∇^k Rm = 0` for `k ≥ 1`.
* `Riemannian.Coord.exists_defect_imp_hyperbolic`: a flow on `[a, b] × ball` of bounded geometry
  with `R ≥ -3/(2(t+d))`, `d` small and a small space-time integral of the defect has at the
  centre at time `b` sectional curvature near `-1/(4b)` and small derivatives of the curvature.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian.Coord

variable {a b : ℝ} {U V : Set (Space 3)}

/-- A flow with `R = -3 / (2 t)` on an open set is Einstein there, up to the final time. -/
theorem IsFlowOn.ric_eq_of_scal_eq {H : ℝ → Space 3 → Form 3} (hH : IsFlowOn H (Icc a b) U)
    (ha : 0 < a) (hab : a < b) (hV : IsOpen V) (hVU : V ⊆ U)
    (hR : ∀ t ∈ Ioo a b, ∀ y ∈ V, scal (H t) y = -3 / (2 * t)) {t : ℝ} (ht : t ∈ Ioc a b)
    {y : Space 3} (hy : y ∈ V) :
    scal (H t) y = -3 / (2 * t) ∧
      ∀ p q, ric (H t) p q y = -1 / (2 * t) * gram (H t) y p q := by
  have hI : (Icc a b).OrdConnected := ordConnected_Icc
  have hI' : (Icc a b).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne
  have hF := hH.isMetricFamilyOn hI hI'
  have hyU := hVU hy
  have hint : ∀ s ∈ Ioo a b, ∀ p q, ric (H s) p q y = -1 / (2 * s) * gram (H s) y p q := by
    intro s hs p q
    have hs0 : 0 < s := ha.trans hs.1
    have hm := hH.isMetricOn s
    have hlap : lap (H s) (scal (H s)) y = 0 := by
      rw [lap, Finset.sum_eq_zero]
      intro i _
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : ∀ k, ∀ᶠ z in 𝓝 y, pd k (scal (H s)) z = 0 := fun k => by
        filter_upwards [hV.mem_nhds hy] with z hz
        rw [pd_congr (show scal (H s) =ᶠ[𝓝 z] fun _ => -3 / (2 * s) from
          eventually_of_mem (hV.mem_nhds hz) fun w hw => hR s hs w hw)]
        simp [pd]
      rw [hess, cov1, pd_congr (hz j),
        Finset.sum_eq_zero fun k _ => by rw [(hz k).self_of_nhds, mul_zero]]
      simp [pd]
    have h1 := ((hH.hasDerivWithinAt_scal hI hI' (Ioo_subset_Icc_self hs) hyU).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
    have h2 : HasDerivAt (fun r : ℝ => -3 / (2 * r)) (3 / (2 * s ^ 2)) s := by
      refine ((hasDerivAt_const s (-3 : ℝ)).div ((hasDerivAt_id s).const_mul 2)
        (by simp [hs0.ne'])).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have h3 := (h1.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun r hr => (hR r hr y hy).symm)).unique h2
    rw [hlap, zero_add] at h3
    have hsq : (∑ i, ∑ j, ginv (H s) i j y * ric (H s) i j y) ^ 2 =
        ((3 : ℕ) : ℝ) * tensorInner (H s) (ric (H s)) (ric (H s)) y := by
      rw [← scal, hR s hs y hy, show tensorInner (H s) (ric (H s)) (ric (H s)) y =
        3 / (2 * s ^ 2) / 2 from by linarith]
      push_cast
      field_simp
    rw [eq_of_sq_trace_eq hm hyU (ric (H s)) hsq p q, ← scal, hR s hs y hy]
    push_cast
    field_simp
  have hext : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc a b) → ContinuousOn g (Ioc a b) →
      EqOn f g (Ioo a b) → f t = g t := fun {f g} hf hg h =>
    h.of_subset_closure (hf.mono Ioc_subset_Icc_self) hg Ioo_subset_Ioc_self
      (by rw [closure_Ioo hab.ne]; exact Ioc_subset_Icc_self) ht
  have hsl : ∀ {f : ℝ × Space 3 → ℝ}, ContDiffOn ℝ ∞ f (Icc a b ×ˢ U) →
      ContinuousOn (fun s => f (s, y)) (Icc a b) := fun hf =>
    hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hyU⟩
  have hinv : ∀ c : ℝ, ContinuousOn (fun s : ℝ => c / (2 * s)) (Ioc a b) := fun c =>
    continuousOn_const.div (by fun_prop) fun s hs => mul_ne_zero two_ne_zero (ha.trans hs.1).ne'
  exact ⟨hext (hsl hF.contDiffOn_scal) (hinv _) fun s hs => hR s hs y hy, fun p q =>
    hext (hsl (hF.contDiffOn_ric p q))
      ((hinv _).mul ((hsl (hF.contDiffOn_gram p q)).mono Ioc_subset_Icc_self))
      fun s hs => hint s hs p q⟩

variable {g : Space 3 → Form 3} {c : ℝ}

/-- An Einstein metric in dimension three has parallel curvature. -/
theorem covIter_rmComp_eq_zero_of_ric_eq (hg : IsMetricOn g U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hric : ∀ y ∈ V, ∀ p q, ric g p q y = c * gram g y p q)
    (hscal : ∀ y ∈ V, scal g y = 3 * c) :
    ∀ (k : ℕ) (i : Fin (4 + (k + 1)) → Fin 3), ∀ y ∈ V, covIter g (k + 1) (rmComp g) i y = 0 := by
  intro k
  induction k with
  | zero =>
    intro i y hy
    have hs : ∀ e, pd e (scal g) y = 0 := fun e => by
      rw [pd_congr (show scal g =ᶠ[𝓝 y] fun _ => 3 * c from
        eventually_of_mem (hV.mem_nhds hy) hscal)]
      simp [pd]
    have hr : ∀ e p q, cov2 g (ric g) e p q y = 0 := fun e p q => by
      have h0 := cov2_gram hg (hVU hy) e p q
      rw [cov2] at h0
      rw [cov2, pd_congr (show ric g p q =ᶠ[𝓝 y] fun z => c * gram g z p q from
        eventually_of_mem (hV.mem_nhds hy) fun z hz => hric z hz p q),
        pd_const_mul (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg p q) (hVU hy))]
      simp only [hric y hy, mul_left_comm _ c, ← Finset.mul_sum, ← mul_sub, h0, mul_zero]
    show cov g (rmComp g) i y = 0
    rw [ThreeDim.cov_rmComp_eq hg (hVU hy)]
    simp [hs, hr]
  | succ k ih =>
    intro i y hy
    show cov g (covIter g (k + 1) (rmComp g)) i y = 0
    rw [cov, pd_congr (show covIter g (k + 1) (rmComp g) (Fin.tail i) =ᶠ[𝓝 y] fun _ => 0 from
      eventually_of_mem (hV.mem_nhds hy) (ih _))]
    simp [pd, fun j => ih j y hy]

/-- An Einstein metric in dimension three has `|∇^k Rm|² = 0` for `k ≥ 1`. -/
theorem derivSq_eq_zero_of_ric_eq (hg : IsMetricOn g U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hric : ∀ y ∈ V, ∀ p q, ric g p q y = c * gram g y p q)
    (hscal : ∀ y ∈ V, scal g y = 3 * c) {k : ℕ} (hk : 1 ≤ k) {y : Space 3} (hy : y ∈ V) :
    derivSq g k y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [derivSq, compSq, compInner,
    fun i => covIter_rmComp_eq_zero_of_ric_eq hg hV hVU hric hscal k i y hy]

/-- An Einstein metric in dimension three has constant sectional curvature at each point. -/
theorem sectionalCurvature_eq_of_ric_eq (hg : IsMetricOn g U) {y : Space 3} (hy : y ∈ U)
    (hric : ∀ p q, ric g p q y = c * gram g y p q) {u v : Space 3}
    (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature g y u v = c / 2 :=
  hg.sectionalCurvature_eq_of_ricci_eq hy (fun w => by
    rw [ricci_eq_sum_ric hg hy, bilin_eq_sum (g y)]
    simp only [hric, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : g y (vec i) w = ∑ j, w j * g y (vec i) (vec j) := by
      conv_lhs => rw [← sum_smul_vec w]
      simp
    rw [hv, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [gram, Matrix.of_apply]; ring) huv

/-- **Small defect makes almost hyperbolic.** For flows on `[a, b] × ball 0 ρ` with bounded
geometry up to a large enough order `N` and `R ≥ -3 / (2 (t + d))`: if `d` and the space-time
integral of the defect over the concentric ball of half the radius are small, then at the centre
at time `b` the sectional curvature is near `-1 / (4 b)` and the derivatives of the curvature are
small. -/
theorem exists_defect_imp_hyperbolic {ρ κ η : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ)
    (hκ : 0 < κ) (B : ℕ → ℝ) (hη : 0 < η) (m : ℕ) :
    ∃ ε > 0, ∃ N : ℕ, ∀ (G : ℝ → Space 3 → Form 3) (d : ℝ), |d| ≤ ε →
      IsFlowOn G (Icc a b) (Metric.ball 0 ρ) →
      (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ v, κ * ‖v‖ ^ 2 ≤ G b y v v) →
      (∀ l ≤ N, ∀ y ∈ Metric.ball (0 : Space 3) ρ, ‖iteratedFDeriv ℝ l (G b) y‖ ≤ B l) →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ l ≤ N,
        compSq (G t) (covIter (G t) l (ricComp (G t))) y ≤ B l) →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : Space 3) (ρ / 2),
        -3 / (2 * (t + d)) ≤ scal (G t) y) →
      ∫ p in Icc a b ×ˢ Metric.closedBall (0 : Space 3) (ρ / 2), normalisedDefect G d p ≤ ε →
      (∀ u v, LinearIndependent ℝ ![u, v] →
        |sectionalCurvature (G b) 0 u v + 1 / (4 * b)| < η) ∧
        ∀ k, 1 ≤ k → k ≤ m → derivSq (G b) k 0 ≤ η := by
  by_contra! hcon
  have hseq : ∀ j : ℕ, 0 < (1 : ℝ) / (j + 1) := fun j => by positivity
  choose G d hd hG hlo hB hRic hlow hint hfail using fun j : ℕ => hcon (1 / (j + 1)) (hseq j) j
  set U := Metric.ball (0 : Space 3) ρ
  set K := Metric.closedBall (0 : Space 3) (ρ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := Metric.closedBall_subset_ball (half_lt_self hρ)
  have hI' : (Icc a b).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne
  obtain ⟨φ, H, hφ, hH, hu⟩ := IsFlowOn.exists_subseq_tendsto (G := G) (U := U) (I := Icc a b)
    (t₀ := b) ordConnected_Icc hI' Metric.isOpen_ball
    (fun c T _ hsub => Eventually.of_forall fun j => (hG j).mono hsub) (right_mem_Icc.2 hab.le)
    (fun S hS _ => ⟨κ, hκ, Eventually.of_forall fun j y hy => hlo j y (hS hy)⟩)
    (fun S hS _ l => ⟨B l, (eventually_ge_atTop l).mono fun j hj y hy => hB j l hj y (hS hy)⟩)
    fun c T hsub S hS _ l =>
      ⟨B l, (eventually_ge_atTop l).mono fun j hj t ht y hy => hRic j t (hsub ht) y (hS hy) l hj⟩
  have hnear : ∀ t ∈ Icc a b, ∀ y ∈ U,
      TendstoNear (atTop ×ˢ 𝓝[Icc a b] t) (fun q : ℕ × ℝ => G (φ q.1) q.2) (H t) y :=
    fun t ht y hy => (SmoothLimit.tendstoNear_slices (f := fun j => G (φ j)) ordConnected_Icc hI'
      Metric.isOpen_ball (fun c T _ hsub => Eventually.of_forall fun j => ((hG (φ j)).mono hsub).contDiffOn)
      (fun s _ => (hH.isMetricOn s).contDiffOn)
      (fun l => (SmoothLimit.contDiffOn_iteratedFDeriv_slice
        (uniqueDiffOn_Icc hab) Metric.isOpen_ball hH.contDiffOn l).continuousOn) hu ht hy).1
  have hjoint : ∀ {f : ℕ × ℝ → Space 3 → ℝ} {f₀ : Space 3 → ℝ} {p : ℝ × Space 3},
      TendstoNear (atTop ×ˢ 𝓝[Icc a b] p.1) f f₀ p.2 →
      Tendsto (fun q : ℕ × ℝ × Space 3 => f (q.1, q.2.1) q.2.2)
        (atTop ×ˢ 𝓝[Icc a b ×ˢ K] p) (𝓝 (f₀ p.2)) := fun {f f₀ p} h => by
    refine h.tendsto_prod.comp (f := fun q : ℕ × ℝ × Space 3 => ((q.1, q.2.1), q.2.2)) ?_
    rw [nhdsWithin_prod_eq]
    exact (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).prodMk
      (tendsto_snd.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds)
  have hmet : ∀ {l : Filter (ℕ × ℝ)}, ∀ᶠ q in l, IsMetricOn (G (φ q.1) q.2) U :=
    Eventually.of_forall fun q => (hG (φ q.1)).isMetricOn q.2
  have hFH := hH.isMetricFamilyOn ordConnected_Icc hI'
  have hsub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ U := prod_mono subset_rfl hKU
  have hd0 : Tendsto (fun j => d (φ j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      hφ.tendsto_atTop)
    simpa using hd (φ j)
  have hscal : ∀ t ∈ Ioo a b, ∀ y ∈ Metric.ball (0 : Space 3) (ρ / 2), scal (H t) y = -3 / (2 * t) := by
    intro t ht y hy
    refine (scal_limit_eq_of_tendsto_setIntegral (n := 3) (l := atTop) ha
      (d := fun j => d (φ j)) (G := fun j p => G (φ j) p.1 p.2)
      (r := fun j p => scal (G (φ j) p.1) p.2) (G₀ := fun p => H p.1 p.2)
      (R := fun p => scal (H p.1) p.2) hK ?_ hd0 ?_ (hH.contDiffOn.continuousOn.mono hsub)
      (hFH.contDiffOn_scal.continuousOn.mono hsub) ?_ ?_ (fun p hp => ?_) ht (y := y)
      (by rw [interior_closedBall _ (half_pos hρ).ne']; exact hy)).trans (by norm_num)
    · refine Eventually.of_forall fun j => ⟨(hG (φ j)).contDiffOn.continuousOn.mono hsub,
        ((hG (φ j)).isMetricFamilyOn ordConnected_Icc hI').contDiffOn_scal.continuousOn.mono hsub,
        fun p hp => ?_⟩
      simpa using hlow (φ j) p.1 hp.1 p.2 hp.2
    · have hpos : ∀ᶠ j in atTop, 0 < a + d (φ j) :=
        (tendsto_const_nhds.add hd0).eventually_const_lt (by linarith)
      refine squeeze_zero' ?_ (Eventually.of_forall fun j => hint (φ j))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      filter_upwards [hpos] with j hj
      refine setIntegral_nonneg (isCompact_Icc.prod hK).measurableSet fun p hp => ?_
      have h1 := hlow (φ j) p.1 hp.1 p.2 hp.2
      rw [neg_div] at h1
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by push_cast; linarith))
        (Real.rpow_nonneg (by linarith [hp.1.1]) _)
    · intro p hp
      refine (hnear p.1 hp.1 p.2 (hKU hp.2)).tendsto_prod.comp
        (f := fun q : ℕ × ℝ × Space 3 => ((q.1, q.2.1), q.2.2)) ?_
      rw [nhdsWithin_prod_eq]
      exact (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).prodMk
        (tendsto_snd.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds)
    · exact fun p hp => hjoint (tendstoNear_scal (hnear p.1 hp.1 p.2 (hKU hp.2)) hmet
        (hH.isMetricOn p.1) (hKU hp.2))
    · exact (ENNReal.ofReal_pos.2 (volDensity_pos (hH.isMetricOn p.1) (hKU hp.2))).ne'
  have hball : Metric.ball (0 : Space 3) (ρ / 2) ⊆ U := Metric.ball_subset_ball (half_le_self hρ.le)
  have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) (ρ / 2) := Metric.mem_ball_self (half_pos hρ)
  have hE := fun y (hy : y ∈ Metric.ball (0 : Space 3) (ρ / 2)) =>
    hH.ric_eq_of_scal_eq ha hab Metric.isOpen_ball hball hscal (right_mem_Ioc.2 hab) hy
  have hσ : Tendsto (fun j : ℕ => (j, b)) atTop (atTop ×ˢ 𝓝[Icc a b] b) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds, Eventually.of_forall fun _ => right_mem_Icc.2 hab.le⟩)
  have hb' : TendstoNear atTop (fun j => G (φ j) b) (H b) 0 :=
    (hnear b (right_mem_Icc.2 hab.le) 0 (hball h0)).comp_tendsto hσ
      (Eventually.of_forall fun _ => rfl)
  have hmb : ∀ᶠ j in atTop, IsMetricOn (G (φ j) b) U :=
    Eventually.of_forall fun j => (hG (φ j)).isMetricOn b
  have hjet : Tendsto (fun j => metricJet2 (G (φ j) b) 0) atTop (𝓝 (metricJet2 (H b) 0)) := by
    have hx : Tendsto (fun j : ℕ => (j, (0 : Space 3))) atTop (atTop ×ˢ 𝓝 0) :=
      tendsto_id.prodMk tendsto_const_nhds
    exact (hb'.tendsto_prod.comp hx).prodMk_nhds
      ((hb'.fderiv.tendsto_prod.comp hx).prodMk_nhds (hb'.fderiv.fderiv.tendsto_prod.comp hx))
  have hsec := eventually_abs_sectionalCurvature_sub_lt hmb (hH.isMetricOn b) (hball h0) hjet
    (fun u v huv => sectionalCurvature_eq_of_ric_eq (hH.isMetricOn b) (hball h0) (hE 0 h0).2 huv) hη
  have hder : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc 1 m, derivSq (G (φ j) b) k 0 < η := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    have hz : derivSq (H b) k 0 = 0 := derivSq_eq_zero_of_ric_eq (hH.isMetricOn b) Metric.isOpen_ball
      hball (fun y hy => (hE y hy).2) (fun y hy => by rw [(hE y hy).1]; ring)
      (Finset.mem_Icc.1 hk).1 h0
    have ht := (tendstoNear_derivSq hb' hmb (hH.isMetricOn b) (hball h0) k).tendsto_prod.comp
      (tendsto_id.prodMk tendsto_const_nhds : Tendsto (fun j : ℕ => (j, (0 : Space 3))) atTop _)
    rw [hz] at ht
    exact ht.eventually_lt_const hη
  obtain ⟨j, hj1, hj2⟩ := (hsec.and hder).exists
  obtain ⟨k, hk1, hk2, hk⟩ := hfail (φ j) fun u v huv => by
    refine lt_of_le_of_lt (le_of_eq ?_) (hj1 u v huv)
    congr 1
    field_simp
    ring
  exact (hj2 k (Finset.mem_Icc.2 ⟨hk1, hk2⟩)).not_ge hk.le

end Riemannian.Coord

end
