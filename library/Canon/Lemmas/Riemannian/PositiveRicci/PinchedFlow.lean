/-
A Ricci flow from a metric of positive Ricci curvature is pinched.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ImprovedPinching
import Canon.Lemmas.Riemannian.PositiveRicci.RicciPinching
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# Positive Ricci curvature gives a pinched flow

* `Riemannian.scal_pos_of_hasPositiveRicciCurvature`: positive Ricci curvature gives `R > 0`.
* `Riemannian.IsRicciFlowOn.le_scal`: a positive lower bound of the scalar curvature is preserved.
* `Riemannian.exists_isPinchedFlow`: a Ricci flow on a closed three-manifold that starts at a
  metric of positive Ricci curvature satisfies `Riemannian.Global.IsPinchedFlow`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Positive Ricci curvature gives positive scalar curvature. -/
theorem scal_pos_of_hasPositiveRicciCurvature
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (hh : HasPositiveRicciCurvature h) (x : M) :
    0 < Global.scal h x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hy := Global.chartPt_mem (n := 3) x
  have hm : IsMetricOn (Global.chartG h x) (chartAt (EuclideanSpace ℝ (Fin 3)) x).target :=
    isMetricOn_chartMetric h he
  obtain ⟨P, d, hP, hd⟩ := ThreeDim.exists_ricci_frame hm hy
  have hpos : ∀ i, 0 < d i := fun i => by
    have h1 := Coord.apply_column (g := Global.chartG h x) (y := Global.chartPt x) P i i
    rw [hP, Matrix.one_apply_eq] at h1
    have h2 := Coord.ricci_column hm hy P i i
    rw [hd, Matrix.diagonal_apply_eq] at h2
    rw [← h2]
    refine hh x _ fun h0 => ?_
    rw [show Coord.column P i = 0 from h0] at h1
    simp at h1
  show 0 < Coord.scal (Global.chartG h x) (Global.chartPt x)
  have h1 := ThreeDim.trace_pow_inv_mul hP hd 1
  rw [pow_one] at h1
  rw [Coord.scal_eq_trace hm hy, h1]
  exact Finset.sum_pos (fun i _ => by simpa using hpos i) Finset.univ_nonempty

variable [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T : ℝ}

/-- A positive lower bound of the scalar curvature is preserved by the Ricci flow. -/
theorem IsRicciFlowOn.le_scal (hg : IsRicciFlowOn g (Ico 0 T)) {ρ : ℝ}
    (h0 : ∀ x, ρ ≤ Global.scal (g 0) x) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    ρ ≤ Global.scal (g t) x := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  refine MaximumPrinciple.le_of_nonneg (u := fun s x => Global.scal (g s) x)
    (u' := fun s x => Global.lap (g s) (Global.scal (g s)) x + 2 * Global.ricNormSq (g s) x)
    (a := 0) (b := t) (hg.continuousOn_scal.mono (prod_mono hsub subset_rfl))
    (fun s hs x => (hg.hasDerivWithinAt_scal (hsub ⟨hs.1.le, hs.2⟩) x).mono
      fun r hr => hsub ⟨hr.1, hr.2.trans hs.2⟩)
    (fun s _ x hx => ?_) h0 (right_mem_Icc.2 ht.1) x
  have := Global.le_deriv_scal_of_isMin (g s) (n := 3) (by norm_num)
    ((Global.contMDiff_scal (g s) x).of_le (WithTop.coe_le_coe.2 le_top)) hx
  exact le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) this

/-- **A Ricci flow starting at positive Ricci curvature is pinched.** -/
theorem exists_isPinchedFlow [Nonempty M] (hg : IsRicciFlowOn g (Ico 0 T)) (hT : 0 < T)
    (h0 : HasPositiveRicciCurvature (g 0)) : ∃ ρ d C, Global.IsPinchedFlow g T ρ d C := by
  have h00 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hscal0 := scal_pos_of_hasPositiveRicciCurvature h0
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (Global.contMDiff_scal (g 0)).continuous.continuousOn
  have hmin : ∀ x, Global.scal (g 0) x₀ ≤ Global.scal (g 0) x := fun x => hx₀ (mem_univ x)
  have hR : ∀ t ∈ Ico 0 T, ∀ x, 0 < Global.scal (g t) x := fun t ht x =>
    (hscal0 x₀).trans_le (hg.le_scal hmin ht x)
  obtain ⟨ε, hε, hstrict⟩ : ∃ ε > 0, ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
      ε * Global.scal (g 0) x * (g 0).inner x v v < ricciTensor (g 0) x v v := by
    have h := Global.eventually_forall_lt_ricciTensor (fun _ : ℝ => g 0) id (S := univ)
      (p₀ := 0) (fun e he i j => ?_) (mem_univ _) (fun x v hv => by simpa using h0 x v hv)
    · rw [nhdsWithin_univ] at h
      obtain ⟨ε, hε, hε'⟩ := ((eventually_nhdsWithin_of_forall (a := (0 : ℝ)) (s := Ioi 0)
        fun s hs => hs).and (h.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨ε, hε, hε'⟩
    · have hm := hg.isMetricFamilyOn_chart he
      have h1 := Coord.contDiffOn_ric (hm.isMetricOn 0 h00) i j
      have h2 := Coord.contDiffOn_scal (hm.isMetricOn 0 h00)
      have h3 := Coord.contDiffOn_gram (hm.isMetricOn 0 h00) i j
      exact (h1.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2).sub
        ((continuous_fst.continuousOn.mul
          (h2.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)).mul
          (h3.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2))
  set ε' := ε * Real.exp (-T)
  have hε' : 0 < ε' := mul_pos hε (Real.exp_pos _)
  have hpinch : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      ε' * Global.scal (g t) x * (g t).inner x v v ≤ ricciTensor (g t) x v v := fun t ht x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · have : ricciTensor (g t) x 0 0 = 0 := by
        refine (Coord.ricci_eq_sum_ric (isMetricOn_chartMetric (g t)
          (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x)) (Global.chartPt_mem x) _ _).trans ?_
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          mul_eq_zero_of_left (mul_eq_zero_of_left rfl _) _
      simp [this]
    · refine le_trans ?_ (hg.lt_ricciTensor hR hε hstrict ht x v hv).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg ht.2.le)) hε.le) (hR t ht x).le)
        ((g t).pos x v hv).le
  set δ := min (1 / 2) (3 * ε' ^ 2)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (((Global.contMDiff_tfSq (g 0)).continuous.div
      ((Global.contMDiff_scal (g 0)).continuous.rpow_const
        fun x => Or.inl (hscal0 x).ne') fun x => (Real.rpow_pos_of_pos (hscal0 x) _).ne')
      ).continuousOn
  set C₀ := Global.tfSq (g 0) x₁ / Global.scal (g 0) x₁ ^ (2 - δ)
  have hC₀ : ∀ x, Global.tfSq (g 0) x ≤ C₀ * Global.scal (g 0) x ^ (2 - δ) := fun x =>
    (div_le_iff₀ (Real.rpow_pos_of_pos (hscal0 x) _)).1 (hx₁ (mem_univ x))
  have hnn : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      0 ≤ ricciTensor (g t) x v v := fun t ht x v => by
    refine le_trans ?_ (hpinch t ht x v)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (mul_pos (mul_pos hε' (hR t ht x)) ((g t).pos x v hv)).le
  refine ⟨Global.scal (g 0) x₀, δ, max C₀ (√3), ⟨hg, hscal0 x₀,
    lt_min (by norm_num) (by positivity), min_le_left _ _, fun t ht x => hg.le_scal hmin ht x,
    hnn, fun t ht x => ?_, fun t ht x => ?_⟩⟩
  · refine (Global.tfSq_le_mul_rpow hg hR hε'.le (le_min (by norm_num) (by positivity))
      ((min_le_left _ _).trans (by norm_num)) (min_le_right _ _) hpinch hC₀ ht x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hR t ht x).le _)
  · have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
    rw [curvatureNorm_eq_sqrt (g t) he (mem_chart_source _ x)]
    have h := ThreeDim.curvatureNormSq_le (isMetricOn_chartMetric (g t) he)
      (Global.chartPt_mem x) fun v => hnn t ht x v
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [show Coord.scal (chartMetric (g t).inner (chartAt (EuclideanSpace ℝ (Fin 3)) x))
      (Global.chartPt x) = Global.scal (g t) x from rfl, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (hR t ht x).le]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hR t ht x).le

end Riemannian
