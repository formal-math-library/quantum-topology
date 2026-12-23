/-
The trace Harnack inequality of complete flows of bounded curvature, ancient ones among them.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.Surgery.Harnack.Complete
import Canon.Lemmas.Riemannian.Surgery.Harnack.RicciTrace
import Canon.Lemmas.Riemannian.Surgery.Shi.BallEstimate

/-!
# Ancient flows of bounded nonnegative curvature operator

* `Riemannian.Global.exists_derivSq_le_of_isComplete`: a bound of the curvature of a complete flow
  during a time bounds its derivatives at the end of it.
* `Riemannian.Global.trace_harnack_of_nonneg`: during a time interval `[a, b]`,
  `∂R + R / (t - a) + 2 ⟨dR, V⟩ + 2 Ric(V, V) ≥ 0`.
* `Riemannian.Global.trace_harnack_of_ancient`: **for an ancient flow of complete metrics of
  bounded nonnegative curvature operator `∂R + 2 ⟨dR, V⟩ + 2 Ric(V, V) ≥ 0`**, the term `R / t`
  disappearing as the first time tends to `-∞`.
* `Riemannian.Global.gradInner_scal_le_of_ancient`: so `|dR|² ≤ R ∂R`.
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter TensorCalc
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Global

/-- **Derivative bounds of a complete flow**: a bound of `|Rm|` during a time `τ` bounds all
`|∇ʲRm|`, `j ≤ k`, at the end of it. -/
theorem exists_derivSq_le_of_isComplete (n : ℕ) (B : ℝ) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∃ C, ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a : ℝ),
      IsRicciFlowOn g (Icc a (a + τ)) → IsComplete (g a) →
      (∀ t ∈ Icc a (a + τ), ∀ x, derivSq (g t) 0 x ≤ B) →
      ∀ j ≤ k, ∀ x, derivSq (g (a + τ)) j x ≤ C := by
  obtain ⟨C, hC⟩ := Shi.exists_derivSq_le_ball n B hτ one_pos one_lt_two k
  refine ⟨C, fun {M} _ _ _ _ g a hg hc hB j hj x => ?_⟩
  set c := Real.exp (n * √B * τ)
  have hcpos : 0 < c := Real.exp_pos _
  refine hC g a x _ hg (isCompact_setOf_riemannianEDist_le (g a) hc x (c * 2)) (fun t ht z hz => ?_)
    (fun t ht z _ => hB t ht z) j hj x ?_
  · have hinner : ∀ w (v : TangentSpace (𝓡 n) w),
        (g a).inner w v v ≤ c ^ 2 * (g t).inner w v v := fun w v => by
      have hpos : 0 ≤ (g t).inner w v v := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact ((g t).pos w v hv).le
      refine (Shi.inner_le_exp_mul hg (fun r hr => hB r hr w) ht
        (left_mem_Icc.2 (le_add_of_nonneg_right hτ.le)) v).trans
        (mul_le_mul_of_nonneg_right ?_ hpos)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg B))) zero_le_two
    refine (riemannianEDist_le_mul_of_inner_le (g t) (g a) hcpos hinner x z).trans ?_
    rw [ENNReal.ofReal_mul hcpos.le]
    exact mul_le_mul' le_rfl hz.le
  · show _ < ENNReal.ofReal 1
    simp [riemannianEDist_self]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [PreconnectedSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {K : ℝ}

/-- **The trace Harnack inequality of a complete flow on an interval**: with a bounded nonnegative
curvature operator during `[a, b]`, `∂R + R / (t - a) + 2 ⟨dR, V⟩ + 2 Ric(V, V) ≥ 0` after the
time `a`, whatever the derivatives of the curvature at `a`. -/
theorem trace_harnack_of_nonneg {a b : ℝ} (hg : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, IsComplete (g t)) (hB : ∀ t ∈ Icc a b, ∀ x, curvatureNorm (g t) x ≤ K)
    (hop : ∀ t ∈ Icc a b, ∀ x, IsNonnegOperator (curvatureOperator (g t) x)) {t : ℝ}
    (ht : t ∈ Ioc a b) (x : M) (v : Fin n → ℝ) :
    0 ≤ lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x + scal (g t) x / (t - a) +
      2 * ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x) +
      2 * ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x) := by
  have hB0 : ∀ s ∈ Icc a b, ∀ z, derivSq (g s) 0 z ≤ K ^ 2 := fun s hs z => by
    have h := hB s hs z
    rw [curvatureNorm_eq_sqrt_derivSq_zero] at h
    calc derivSq (g s) 0 z = √(derivSq (g s) 0 z) ^ 2 := (Real.sq_sqrt (derivSq_nonneg _ 0 z)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  -- from a first time `a' > a`, by which the derivatives are bounded
  have key : ∀ a' ∈ Ioo a t, 0 ≤ lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x +
      scal (g t) x / (t - a') +
      2 * ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x) +
      2 * ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x) := by
    intro a' ha'
    obtain ⟨C, hC⟩ := exists_derivSq_le_of_isComplete n (K ^ 2) (sub_pos.2 ha'.1) 2
    have hder : ∀ s ∈ Icc a' t, ∀ z, ∀ k ≤ 2, derivSq (g s) k z ≤ C := fun s hs z k hk => by
      have hsub : Icc (s - (a' - a)) (s - (a' - a) + (a' - a)) ⊆ Icc a b := fun r hr =>
        ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2, ht.2]⟩
      have h := hC g (s - (a' - a)) (hg.mono hsub ordConnected_Icc (nontrivial_of_lt
        (left_mem_Icc.2 (by linarith [ha'.1])) (right_mem_Icc.2 (by linarith [ha'.1]))
        (by linarith [ha'.1])))
        (hc _ (hsub (left_mem_Icc.2 (by linarith [ha'.1])))) (fun r hr => hB0 r (hsub hr)) k hk z
      simpa using h
    set g' := fun s => g (s + a')
    have h0 : 0 < t - a' := sub_pos.2 ha'.2
    have hg' : IsRicciFlowOn g' (Icc 0 (t - a')) := by
      have h1 := (hg.comp_sub (-a')).mono (J := Icc 0 (t - a'))
        (fun s hs => by
          simp only [mem_preimage, mem_Icc, sub_neg_eq_add]
          constructor <;> linarith [hs.1, hs.2, ht.2, ha'.1])
        ordConnected_Icc (nontrivial_of_lt (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0)
      simpa only [sub_neg_eq_add] using h1
    have hle : ∀ s ∈ Icc 0 (t - a'), s + a' ∈ Icc a' t ∧ s + a' ∈ Icc a b := fun s hs =>
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1, ha'.1],
        by linarith [hs.2, ht.2]⟩
    have hta : t - a' ∈ Icc 0 (t - a') := right_mem_Icc.2 h0.le
    have h := trace_harnack hg' hta h0
      (isNonnegOperator_harnack_of_isComplete hg' (fun s hs => hc _ (hle s hs).2)
        (fun s hs z k hk => hder _ (hle s hs).1 z k hk)
        (fun z => hop _ (hle 0 (left_mem_Icc.2 h0.le)).2 z) hta x) v
    have hd := (hg'.hasDerivWithinAt_scal hta x).derivWithin (uniqueDiffOn_Icc h0 _ hta)
    simpa only [g', hd, sub_add_cancel] using h
  refine ge_of_tendsto (f := fun a' => lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x +
    scal (g t) x / (t - a') + 2 * ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x) +
    2 * ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x)) (x := 𝓝[>] a) ?_ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    have : t - a ≠ 0 := (sub_pos.2 ht.1).ne'
    fun_prop (disch := assumption)
  · filter_upwards [Ioo_mem_nhdsGT ht.1] with a' ha' using key a' ha'

/-- **The trace Harnack inequality of an ancient flow.** -/
theorem trace_harnack_of_ancient (hg : IsRicciFlowOn g (Iic 0))
    (hc : ∀ t ≤ 0, IsComplete (g t)) (hB : ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K)
    (hop : ∀ t ≤ 0, ∀ x, IsNonnegOperator (curvatureOperator (g t) x)) {t : ℝ} (ht : t ≤ 0)
    (x : M) (v : Fin n → ℝ) :
    0 ≤ lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x +
      2 * ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x) +
      2 * ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x) := by
  set D := lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x
  set L := ∑ i, v i * Coord.pd i (Coord.scal (chartG (g t) x)) (chartPt x)
  set Q := ∑ i, ∑ j, v i * v j * Coord.ric (chartG (g t) x) i j (chartPt x)
  have hlim : Tendsto (fun s : ℝ => D + scal (g t) x / s + 2 * L + 2 * Q) atTop
      (𝓝 (D + 0 + 2 * L + 2 * Q)) :=
    ((((tendsto_const_nhds.div_atTop tendsto_id).const_add D)).add_const (2 * L)).add_const (2 * Q)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hsub : Icc (t - s) t ⊆ Iic 0 := fun r hr => hr.2.trans ht
  have h := trace_harnack_of_nonneg (hg.mono hsub ordConnected_Icc (nontrivial_of_lt
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (sub_lt_self t hs)))
    (fun r hr => hc r (hsub hr)) (fun r hr => hB r (hsub hr)) (fun r hr => hop r (hsub hr))
    (right_mem_Ioc.2 (sub_lt_self t hs)) x v
  simpa using h

/-- The scalar curvature of an ancient flow of bounded nonnegative curvature operator does not
decrease in time. -/
theorem deriv_scal_nonneg_of_ancient (hg : IsRicciFlowOn g (Iic 0))
    (hc : ∀ t ≤ 0, IsComplete (g t)) (hB : ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K)
    (hop : ∀ t ≤ 0, ∀ x, IsNonnegOperator (curvatureOperator (g t) x)) {t : ℝ} (ht : t ≤ 0)
    (x : M) : 0 ≤ lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x := by
  simpa using trace_harnack_of_ancient hg hc hB hop ht x 0

/-- **The gradient Harnack inequality `|dR|² ≤ R ∂R` of an ancient flow.** -/
theorem gradInner_scal_le_of_ancient (hg : IsRicciFlowOn g (Iic 0))
    (hc : ∀ t ≤ 0, IsComplete (g t)) (hB : ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K)
    (hop : ∀ t ≤ 0, ∀ x, IsNonnegOperator (curvatureOperator (g t) x)) {t : ℝ} (ht : t ≤ 0)
    (x : M) :
    gradInner (g t) (scal (g t)) (scal (g t)) x ≤
      scal (g t) x * (lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have heq : scal (g t) ∘ c.symm =ᶠ[𝓝 (chartPt x)] Coord.scal (chartG (g t) x) := by
    filter_upwards [c.open_target.mem_nhds (chartPt_mem x)] with z hz
    rw [comp_apply, scal_eq (g t) (chart_mem_atlas _ x) (c.map_target hz), c.right_inv hz]
    rfl
  have e : gradInner (g t) (scal (g t)) (scal (g t)) x = Coord.gradInner (chartG (g t) x)
      (Coord.scal (chartG (g t) x)) (Coord.scal (chartG (g t) x)) (chartPt x) := by
    simp only [gradInner, Coord.gradInner, Coord.pd, c, heq.fderiv_eq]
  rw [e]
  exact Coord.gradInner_scal_le_of_trace_nonneg (isMetricOn_chartG (g t) x) (chartPt_mem x)
    (hop t ht x) (trace_harnack_of_ancient hg hc hB hop ht x)

end Global

end Riemannian
