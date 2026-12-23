/-
Relative comparison of volumes on compact manifolds that need not be connected.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.VolumeComparison.Volume

/-!
# Relative volume comparison without connectedness

A ball lies in the component of its centre, so the comparison of volumes of Bishop and Gromov
holds on every compact manifold, as is needed on the slices of a flow with surgeries.

* `Riemannian.volumeMeasure_ball_le_of_sectional_ge_of_compactSpace`: the comparison.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TopologicalSpace (Opens)

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Relative volume comparison on a compact manifold.** Where the sectional curvature is at
least `-k` on the ball of radius `R` about `p`, the volume of the ball of radius `R` is at most
`(6 exp (2 k R²) / t) ^ n` times that of the ball of radius `t R`. -/
theorem volumeMeasure_ball_le_of_sectional_ge_of_compactSpace
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {p : M} {k R : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      e.symm y ∈ Riemannian.ball g p R → ∀ u v, LinearIndependent ℝ ![u, v] →
        -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Riemannian.volumeMeasure g (Riemannian.ball g p R) ≤
      ENNReal.ofReal (6 * Real.exp (2 * k * R ^ 2) / t) ^ n *
        Riemannian.volumeMeasure g (Riemannian.ball g p (t * R)) := by
  rcases le_or_gt R 0 with hR | hR
  · have h0 : Riemannian.ball g p R = ∅ := eq_empty_iff_forall_notMem.2 fun y hy =>
      (ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hy)).not_ge hR
    rw [h0, measure_empty]
    exact zero_le
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let U : Opens M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let p' : U := ⟨p, mem_connectedComponent⟩
  have : Nonempty U := ⟨p'⟩
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  set Φ := U.openPartialHomeomorphSubtypeCoe ‹Nonempty U› with hΦ
  have hΦs : ∀ x : U, x ∈ Φ.source := fun x => mem_univ x
  have hΦd : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := (contMDiff_subtype_val (n := ∞)).contMDiffOn
  have hinj : ∀ x : U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x) := by
    intro x
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    set e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hm := (mdifferentiable_of_mem_atlas (I := 𝓡 n)
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)).mfderiv_injective (mem_chart_source _ x)
    rw [show ⇑e = ⇑(chartAt (EuclideanSpace ℝ (Fin n)) (x : M)) ∘ (Subtype.val : U → M) from rfl,
      mfderiv_comp x
        (mdifferentiableAt_atlas (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (x : M))
          (mem_chart_source _ _))
        ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt hne)] at hm
    exact fun v w hvw => hm (congrArg
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) (x : M)) x) hvw)
  obtain ⟨g', hg'⟩ := exists_metric_comap g (contMDiff_subtype_val (U := U) (n := ∞)) hinj
  have hiso : ∀ x ∈ Φ.source, ∀ v, Global.comapForm g Φ x v v = g'.inner x v v :=
    fun x _ v => by rw [Global.comapForm_apply, hg']; rfl
  have hlow : ∀ x ∈ Φ.source, ∀ v, (1 : ℝ) ^ 2 * g'.inner x v v ≤ Global.comapForm g Φ x v v :=
    fun x hx v => by rw [one_pow, one_mul, hiso x hx v]
  have hup : ∀ x ∈ Φ.source, ∀ v, Global.comapForm g Φ x v v ≤ (1 : ℝ) ^ 2 * g'.inner x v v :=
    fun x hx v => by rw [one_pow, one_mul, hiso x hx v]
  -- balls of the component are mapped into the balls
  have hmap : ∀ (c : ℝ) (q : U), q ∈ Riemannian.ball g' p' c →
      (q : M) ∈ Riemannian.ball g p c := fun c q hq => by
    have h1 := riemannianEDist_map_le (R := ENNReal.ofReal c) hΦd (zero_le_one (α := ℝ)) hup
      (fun y _ => hΦs y) hq
    rw [ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans_lt hq
  have hBG := volume_real_ball_le_of_sectional_ge g' (p := p') (R := R) hk ?_ (t := t / 2)
    ⟨half_pos ht.1, by linarith [ht.2]⟩
  · have := isFiniteMeasure_volumeMeasure g
    have := isFiniteMeasure_volumeMeasure g'
    -- the ball lies in the component
    have h1 : Riemannian.volumeMeasure g (Riemannian.ball g p R) ≤
        Riemannian.volumeMeasure g' (Riemannian.ball g' p' R) := by
      refine (measure_mono ?_).trans ((volumeMeasure_image_le_of_subset hΦd zero_le_one hup
        isCompact_univ (fun x _ => hΦs x) (isOpen_ball g' p' R).measurableSet
        (subset_univ _)).trans_eq (by rw [ENNReal.ofReal_one, one_pow, one_mul]))
      intro z hz
      obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (R := ENNReal.ofReal R)
        (p := p') (z := z) hΦd one_pos hlow isCompact_univ (fun x _ => hΦs x)
        (fun y _ => mem_univ y) (by rw [ENNReal.ofReal_one, one_mul]; exact hz)
      exact mem_image_of_mem _ hq
    -- a smaller closed ball of the component gives a lower bound
    have h2 : Riemannian.volumeMeasure g' (Riemannian.ball g' p' (t / 2 * R)) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g p (t * R)) := by
      have hK := isCompact_setOf_riemannianEDist_le g' (IsComplete.of_compactSpace _) p' (t / 2 * R)
      refine (measure_mono (t := {q | letI : RiemannianBundle (fun x : U => TangentSpace (𝓡 n) x) :=
          ⟨g'.toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 n) p' q ≤ ENNReal.ofReal (t / 2 * R)})
        fun q hq => le_of_lt (show _ < ENNReal.ofReal (t / 2 * R) from hq)).trans ?_
      have h := mul_volumeMeasure_le_ball (r := t * R) hΦd zero_le_one one_pos hlow hup
        (fun x _ => hΦs x) hK fun q hq => lt_of_le_of_lt hq
          ((ENNReal.ofReal_lt_ofReal_iff (by have := ht.1; positivity)).2 (by nlinarith [ht.1]))
      rwa [ENNReal.ofReal_one, one_pow, one_mul, one_mul] at h
    refine h1.trans (le_trans ?_ (mul_le_mul' le_rfl h2))
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Riemannian.volumeMeasure g') _),
      ← ENNReal.ofReal_toReal (measure_ne_top (Riemannian.volumeMeasure g')
        (Riemannian.ball g' p' (t / 2 * R))), ← ENNReal.ofReal_pow (by positivity [ht.1]),
      ← ENNReal.ofReal_mul (by have := ht.1; positivity)]
    refine ENNReal.ofReal_le_ofReal (hBG.trans_eq ?_)
    congr 2
    ring
  · -- the curvature of the component
    intro e he y hy hball u v huv
    set q := e.symm y
    set e' := chartAt (EuclideanSpace ℝ (Fin n)) (q : M)
    have he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
    obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap g'.inner g.inner (f := Subtype.val) he he'
      hy (mem_chart_source _ _) isOpen_univ (mem_univ _)
      (contMDiff_subtype_val (n := ∞)).contMDiffOn fun x _ a b => hg' x a b
    have hm := isMetricOn_chartMetric g' he
    have hm' := isMetricOn_chartMetric g he'
    have hy' : (e' ∘ Subtype.val ∘ e.symm) y ∈ e'.target := e'.map_source (mem_chart_source _ _)
    rw [← sectionalCurvature_pullback hm hm' hy hy' (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
    refine hK e' he' _ hy' ?_ _ _ ?_
    · rw [Function.comp_apply, Function.comp_apply, e'.left_inv (mem_chart_source _ _)]
      exact hmap _ q hball
    · refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 huv a b
        (injective_fderiv_of_pullsBack hm hy hp ?_)
      rw [map_add, map_smul, map_smul, map_zero]
      exact hab

end Riemannian
