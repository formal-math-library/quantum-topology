/-
An example of surgery on every closed connected three-manifold.
-/
import Canon.Lemmas.Published5.CappedRestrict
import Canon.Lemmas.Published5.ExactNeck
import Canon.Lemmas.Published5.ReplaceMetric
import Canon.Lemmas.Published5.StandardCap

/-!
# An example of surgery

* `Published5.exists_surgery`: on a closed connected three-manifold a metric can be changed in a
  ball such that a part of high curvature can be cut off along one neck and replaced with a standard
  cap.
-/

open scoped Topology ContDiff Manifold
open Filter Set Metric Riemannian TopologicalSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- On a closed connected three-manifold with some metric `g₀` the metric can be changed in a ball
to a metric `g` with an exact neck `e` of scale one, such that the inner half of the ball, which has
high scalar curvature, can be replaced with a standard cap `k`. The numbers `r` and `Θ` can be as
large as one likes. -/
theorem exists_surgery [CompactSpace M] [ConnectedSpace M] (g₀ : RiemannianMetric 3 M) {δ : ℝ}
    (hδ : 0 < δ) (C : ℝ) :
    ∃ (r Θ : ℝ) (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (g g' : RiemannianMetric 3 M)
      (K : Opens M) (e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      (0 < r ∧ 0 < Θ ∧ C < r ∧ C < Θ ∧ IsStandardCap k) ∧
      (IsGreatest (range (scalarCurvature g)) Θ ∧ ∀ q, scalarCurvature g' q ≤ Θ / 2) ∧
      (∃ x, IsNeck δ g x e ∧ scalarCurvature g x = 1) ∧
      IsCapped (neckRadius δ) (fun _ : Unit => e) (Subtype.val : K → M) (fun _ => c) ∧
      (∀ x ∉ closure (K : Set M), (r ^ 2)⁻¹ < scalarCurvature g x) ∧
      (∃ p, scalarCurvature g' p ≤ (r ^ 2)⁻¹) ∧
      (∀ x ∈ K, g'.inner x = g.inner x) ∧ ∀ y ∈ c.target, chartMetric g'.inner c y = k.inner y := by
  have hρ : 1 < neckRadius δ :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hδ) (Real.sqrt_pos.2 two_pos))
  have hρ0 := one_pos.trans hρ
  set ρ := neckRadius δ
  have ha : 0 < (ρ ^ 2)⁻¹ := by positivity
  have ha1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
  have hB : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ.le
  have hB0 := one_pos.trans_le hB
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨f, hf, -, hfR⟩ := exists_chart_closedBall_subset (E := EuclideanSpace ℝ (Fin 3))
    x₀ (3 * ρ)
  obtain ⟨F, hF, hF', -⟩ := exists_metric_replace g₀ hf (r := 2 * ρ) (R := 3 * ρ) (by positivity)
    (by linarith) hfR
  have hfB : ball 0 (2 * ρ) ⊆ f.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hfR
  have hfρ : ball 0 ρ ⊆ f.target := (Metric.ball_subset_ball (by linarith)).trans hfB
  have hcont (g : RiemannianMetric 3 M) : Continuous (scalarCurvature g) :=
    (funext (sum_inv_gram_mul_ricciTensor g) : scalarCurvature g = _) ▸
      (Global.contMDiff_scal g).continuous
  -- the metrics in the ball
  have hm {a k : ℝ} (ha : 0 < a) (hk : 2 ≤ k) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) :
      IsMetricOn (radialMetric (capFactor (bubble a k (ρ ^ 2)))) U :=
    isMetricOn_radialMetric hU (fun _ _ => (contDiff_capFactor (contDiff_bubble ha
      (zero_le_two.trans hk) hB0)).contDiffAt) fun _ _ => capFactor_pos _ _
  have hex {a k : ℝ} (ha : 0 < a) (hk : 2 ≤ k) := exists_metric_capFactor
    (E := EuclideanSpace ℝ (Fin 3)) (contDiff_bubble ha (zero_le_two.trans hk) hB0)
  have hscal {a k : ℝ} (ha : 0 < a) (hk : 2 ≤ k) {G : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
      (hG : ∀ y, G.inner y = radialMetric (capFactor (bubble a k (ρ ^ 2))) y)
      {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball 0 (2 * ρ)) :
      scalarCurvature (F G) (f.symm y) =
        Coord.scal (radialMetric (capFactor (bubble a k (ρ ^ 2)))) y := by
    have hy' := hfB hy
    have := scal_eq_of_chartMetric_eq (F G) hf (f.map_target hy')
      (hm ha hk isOpen_ball) ((f.right_inv hy').symm ▸ hy)
      fun z hz => (hF G z hz).trans (hG z)
    rw [f.right_inv hy'] at this
    exact (sum_inv_gram_mul_ricciTensor (F G) _).trans this
  obtain ⟨G', hG'⟩ := hex one_pos le_rfl
  obtain ⟨p', -, hp'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hcont (F G')).continuousOn
  obtain ⟨k, hk, y, hy1, hy⟩ := exists_le_scal_bubble ha ha1 hB
    (max (2 * scalarCurvature (F G') p') (C + 1))
  obtain ⟨G, hG⟩ := hex ha hk
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hcont (F G)).continuousOn
  obtain ⟨hpp', hCp⟩ : 2 * scalarCurvature (F G') p' ≤ scalarCurvature (F G) p ∧
      C + 1 ≤ scalarCurvature (F G) p := max_le_iff.1 <| hy.trans <| by
    have := hp (mem_univ (f.symm y))
    rwa [mem_ofPred_eq, hscal ha hk hG (mem_ball_zero_iff.2 (by linarith))] at this
  -- the least scalar curvature in the ball that is thrown away
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one)
    ((Coord.contDiffOn_scal (hm ha hk isOpen_univ)).continuousOn.mono (subset_univ _))
  have hm₀ := scal_bubble_pos ha hk hB0 (y := y₀)
    ((pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy₀)).trans_lt
      (one_lt_pow₀ hρ two_ne_zero))
  set m₀ := Coord.scal (radialMetric (capFactor (bubble (ρ ^ 2)⁻¹ k (ρ ^ 2)))) y₀
  obtain ⟨K, e, c, hK, ⟨he, he', hes⟩, hc', hcap⟩ := exists_isCapped_restrict Unit hρ hf hfρ
  obtain ⟨r, hCr, hr0, hr⟩ : ∃ r > C, 0 < r ∧ (r ^ 2)⁻¹ < m₀ := by
    have h0 : 0 < √(2 / m₀) := Real.sqrt_pos.2 (div_pos two_pos hm₀)
    refine ⟨max √(2 / m₀) (C + 1), (lt_add_one C).trans_le (le_max_right _ _),
      h0.trans_le (le_max_left _ _), ?_⟩
    calc _ ≤ (√(2 / m₀) ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
      _ = m₀ / 2 := by rw [Real.sq_sqrt (div_pos two_pos hm₀).le, inv_div]
      _ < m₀ := half_lt_self hm₀
  have hchart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (he : ⇑e.symm = f.symm)
      (g : RiemannianMetric 3 M) (y : EuclideanSpace ℝ (Fin 3)) :
      chartMetric g.inner e y = chartMetric g.inner f y := by
    ext u v
    change g.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y u) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = _
    rw [he]
    rfl
  obtain ⟨κ, hκ⟩ := exists_metric_capFactor (E := EuclideanSpace ℝ (Fin 3))
    (contDiff_closing one_pos zero_le_two)
  refine ⟨r, scalarCurvature (F G) p, κ, F G, F G', K, e, c,
    ⟨hr0, hm₀.trans_le ?_, hCr, by linarith, isStandardCap_of_inner_eq one_pos le_rfl hκ⟩,
    ⟨⟨mem_range_self p, ?_⟩, fun q => ?_⟩, ?_, hcap, fun x hx => ?_, ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · have := hp (mem_univ (f.symm y₀))
    rwa [mem_ofPred_eq, hscal ha hk hG (closedBall_subset_ball (by linarith) hy₀)] at this
  · rintro _ ⟨x, rfl⟩
    exact hp (mem_univ x)
  · have := hp' (mem_univ q)
    rw [mem_ofPred_eq] at this
    linarith
  · have het : e.target = ball 0 ρ \ closedBall 0 ρ⁻¹ := hcap.neck_target ()
    have h (y) (hy : y ∈ e.target) : chartMetric (F G).inner e y = (1 : ℝ) • cylinder y := by
      rw [het, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hy
      rw [hchart he', hF G y (mem_ball_zero_iff.2 (by linarith)), hG, radialMetric,
        capFactor_bubble_eq_div ha ha1 hk hB, one_smul]
      · rfl
      · rw [← inv_pow]
        exact ⟨pow_le_pow_left₀ (inv_pos.2 hρ0).le hy.2.le 2,
          pow_le_pow_left₀ (norm_nonneg _) hy.1.le 2⟩
    obtain ⟨y₁, hy₁⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
    have hy₁e : y₁ ∈ e.target := by
      rw [het, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hy₁, not_le]
      exact ⟨hρ, inv_lt_one_of_one_lt₀ hρ⟩
    refine ⟨e.symm y₁, (isNeck_iff_of_eq_smul_cylinder hδ one_pos (hcap.neck_mem ()) het h).2
      ⟨e.map_target hy₁e, by rw [e.right_inv hy₁e, hy₁]⟩, ?_⟩
    rw [scalarCurvature_of_eq_smul_cylinder one_pos (hcap.neck_mem ()) (fun y hy h0 => ?_) h
      (e.map_target hy₁e), inv_one]
    rw [het, h0] at hy
    exact hy.2 (mem_closedBall_self (inv_pos.2 hρ0).le)
  · have hxK : x ∈ (K : Set M)ᶜ := fun h => hx (subset_closure h)
    rw [hK] at hxK
    obtain ⟨z, hz, rfl⟩ := hxK
    have := hmin hz
    rw [mem_ofPred_eq] at this
    rw [hscal ha hk hG (closedBall_subset_ball (by linarith) hz)]
    exact hr.trans_le this
  · obtain ⟨y₂, hy₂⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (show 0 ≤ 3 / 2 * ρ by positivity)
    refine ⟨f.symm y₂, ?_⟩
    rw [hscal one_pos le_rfl hG' (mem_ball_zero_iff.2 (by rw [hy₂]; linarith)),
      scal_bubble_eq_zero one_pos le_rfl hB (by rw [hy₂]; nlinarith)]
    positivity
  · refine hF' G' G x fun hxf => ?_
    have h1 : 1 ≤ ‖f x‖ := by
      by_contra! h
      have : (x : M) ∈ (K : Set M)ᶜ := by
        rw [hK]
        exact ⟨f x, mem_closedBall_zero_iff.2 h.le, f.left_inv hxf⟩
      exact this hx
    rw [hG', hG, radialMetric, radialMetric,
      capFactor_bubble_congr one_pos le_rfl le_rfl ha ha1 hk (one_le_pow₀ h1)]
  · rw [hcap.cap_target ()] at hy
    rw [hchart hc', hF G' y (Metric.ball_subset_ball (by linarith) hy), hG',
      hκ, radialMetric, radialMetric, capFactor_congr fun s hs => ?_]
    refine bubble_eq_closing hB0 (hs.2.trans (max_le hB ?_))
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy).le 2

end Published5
