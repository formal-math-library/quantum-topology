/-
The phase of glued solutions along the moving trajectory.
-/
import Mathlib.MeasureTheory.Group.Integral
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineImage
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SpliceJets

/-!
# The phase of glued solutions

A spliced path of length `T` carries a trajectory moved to the time `κ T`.  The phase of a path is
its product, on a window of times about `κ T`, with a field `V T` near the velocity of the moved
trajectory, times `-κ`, so that it grows with the length along the spliced paths.  Thus the phase
is Lipschitz for the supremum on the window, continuous in the length, grows at a positive rate
and is moved slowly by corrections that move slowly: the conditions on a phase in
`eventually_mem_image_of_phase` and `exists_ne_of_phase`.

* `FarTopology.InstantonClosed.neckPhase`: the phase.
* `FarTopology.InstantonClosed.exists_abs_neckPhase_sub_le`: it is Lipschitz.
* `FarTopology.InstantonClosed.continuousOn_neckPhase`: it is continuous in the length.
* `FarTopology.InstantonClosed.exists_neckPhase_growth`: it grows along the spliced paths.
* `FarTopology.InstantonClosed.eventually_abs_neckPhase_correction_le`: slow corrections move it
  slowly.
* `FarTopology.InstantonClosed.exists_norm_spliced_sub_le`,
  `FarTopology.InstantonClosed.eventually_spliced_window_left`,
  `FarTopology.InstantonClosed.eventually_spliced_window_right`: the spliced paths.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Preglue

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Spliced paths are Lipschitz in the length**, also when they are read from a moving time. -/
theorem exists_norm_preglue_moved_sub_le (σ K : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (β : W) (A A' : ℝ → W), (∀ s, ‖A s - β‖ ≤ K) → (∀ s, ‖A' s - β‖ ≤ K) →
      (∀ s r, ‖A s - A r‖ ≤ K * |s - r|) → (∀ s r, ‖A' s - A' r‖ ≤ K * |s - r|) →
      ∀ T Δ t, ‖preglue β A A' (T + Δ) (t + σ * (T + Δ)) - preglue β A A' T (t + σ * T)‖ ≤
        L * |Δ| := by
  obtain ⟨Cχ, hCχ⟩ := exists_bound_iteratedDeriv_spliceCutOff 1
  simp only [iteratedDeriv_one] at hCχ
  have hC0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hlip : ∀ a b, |spliceCutOff a - spliceCutOff b| ≤ Cχ * |a - b| := fun a b => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (contDiff_spliceCutOff.differentiable (by simp)) x) (fun x _ => hCχ x)
      (mem_univ b) (mem_univ a)
  refine ⟨|K| * (|σ + 1| + |σ - 1| + 2 * (Cχ * |σ|)), by positivity,
    fun β A A' hA hA' hlA hlA' T Δ t => ?_⟩
  set p := t + σ * T
  set q := t + σ * (T + Δ)
  have hq : |q - p| = |σ| * |Δ| := by rw [← abs_mul]; congr 1; simp only [p, q]; ring
  have hA1 : ‖A (q + (T + Δ)) - A (p + T)‖ ≤ |K| * (|σ + 1| * |Δ|) := by
    refine (hlA _ _).trans ?_
    rw [show q + (T + Δ) - (p + T) = (σ + 1) * Δ by simp only [p, q]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hA2 : ‖A' (q - (T + Δ)) - A' (p - T)‖ ≤ |K| * (|σ - 1| * |Δ|) := by
    refine (hlA' _ _).trans ?_
    rw [show q - (T + Δ) - (p - T) = (σ - 1) * Δ by simp only [p, q]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have hχ : |spliceCutOff q - spliceCutOff p| ≤ Cχ * (|σ| * |Δ|) := hq ▸ hlip q p
  obtain ⟨h0, h1⟩ := spliceCutOff_mem q
  have hsplit : preglue β A A' (T + Δ) q - preglue β A A' T p =
      spliceCutOff q • (A (q + (T + Δ)) - A (p + T)) +
      (1 - spliceCutOff q) • (A' (q - (T + Δ)) - A' (p - T)) +
      ((spliceCutOff q - spliceCutOff p) • (A (p + T) - β) -
        (spliceCutOff q - spliceCutOff p) • (A' (p - T) - β)) := by
    simp only [preglue]
    module
  rw [hsplit]
  refine norm_add₃_le.trans ((add_le_add (add_le_add ?_ ?_) ((norm_sub_le _ _).trans
    (add_le_add ?_ ?_))).trans_eq (show |K| * (|σ + 1| * |Δ|) + |K| * (|σ - 1| * |Δ|) +
      (Cχ * (|σ| * |Δ|) * |K| + Cχ * (|σ| * |Δ|) * |K|) = _ by ring))
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hA1
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hA2
  all_goals rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_mul hχ ((hA _).trans (le_abs_self K)) (norm_nonneg _) (by positivity)
  · exact mul_le_mul hχ ((hA' _).trans (le_abs_self K)) (norm_nonneg _) (by positivity)

variable {M : Type} [TopologicalSpace M] {β : Form M} {A A' : ℝ → Form M}
  {P : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}

/-- A family of spliced paths of bounded speed is Lipschitz in the length. -/
theorem exists_norm_spliced_sub_le (σ : ℝ) {K : ℝ}
    (hP : ∀ T t a x, P T (t, x) a = preglue β A A' T (t + σ * T) a x)
    (hA : ∀ s a x, ‖A s a x - β a x‖ ≤ K) (hA' : ∀ s a x, ‖A' s a x - β a x‖ ≤ K)
    (hlA : ∀ s r a x, ‖A s a x - A r a x‖ ≤ K * |s - r|)
    (hlA' : ∀ s r a x, ‖A' s a x - A' r a x‖ ≤ K * |s - r|) :
    ∃ L, 0 ≤ L ∧ ∀ T Δ z, ‖P (T + Δ) z - P T z‖ ≤ L * |Δ| := by
  obtain ⟨L, hL, h⟩ := exists_norm_preglue_moved_sub_le (W := ℍ[ℝ]) σ K
  refine ⟨L, hL, fun T Δ ⟨t, x⟩ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_⟩
  simpa [hP, preglue] using h (β a x) (A · a x) (A' · a x) (hA · a x) (hA' · a x)
    (hlA · · a x) (hlA' · · a x) T Δ t

/-- Far out the spliced paths read from the right are the first path moved, on windows at
`-2 T`. -/
theorem eventually_spliced_window_left (η R : ℝ)
    (hP : ∀ T t a x, P T (t, x) a = preglue β A A' T (t + T) a x) :
    ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η) η, ∀ s ∈ Icc (-R) R, ∀ a x,
      P (T + Δ) (-2 * T + s, x) a = A (s - -2 * Δ) a x := by
  filter_upwards [eventually_ge_atTop (R + η + 1)] with T hT Δ hΔ s hs a x
  rw [hP, preglue_of_le β A A' _ (by linarith [hs.2, hΔ.2])]
  refine congrArg (fun r => A r a x) ?_
  ring

/-- Far out the spliced paths read from the left are the second path moved, on windows at
`2 T`. -/
theorem eventually_spliced_window_right (η R : ℝ)
    (hP : ∀ T t a x, P T (t, x) a = preglue β A A' T (t - T) a x) :
    ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η) η, ∀ s ∈ Icc (-R) R, ∀ a x,
      P (T + Δ) (2 * T + s, x) a = A' (s - 2 * Δ) a x := by
  filter_upwards [eventually_ge_atTop (R + η + 1)] with T hT Δ hΔ s hs a x
  rw [hP, preglue_of_ge β A A' _ (by linarith [hs.1, hΔ.2])]
  refine congrArg (fun r => A' r a x) ?_
  ring

end Preglue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}

variable (f) in
/-- The phase of a path on the window `ρ` about the time `κ T` for the field `V T`. -/
def neckPhase (ρ : ℝ → ℝ) (κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ)
    (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) : ℝ :=
  -κ * ∫ s, ρ s * l2Inner f (pathForm F (κ * T + s)) (V T (κ * T + s))

variable {ρ : ℝ → ℝ} {κ R K : ℝ} {V : ℝ → ℝ → Form M}

omit [CompactSpace M] in
/-- The phase as an integral in the absolute time. -/
theorem neckPhase_eq (T : ℝ) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) :
    neckPhase f ρ κ V T F = -κ * ∫ t, ρ (t - κ * T) * l2Inner f (pathForm F t) (V T t) := by
  rw [neckPhase, ← integral_add_left_eq_self (fun t => ρ (t - κ * T) *
    l2Inner f (pathForm F t) (V T t)) (κ * T)]
  simp only [add_sub_cancel_left]

/-- The product of two continuous paths of forms is continuous in time. -/
theorem continuous_l2Inner_family {u v : ℝ → Form M}
    (hu : ∀ a, Continuous fun p : ℝ × M => u p.1 a p.2)
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2) :
    Continuous fun t => l2Inner f (u t) (v t) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have h := continuous_parametric_integral_of_continuous
    (μ := Manifold.frameVolume f.toFun) (f := fun t x => ∑ a, ⟪u t a x, v t a x⟫)
    (continuous_finsetSum _ fun a _ => (hu a).inner (hv a)) (isCompact_univ (X := M))
  simp only [Measure.restrict_univ] at h
  exact h

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The coefficients of a continuous path are continuous. -/
theorem continuous_pathForm_apply (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (a : Fin 3) :
    Continuous fun p : ℝ × M => pathForm F p.1 a p.2 :=
  (continuous_apply a).comp F.continuous

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The coefficients at a time of a continuous path of forms are continuous. -/
theorem continuous_form_slice {v : ℝ → Form M}
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2) (t : ℝ) (a : Fin 3) :
    Continuous (v t a) :=
  (hv a).comp (Continuous.prodMk_right t)

/-- The integrand of the phase is integrable. -/
theorem integrable_neckPhase (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0) {T : ℝ}
    (hV : ∀ a, Continuous fun p : ℝ × M => V T p.1 a p.2) (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) :
    Integrable fun s => ρ s * l2Inner f (pathForm F (κ * T + s)) (V T (κ * T + s)) :=
  (hρ.mul ((continuous_l2Inner_family (continuous_pathForm_apply F) hV).comp
    (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun s hs => by
        simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])

/-- The phases of two paths subtract. -/
theorem neckPhase_sub (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2) (T : ℝ)
    (F G : C(ℝ × M, Fin 3 → ℍ[ℝ])) :
    neckPhase f ρ κ V T (F - G) = neckPhase f ρ κ V T F - neckPhase f ρ κ V T G := by
  rw [neckPhase, neckPhase, neckPhase, ← mul_sub,
    ← integral_sub (integrable_neckPhase hρ hρs (hV T) F) (integrable_neckPhase hρ hρs (hV T) G)]
  simp only [← mul_sub, l2Inner_pathForm_sub _ _ _ (continuous_form_slice (hV T) _)]
  rfl

/-- A bound of the integrand of the phase. -/
theorem abs_mul_l2Inner_le (hρs : ∀ s, R < |s| → ρ s = 0)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) (T s : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {u : Form M} (hu : |s| ≤ R → ∀ a x, ‖u a x‖ ≤ C) :
    |ρ s * l2Inner f u (V T (κ * T + s))| ≤
      |ρ s| * (3 * C * K * (Manifold.frameVolume f.toFun).real univ) := by
  rcases le_or_gt |s| R with h | h
  · have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
    have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
      ⟨(isCompact_univ (X := M)).measure_lt_top⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_l2Inner_le hC (hu h) (hVK T s h)) (abs_nonneg _)
  · simp [hρs s h]

/-- **The phase is bounded by the supremum on the window.** -/
theorem exists_abs_neckPhase_le (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) (hK : 0 ≤ K) :
    ∃ L, 0 ≤ L ∧ ∀ T (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (C : ℝ), 0 ≤ C →
      (∀ s, |s| ≤ R → ∀ x, ‖F (κ * T + s, x)‖ ≤ C) → |neckPhase f ρ κ V T F| ≤ L * C := by
  refine ⟨|κ| * ((∫ s, |ρ s|) * (3 * K * (Manifold.frameVolume f.toFun).real univ)),
    mul_nonneg (abs_nonneg _) (mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (by positivity)), fun T F C hC hF => ?_⟩
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  rw [neckPhase, abs_mul, abs_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.mul_const
    (3 * C * K * (Manifold.frameVolume f.toFun).real univ)) (ae_of_all _ fun s =>
    abs_mul_l2Inner_le hρs hVK T s hC fun h a x =>
      (norm_le_pi_norm _ a).trans (hF s h x))).trans_eq ?_
  rw [integral_mul_const]
  ring

/-- **The phase is Lipschitz** for the supremum of the difference. -/
theorem exists_abs_neckPhase_sub_le (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) (hK : 0 ≤ K) :
    ∃ L, 0 ≤ L ∧ ∀ T (F G : C(ℝ × M, Fin 3 → ℍ[ℝ])) (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) →
      |neckPhase f ρ κ V T F - neckPhase f ρ κ V T G| ≤ L * ε := by
  obtain ⟨L, hL, h⟩ := exists_abs_neckPhase_le (f := f) hρ hρs hVK hK
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · refine ⟨0, le_rfl, fun T F G ε _ => ?_⟩
    rw [← neckPhase_sub hρ hρs hV, zero_mul]
    exact (h T _ 0 le_rfl fun _ _ y => isEmptyElim y).trans_eq (mul_zero L)
  · refine ⟨L, hL, fun T F G ε hε => ?_⟩
    rw [← neckPhase_sub hρ hρs hV]
    exact h T _ ε ((norm_nonneg _).trans (hε (0, x))) fun s _ y => hε _

/-- **The phase is continuous in the length** along a continuous family of paths. -/
theorem continuousOn_neckPhase (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) {S : Set ℝ}
    (hVT : ∀ t a x, ContinuousOn (fun T => V T t a x) S) {E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hE : ContinuousOn E S) : ContinuousOn (fun T => neckPhase f ρ κ V T (E T)) S := by
  intro T₁ hT₁
  simp only [neckPhase_eq]
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hloc : ∀ a b : ℝ, ∃ C, 0 ≤ C ∧ ∀ᶠ T in 𝓝[S] T₁, ∀ t ∈ Icc a b, ∀ i x,
      ‖pathForm (E T) t i x‖ ≤ C := fun a b => by
    have hc := (isCompact_Icc (a := a) (b := b)).prod (isCompact_univ (X := M))
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (E T₁).continuous.continuousOn
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hE T₁ hT₁) _ hc) 1 one_pos]
      with T hT t ht i x
    refine (norm_le_pi_norm _ i).trans ((norm_le_norm_add_norm_sub' _ (E T₁ (t, x))).trans
      (add_le_add ((hC _ ⟨ht, mem_univ x⟩).trans (le_max_left _ _)) ?_))
    rw [← dist_eq_norm, dist_comm]
    exact (hT _ ⟨ht, mem_univ x⟩).le
  have hterm : ∀ {T t C : ℝ}, 0 ≤ C → (∀ i x, ‖pathForm (E T) t i x‖ ≤ C) →
      |ρ (t - κ * T) * l2Inner f (pathForm (E T) t) (V T t)| ≤
        |ρ (t - κ * T)| * (3 * C * K * (Manifold.frameVolume f.toFun).real univ) :=
    fun {T t C} hC h => by
      have h' := abs_mul_l2Inner_le (f := f) hρs hVK T (t - κ * T) hC
        (u := pathForm (E T) t) fun _ => h
      rwa [add_sub_cancel] at h'
  obtain ⟨Cρ, hCρ⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hρ.continuousOn
  set a := κ * T₁ - |κ| - R
  set b := κ * T₁ + |κ| + R
  obtain ⟨C, hC0, hC⟩ := hloc a b
  refine continuousWithinAt_of_dominated
    (bound := (Icc a b).indicator fun _ =>
      |Cρ * (3 * C * K * (Manifold.frameVolume f.toFun).real univ)|)
    (.of_forall fun T => ((hρ.comp (continuous_id.sub continuous_const)).mul
      (continuous_l2Inner_family (continuous_pathForm_apply _) (hV T))).aestronglyMeasurable)
    ?_ ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (ae_of_all _ fun t => ?_)
  · filter_upwards [hC, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds T₁ one_pos)] with T hT hT'
    refine ae_of_all _ fun t => ?_
    rw [Metric.mem_closedBall, Real.dist_eq] at hT'
    by_cases hρt : ρ (t - κ * T) = 0
    · rw [hρt, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hs : |t - κ * T| ≤ R := le_of_not_gt fun h => hρt (hρs _ h)
    have hκ : |κ * T - κ * T₁| ≤ |κ| := by
      rw [← mul_sub, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hT'
    have ht : t ∈ Icc a b :=
      ⟨by linarith [(abs_le.1 hs).1, (abs_le.1 hκ).1], by
        linarith [(abs_le.1 hs).2, (abs_le.1 hκ).2]⟩
    rw [indicator_of_mem ht, Real.norm_eq_abs]
    refine ((hterm hC0 (hT t ht)).trans ?_).trans (le_abs_self _)
    have hK : ∀ x : M, 0 ≤ K := fun x => (norm_nonneg _).trans (hVK T _ hs 0 x)
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · simp [Measure.eq_zero_of_isEmpty]
    · exact mul_le_mul_of_nonneg_right (hCρ _ (abs_le.1 hs)) (by have := hK x; positivity)
  -- continuity at each time
  obtain ⟨C', hC0', hC'⟩ := hloc t t
  have hρT : Tendsto (fun T => ρ (t - κ * T)) (𝓝[S] T₁) (𝓝 (ρ (t - κ * T₁))) :=
    ((hρ.comp (continuous_const.sub (continuous_const.mul continuous_id))).tendsto T₁).mono_left
      nhdsWithin_le_nhds
  by_cases hρ1 : ρ (t - κ * T₁) = 0
  · rw [ContinuousWithinAt, hρ1, zero_mul]
    refine squeeze_zero_norm'
      (hC'.mono fun T hT => hterm hC0' (hT t ⟨le_rfl, le_rfl⟩)) ?_
    simpa [hρ1] using (hρT.abs.mul_const _)
  refine ContinuousWithinAt.mul hρT (continuousWithinAt_of_dominated
    (bound := fun _ : M => ∑ _a : Fin 3, C' * K) ?_ ?_ (integrable_const _)
    (ae_of_all _ fun x => ?_))
  · exact .of_forall fun T => (continuous_finsetSum _ fun i _ =>
      (continuous_form_slice (continuous_pathForm_apply _) t i).inner
        (continuous_form_slice (hV T) t i)).aestronglyMeasurable
  · filter_upwards [hC', hρT.eventually_ne hρ1] with T hT hne
    refine ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hT t ⟨le_rfl, le_rfl⟩ i x) ?_
      (norm_nonneg _) hC0')
    have h := hVK T (t - κ * T) (le_of_not_gt fun h => hne (hρs _ h)) i x
    rwa [add_sub_cancel] at h
  · exact tendsto_finsetSum _ fun i _ => (((continuous_apply i).comp
      (continuous_eval_const (t, x))).continuousAt.comp_continuousWithinAt
        (hE T₁ hT₁)).inner (hVT t i x T₁ hT₁)

/-- Where a difference is near a multiple of `v` and `w` is near `v`, their product is near the
multiple of the square of `v`. -/
theorem abs_inner_sub_smul_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {d v w : W} {c C ε : ℝ} (hd : ‖d - c • v‖ ≤ ε * |c|) (hv : ‖v‖ ≤ C) (hw : ‖w - v‖ ≤ ε)
    (hε : ε ≤ 1) : |⟪d, w⟫ - c * ⟪v, v⟫| ≤ 2 * (C + 1) * ε * |c| := by
  have hC : 0 ≤ C := (norm_nonneg v).trans hv
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hw
  rw [show ⟪d, w⟫ - c * ⟪v, v⟫ = ⟪d - c • v, w⟫ + c * ⟪v, w - v⟫ by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]; ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hd ((norm_le_norm_add_norm_sub' _ v).trans (add_le_add hv (hw.trans hε)))
      (norm_nonneg _) (by positivity))) (le_of_eq_of_le (abs_mul c _)
    (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hv hw (norm_nonneg _) hC)) (abs_nonneg c)))).trans ?_)
  nlinarith [mul_nonneg hε₀ (abs_nonneg c)]

/-- A pointwise bound for the products bounds the difference of the products of the forms. -/
theorem abs_l2Inner_sub_mul_le {u v w : Form M} (hu : ∀ a, Continuous (u a))
    (hv : ∀ a, Continuous (v a)) (hw : ∀ a, Continuous (w a)) {c B : ℝ}
    (h : ∀ a x, |⟪u a x, w a x⟫ - c * ⟪v a x, v a x⟫| ≤ B) :
    |l2Inner f u w - c * l2Inner f v v| ≤
      3 * B * (Manifold.frameVolume f.toFun).real univ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hi : ∀ {p q : Form M}, (∀ a, Continuous (p a)) → (∀ a, Continuous (q a)) →
      Integrable (fun x => ∑ a, ⟪p a x, q a x⟫) (Manifold.frameVolume f.toFun) := fun hp hq =>
    (continuous_finsetSum _ fun a _ => (hp a).inner (hq a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [l2Inner, ← integral_const_mul]
  rw [← integral_sub (hi hu hw) ((hi hv hv).const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun a _ => h a x).trans_eq (by simp)

/-- A first order expansion from the oscillation of the derivative. -/
theorem norm_sub_sub_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g g' : ℝ → W}
    (hg : ∀ r, HasDerivAt g (g' r) r) {s h ε : ℝ}
    (hε : ∀ r ∈ uIcc s (s + h), ‖g' r - g' s‖ ≤ ε) :
    ‖g (s + h) - g s - h • g' s‖ ≤ ε * |h| := by
  have h1 := (convex_uIcc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => g r - r • g' s) (f' := fun r => g' r - g' s)
    (fun r _ => ((hg r).sub (((hasDerivAt_id r).smul_const (g' s)).congr_deriv
      (one_smul ℝ _))).hasDerivWithinAt) hε left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, add_sub_cancel_left] at h1
  refine le_of_eq_of_le (congrArg _ ?_) h1
  module

/-- **The phase grows along the spliced paths.**  On the window the spliced paths are the
trajectory `A` moved, whose velocity `v` has there a positive weighted square. -/
theorem exists_neckPhase_growth (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2) (hκ : κ ≠ 0) {A v : ℝ → Form M}
    (hAv : ∀ s a x, HasDerivAt (fun r => A r a x) (v s a x) s)
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hpos : 0 < ∫ s, ρ s * l2Inner f (v s) (v s))
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖V T (κ * T + s) a x - v s a x‖ ≤ ε)
    {η₁ : ℝ} (hη₁ : 0 < η₁) {P : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hPA : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₁) η₁, ∀ s ∈ Icc (-R) R, ∀ a x,
      P (T + Δ) (κ * T + s, x) a = A (s - κ * Δ) a x) :
    ∃ η₀ k : ℝ, 0 < η₀ ∧ 0 < k ∧ ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₀) η₀,
      k * Δ ^ 2 ≤ Δ * (neckPhase f ρ κ V T (P (T + Δ)) - neckPhase f ρ κ V T (P T)) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set vol := (Manifold.frameVolume f.toFun).real univ
  set m := ∫ s, ρ s * l2Inner f (v s) (v s)
  obtain ⟨w, hw⟩ : ∃ w : ℝ → C(M, Fin 3 → ℍ[ℝ]), Continuous w ∧ ∀ s x a, w s x a = v s a x :=
    ⟨_, (ContinuousMap.curry ⟨fun p : ℝ × M => fun a => v p.1 a p.2, continuous_pi hv⟩).continuous,
      fun _ _ _ => rfl⟩
  obtain ⟨Kv, hKv⟩ := (isCompact_Icc (a := -R - 1) (b := R + 1)).exists_bound_of_continuousOn
    hw.1.continuousOn
  have hint : Integrable fun s => |ρ s| :=
    (hρ.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h)))).abs
  -- the constants
  set ε := min 1 (m / (2 * ((∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol) + 1))) with hεdef
  have hI : 0 ≤ ∫ s, |ρ s| := integral_nonneg fun _ => abs_nonneg _
  have hden : 0 < (∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol) + 1 := by positivity
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεm : (∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol) * ε ≤ m / 2 := by
    have h := min_le_right 1 (m / (2 * ((∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol) + 1)))
    rw [← hεdef, le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -R - 1) (b := R + 1)).uniformContinuousOn_of_continuous
      hw.1.continuousOn) ε hε
  set η := min (δ / 2) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  refine ⟨min η₁ (η / |κ|), κ ^ 2 * m / 2, lt_min hη₁ (by positivity),
    by positivity, ?_⟩
  filter_upwards [hPA, hVv ε hε] with T hP hT Δ hΔ
  have hΔ₁ : Δ ∈ Icc (-η₁) η₁ :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hΔ.1, hΔ.2.trans (min_le_left _ _)⟩
  have hκΔ : |κ * Δ| ≤ η := by
    rw [abs_mul, ← le_div_iff₀' (abs_pos.2 hκ)]
    exact (abs_le.2 hΔ).trans (min_le_right _ _)
  -- the integrands
  have hkey : ∀ s, |ρ s * l2Inner f (pathForm (P (T + Δ) - P T) (κ * T + s)) (V T (κ * T + s)) -
      -(κ * Δ) * (ρ s * l2Inner f (v s) (v s))| ≤
        |ρ s| * (3 * (2 * (|Kv| + 1) * ε * |κ * Δ|) * vol) := by
    intro s
    rcases lt_or_ge R |s| with hs | hs
    · simp [hρs s hs]
    have hsI : s ∈ Icc (-R) R := abs_le.1 hs
    rw [mul_left_comm, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_l2Inner_sub_mul_le
      (fun a => continuous_form_slice (continuous_pathForm_apply _) _ a)
      (continuous_form_slice hv s) (continuous_form_slice (hV T) _) fun a x => ?_) (abs_nonneg _)
    have hvK : ‖v s a x‖ ≤ |Kv| := by
      rw [← hw.2 s x a]
      exact ((norm_le_pi_norm _ a).trans ((w s).norm_coe_le_norm x)).trans
        ((hKv s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩).trans (le_abs_self _))
    have hd : pathForm (P (T + Δ) - P T) (κ * T + s) a x = A (s + -(κ * Δ)) a x - A s a x := by
      have h0 := hP 0 ⟨by linarith, hη₁.le⟩ s hsI a x
      simp only [add_zero, mul_zero, sub_zero] at h0
      simp [pathForm, hP Δ hΔ₁ s hsI a x, h0, ← sub_eq_add_neg]
    rw [hd, ← abs_neg (κ * Δ)]
    refine abs_inner_sub_smul_le (norm_sub_sub_smul_le (hAv · a x) fun r hr => ?_) hvK
      (hT s hsI a x) (min_le_left _ _)
    rw [← hw.2 r x a, ← hw.2 s x a]
    have hrs : |r - s| ≤ η := (abs_sub_left_of_mem_uIcc hr).trans (by
      rwa [add_sub_cancel_left, abs_neg])
    have hη1 : η ≤ 1 := min_le_right _ _
    have hd := hunif r ⟨by linarith [hsI.1, (abs_le.1 hrs).1],
      by linarith [hsI.2, (abs_le.1 hrs).2]⟩ s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      (by rw [Real.dist_eq]; linarith [min_le_left (δ / 2) 1])
    exact ((norm_le_pi_norm _ a).trans ((w r - w s).norm_coe_le_norm x)).trans
      (dist_eq_norm (w r) (w s) ▸ hd.le)
  have hiv : Integrable fun s => ρ s * l2Inner f (v s) (v s) :=
    (hρ.mul (continuous_l2Inner_family hv hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R) fun s hs => by
        simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  have hid := integrable_neckPhase (f := f) (κ := κ) hρ hρs (hV T) (P (T + Δ) - P T)
  have herr := norm_integral_le_of_norm_le (hint.mul_const _)
    (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (hkey s))
  rw [integral_sub hid (hiv.const_mul _), integral_const_mul, integral_mul_const,
    Real.norm_eq_abs] at herr
  rw [← neckPhase_sub hρ hρs hV, neckPhase]
  set D := ∫ s, ρ s * l2Inner f (pathForm (P (T + Δ) - P T) (κ * T + s)) (V T (κ * T + s))
  have hb : |D - -(κ * Δ) * m| ≤ m / 2 * |κ * Δ| := herr.trans (by
    calc (∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1) * ε * |κ * Δ|) * vol)
        = (∫ s, |ρ s|) * (3 * (2 * (|Kv| + 1)) * vol) * ε * |κ * Δ| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεm (abs_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hb (abs_nonneg (κ * Δ))
  rw [← abs_mul, mul_left_comm, abs_mul_abs_self] at hmul
  nlinarith [(abs_le.1 hmul).1, (abs_le.1 hmul).2]

/-- **Slow corrections move the phase slowly.** -/
theorem eventually_abs_neckPhase_correction_le (hρ : Continuous ρ)
    (hρs : ∀ s, R < |s| → ρ s = 0) (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) (hK : 0 ≤ K)
    {E P : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {η₀ k : ℝ} (hk : 0 < k)
    (hw : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η₀, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖(E (T + Δ) (κ * T + s, x) - P (T + Δ) (κ * T + s, x)) -
        (E T (κ * T + s, x) - P T (κ * T + s, x))‖ ≤ ε * Δ) :
    ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η₀, |neckPhase f ρ κ V T (E (T + Δ)) -
      neckPhase f ρ κ V T (P (T + Δ)) - (neckPhase f ρ κ V T (E T) -
        neckPhase f ρ κ V T (P T))| ≤ k / 2 * Δ := by
  obtain ⟨L, hL, h⟩ := exists_abs_neckPhase_le (f := f) hρ hρs hVK hK
  filter_upwards [hw (k / (2 * (L + 1))) (by positivity)] with T hT Δ hΔ
  rw [← neckPhase_sub hρ hρs hV, ← neckPhase_sub hρ hρs hV, ← neckPhase_sub hρ hρs hV]
  refine (h T _ (k / (2 * (L + 1)) * Δ) (mul_nonneg (by positivity) hΔ.1)
    fun s hs x => ?_).trans ?_
  · simpa only [ContinuousMap.sub_apply] using hT Δ hΔ s (abs_le.1 hs) x
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hΔ.1
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

end FarTopology.InstantonClosed

end
