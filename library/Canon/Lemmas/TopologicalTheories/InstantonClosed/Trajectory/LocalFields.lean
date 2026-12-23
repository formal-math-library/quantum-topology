/-
Fields that are near each time translates of other fields.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BrokenLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit

/-!
# Fields known near each time

Being a field of a flow equation is local in time: a field that is near each time a translate of
fields of flow equations is one.  Solutions and convergence in gauge move along with the time.

## Main results

* `FarTopology.InstantonClosed.isFlowField_of_locally`: the flow equation.
* `FarTopology.InstantonClosed.IsFieldSolutionOn.comp_add_time`,
  `FarTopology.InstantonClosed.ConvergesInGauge.comp_add_time`: translations in time.
-/

open Set Filter MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {X : ℝ → Form M → Form M}

/-- **Being a field of a flow equation is local in time.** -/
theorem isFlowField_of_locally (hloc : ∀ m : ℝ, ∃ Y τ, ∃ δ > 0, IsFlowField e Y ∧
      ∀ t, |t - m| ≤ δ → ∀ B, IsConnection B → X t B = Y (t + τ) B) : IsFlowField e X where
  smooth_taylor N L hL t₀ i x := by
    have hp : ∀ s : ℝ,
        IsConnection (∑ k ∈ Finset.range N, ((s - t₀) ^ k / k.factorial) • L k) := fun s =>
      Finset.sum_induction _ IsConnection (fun B B' h h' => h.add h')
        (by simpa using (hL 0).smul (0 : ℝ)) fun k _ => (hL k).smul _
    refine contDiff_iff_contDiffAt.2 fun m => ?_
    obtain ⟨Y, τ, δ, hδ, hY, hXY⟩ := hloc m
    refine ((hY.smooth_taylor N L hL (t₀ + τ) i x).comp
      (contDiff_id.add (contDiff_const (c := τ)))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds m hδ] with s hs
    rw [hXY s (by rwa [← Real.dist_eq]) _ (hp s)]
    simp only [Function.comp_apply, id_eq, add_sub_add_right_eq_sub]
  lipschitz t₀ ρ i x R := by
    choose Y τ δ hδ hY hXY using hloc
    choose K hK using fun m => (hY m).lipschitz (m + τ m) (δ m) i x R
    obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := t₀ - ρ) (b := t₀ + ρ)).elim_nhds_subcover
      (fun m => Metric.closedBall m (δ m)) fun m _ => Metric.closedBall_mem_nhds m (hδ m)
    refine ⟨∑ m ∈ T, |K m|, fun t A B ε ht hA hB hε h1 h2 h3 h4 => ?_⟩
    obtain ⟨m, hm, htm⟩ : ∃ m ∈ T, t ∈ Metric.closedBall m (δ m) := by
      simpa using hT (⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩ :
        t ∈ Icc (t₀ - ρ) (t₀ + ρ))
    rw [Metric.mem_closedBall, Real.dist_eq] at htm
    rw [hXY m t htm A hA, hXY m t htm B hB]
    refine (hK m _ A B ε (by rwa [add_sub_add_right_eq_sub]) hA hB hε h1 h2 h3 h4).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun m _ => abs_nonneg (K m)) hm)) hε.le)
  covariant t A g hA hg := by
    obtain ⟨Y, τ, δ, hδ, hY, hXY⟩ := hloc t
    have ht : |t - t| ≤ δ := by simpa using hδ.le
    rw [hXY t ht _ (isConnection_gaugeTransform e hg hA), hXY t ht A hA,
      hY.covariant (t + τ) A g hA hg]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A solution of one field moved in time solves another that agrees with the first moved. -/
theorem IsFieldSolutionOn.comp_add_time {Y : ℝ → Form M → Form M} {w : ℝ → Form M} {U V : Set ℝ}
    (hw : IsFieldSolutionOn X w U) {c : ℝ} (hV : ∀ t ∈ V, t + c ∈ U)
    (hY : ∀ t ∈ V, X (t + c) (w (t + c)) = Y t (w (t + c))) :
    IsFieldSolutionOn Y (fun t => w (t + c)) V where
  smooth i := (hw.smooth i).comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
    fun p hp => ⟨hV p.1 hp.1, mem_univ _⟩
  isConnection t ht := hw.isConnection _ (hV t ht)
  flow t ht := by
    rw [← hY t ht, ← hw.flow _ (hV t ht)]
    exact congrFun (iterate_formVelocity_comp_add w c 1) t

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Convergence in gauge moved in time. -/
theorem ConvergesInGauge.comp_add_time {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]}
    {w : ℝ → Form M} {U V : Set ℝ} (h : ConvergesInGauge e A g w U) {c : ℝ}
    (hV : ∀ t ∈ V, t + c ∈ U) :
    ConvergesInGauge e (fun n t => A n (t + c)) g (fun t => w (t + c)) V := by
  intro K hK hKc k l i u hu
  filter_upwards [h ((· + c) '' K) (image_subset_iff.2 fun t ht => hV t (hK ht))
    (hKc.image (continuous_id.add continuous_const)) k l i u hu] with n hn
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have h := hn (t + c, y) ⟨mem_image_of_mem _ ht, mem_univ _⟩
  simpa only [iterate_formVelocity_comp_add (fun t => gaugeTransform e (g n) (A n t)) c k,
    iterate_formVelocity_comp_add w c k] using h

end FarTopology.InstantonClosed

end
