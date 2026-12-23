/-
The velocity and the forcing of limits in gauges.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingPowers
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit
import Canon.Lemmas.InstantonFloer.Closed.LoopPullbackNorm

/-!
# The forcing in the limit

Along paths converging in gauges the squared norms of the velocities converge at every point, as
they do not change under gauge transformations constant in time; near a time of its domain a limit
agrees with a smooth path.  On each slice the powers of the forcing of a limit, the derivative of
the gradient at the velocity, are bounded by those of the velocity.

## Main results

* `FarTopology.InstantonClosed.IsFieldSolutionOn.exists_model`: a smooth path agreeing with a solution.
* `FarTopology.InstantonClosed.ConvergesInGauge.tendsto_velocityDensity`: the velocities.
* `FarTopology.InstantonClosed.exists_lintegral_forcing_pow_le`: powers of the forcing on a slice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} {w : ℝ → Form M} {U : Set ℝ} {t : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near a time of an open set a solution there agrees, with its velocity, with a smooth path of
connections. -/
theorem IsFieldSolutionOn.exists_model {X : ℝ → Form M → Form M} (hw : IsFieldSolutionOn X w U)
    (hU : IsOpen U) (ht : t ∈ U) :
    ∃ (B : ℝ → Form M) (O : Set ℝ), IsSmoothPath B ∧ (∀ s, IsConnection (B s)) ∧ IsOpen O ∧
      t ∈ O ∧ O ⊆ U ∧ ∀ s ∈ O, B s = w s ∧ formVelocity B s = formVelocity w s := by
  obtain ⟨B, hB, hB', heq⟩ := exists_smooth_model hU ht hw.smooth hw.isConnection
  obtain ⟨O, hsub, hO, htO⟩ := mem_nhds_iff.1
    (inter_mem (hU.mem_nhds ht) (heq.and (eventually_formVelocity_iterate_eq heq 1)))
  exact ⟨B, O, hB, hB', hO, htO, fun s hs => (hsub hs).1, fun s hs => (hsub hs).2⟩

/-- The velocities in the gauges converge uniformly on a slice. -/
theorem ConvergesInGauge.tendstoUniformly_formVelocity (h : ConvergesInGauge e A g w U)
    (ht : t ∈ U) (i : Fin 3) :
    TendstoUniformly (fun n => formVelocity (fun s => gaugeTransform e (g n) (A n s)) t i)
      (formVelocity w t i) atTop := fun u hu => by
  filter_upwards [h {t} (singleton_subset_iff.2 ht) isCompact_singleton 1 [] i u hu] with n hn x
  exact hn (t, x) ⟨mem_singleton t, mem_univ x⟩

/-- **The squared velocities converge** at each point of a time of convergence. -/
theorem ConvergesInGauge.tendsto_velocityDensity (hA : ∀ n, IsSmoothPath (A n))
    (hg : ∀ n, g n ∈ gaugeGroup M) (h : ConvergesInGauge e A g w U) (ht : t ∈ U) (x : M) :
    Tendsto (fun n => velocityDensity (formVelocity (A n) t) x) atTop
      (𝓝 (velocityDensity (formVelocity w t) x)) := by
  refine (tendsto_finsetSum (f := fun i n =>
      ‖formVelocity (fun s => gaugeTransform e (g n) (A n s)) t i x‖ ^ 2) Finset.univ fun i _ =>
    (((h.tendstoUniformly_formVelocity ht i).tendsto_at x).norm.pow 2)).congr fun n => ?_
  simp only [(isSmoothPath_gaugeTransform (e := e) (hA n) (hg n)).2, norm_star_mul_mul (hg n)]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (P : PerturbationFamily e)
  (π : P.Element)

/-- **The powers of the forcing on a slice** are bounded by those of the velocity, with constant
the power of one. -/
theorem exists_lintegral_forcing_pow_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ B b, IsConnection B →
    IsConnection b → ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (velocityDensity (P.gradientDeriv π B b) x ^ (k + 1))
          ∂Manifold.frameVolume e.toFun ≤
        ENNReal.ofReal (K ^ (k + 1)) * ∫⁻ x, ENNReal.ofReal (velocityDensity b x ^ (k + 1))
          ∂Manifold.frameVolume e.toFun := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_gradientDeriv_pow_le P π
  have hrw : ∀ {f : Form M}, IsConnection f → ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (velocityDensity f x ^ (k + 1)) ∂Manifold.frameVolume e.toFun =
        ENNReal.ofReal (∫ x, velocityDensity f x ^ (k + 1) ∂Manifold.frameVolume e.toFun) :=
    fun hf k => (ofReal_integral_eq_lintegral_ofReal
      (integrable_of_continuous e.isFrame ((continuous_velocityDensity hf).pow _))
      (ae_of_all _ fun x => pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)).symm
  refine ⟨K, hK0, fun B b hB hb k => ?_⟩
  rw [hrw (isConnection_gradientDeriv P π hB hb) k, hrw hb k,
    ← ENNReal.ofReal_mul (pow_nonneg hK0 _)]
  exact ENNReal.ofReal_le_ofReal (hK B b hB hb (k + 1) (Nat.le_add_left 1 k))

end FarTopology.InstantonClosed
