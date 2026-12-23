/-
The residual of the velocity converges with the paths in gauges.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner

/-!
# Residuals of converging paths

A combination, with converging fields of matrices, of the velocity, its derivative in time and that
of
the curvature is conjugated by a gauge transformation constant in time.  So along paths converging
in gauges its squared norm converges at every point to that of the limit.

## Main results

* `FarTopology.InstantonClosed.ConvergesInGauge.tendsto_velocityDensity_residual`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℕ → ℝ → Form M} {g : ℕ → M → ℍ[ℝ]} {w : ℝ → Form M} {U : Set ℝ} {t : ℝ}

/-- **The residuals converge.**  The squared norm of a combination of the velocity, its derivative
and that of the curvature converges at every point of a time of convergence in gauges. -/
theorem ConvergesInGauge.tendsto_velocityDensity_residual (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n s, IsConnection (A n s)) (hg : ∀ n, g n ∈ gaugeGroup M)
    (h : ConvergesInGauge e A g w U) (ht : t ∈ U) {Ts₀ Ts₁ Ts₂ : ℕ → M → Matrix (Fin 3) (Fin 3) ℝ}
    {T₀ T₁ T₂ : M → Matrix (Fin 3) (Fin 3) ℝ} (x : M)
    (hT₀ : ∀ a b, Tendsto (fun n => Ts₀ n x a b) atTop (𝓝 (T₀ x a b)))
    (hT₁ : ∀ a b, Tendsto (fun n => Ts₁ n x a b) atTop (𝓝 (T₁ x a b)))
    (hT₂ : ∀ a b, Tendsto (fun n => Ts₂ n x a b) atTop (𝓝 (T₂ x a b))) :
    Tendsto (fun n => velocityDensity (matForm (Ts₀ n) (formVelocity (A n) t) +
      matForm (Ts₁ n) (formVelocity (formVelocity (A n)) t) -
        matForm (Ts₂ n) (formVelocity (fun s => starCurvature e (A n s)) t)) x) atTop
      (𝓝 (velocityDensity (matForm T₀ (formVelocity w t) +
        matForm T₁ (formVelocity (formVelocity w) t) -
          matForm T₂ (starCovCurl e (w t) (formVelocity w t))) x)) := by
  set A' := fun n s => gaugeTransform e (g n) (A n s)
  have hA₁ : ∀ n, IsSmoothPath (A' n) := fun n => (isSmoothPath_gaugeTransform (hA n) (hg n)).1
  have hcurv : ∀ n, formVelocity (fun s => starCurvature e (A' n s)) t =
      starCovCurl e (A' n t) (formVelocity (A' n) t) := fun n =>
    funext fun a => funext fun y => (hasDerivAt_starCurvature e (hA₁ n) t a y).deriv
  have hconj : ∀ n, formVelocity (fun s => starCurvature e (A' n s)) t = fun a y =>
      star (g n y) * formVelocity (fun s => starCurvature e (A n s)) t a y * g n y := fun n =>
    funext fun a => funext fun y => by
      refine (((hasDerivAt_formVelocity (isSmoothPath_starCurvature e (hA n)) t a y).const_mul
        (star (g n y))).mul_const (g n y) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)).deriv
      exact starCurvature_gaugeTransform e (hg n) (hA' n s) a y
  have hv : ∀ n, formVelocity (A' n) t =
      fun a y => star (g n y) * formVelocity (A n) t a y * g n y := fun n =>
    congrFun (formVelocity_iterate_gaugeTransform (hA n) (hg n) 0) t
  have hv' : ∀ n, formVelocity (formVelocity (A' n)) t =
      fun a y => star (g n y) * formVelocity (formVelocity (A n)) t a y * g n y := fun n =>
    congrFun (formVelocity_iterate_gaugeTransform (hA n) (hg n) 1) t
  -- the jets at the point
  have hlim : ∀ k l i, Tendsto (fun n => e.iteratedDeriv l (formVelocity^[k] (A' n) t i) x)
      atTop (𝓝 (e.iteratedDeriv l (formVelocity^[k] w t i) x)) := fun k l i =>
    (h {t} (singleton_subset_iff.2 ht) isCompact_singleton k l i).tendsto_at
      (x := (t, x)) ⟨mem_singleton t, mem_univ x⟩
  have h0 : ∀ i, Tendsto (fun n => A' n t i x) atTop (𝓝 (w t i x)) := fun i => hlim 0 [] i
  have h1 : ∀ i, Tendsto (fun n => formVelocity (A' n) t i x) atTop
      (𝓝 (formVelocity w t i x)) := fun i => hlim 1 [] i
  have h2 : ∀ i, Tendsto (fun n => formVelocity (formVelocity (A' n)) t i x) atTop
      (𝓝 (formVelocity (formVelocity w) t i x)) := fun i => hlim 2 [] i
  have h3 : ∀ c i, Tendsto (fun n => e.deriv c (formVelocity (A' n) t i) x) atTop
      (𝓝 (e.deriv c (formVelocity w t i) x)) := fun c i => hlim 1 [c] i
  have h4 : ∀ a, Tendsto (fun n => formVelocity (fun s => starCurvature e (A' n s)) t a x) atTop
      (𝓝 (starCovCurl e (w t) (formVelocity w t) a x)) := fun a => by
    simp only [hcurv, starCovCurl, Ring.lie_def]
    exact ((((h3 _ _).sub (h3 _ _)).sub (tendsto_finsetSum _ fun k _ => (h1 k).const_smul _)).add
      (((h0 _).mul (h1 _)).sub ((h1 _).mul (h0 _)))).sub
        (((h0 _).mul (h1 _)).sub ((h1 _).mul (h0 _)))
  refine (tendsto_finsetSum Finset.univ (f := fun a n => ‖(matForm (Ts₀ n) (formVelocity (A' n) t) +
    matForm (Ts₁ n) (formVelocity (formVelocity (A' n)) t) -
      matForm (Ts₂ n) (formVelocity (fun s => starCurvature e (A' n s)) t)) a x‖ ^ 2)
        fun a _ => (Tendsto.norm ?_).pow 2).congr fun n => Finset.sum_congr rfl fun a _ => ?_
  · simp only [Pi.add_apply, Pi.sub_apply, matForm]
    exact ((tendsto_finsetSum _ fun b _ => (hT₀ _ b).smul (h1 b)).add
      (tendsto_finsetSum _ fun b _ => (hT₁ _ b).smul (h2 b))).sub
        (tendsto_finsetSum _ fun b _ => (hT₂ _ b).smul (h4 b))
  · simp only [hv, hv', hconj, matForm_conj, Pi.add_apply, Pi.sub_apply, ← add_mul, ← mul_add,
      ← sub_mul, ← mul_sub, norm_star_mul_mul (hg n)]

end FarTopology.InstantonClosed
