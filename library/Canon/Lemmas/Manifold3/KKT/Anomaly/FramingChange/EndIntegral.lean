/-
The integral of the three-form of a change of frame carried by the end at infinity.
-/
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan
import Canon.Manifold.Propagator

/-!
# Changes of frame carried by the end

For a change of frame `g` which is one outside the image of a ball by an end parametrisation `e`,
the integral of `tr (a ∧ a ∧ a)` is an integral over the ball of the three-form of `g ∘ e`, with a
sign that depends on no manifold.  So two such changes with one reading have one integral.

* `Manifold3.KKT.integral_cubeTraceForm_eq_ball`: the integral over the ball.
* `Manifold3.KKT.integral_cubeTraceForm_eq_of_ends`: the comparison.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {g g' : M → EndThree}

/-- The three-form sees only the germ of the change. -/
theorem cubeTraceForm_congr {x : M} (h : g =ᶠ[𝓝 x] g') :
    cubeTraceForm g x = cubeTraceForm g' x := by
  have hd : mvfderiv (𝓡 3) g x = mvfderiv (𝓡 3) g' x := by
    show mfderiv (𝓡 3) 𝓘(ℝ, EndThree) g x = mfderiv (𝓡 3) 𝓘(ℝ, EndThree) g' x
    exact h.mfderiv_eq
  unfold cubeTraceForm maurerCartan
  rw [h.self_of_nhds, hd]

/-- The three-form of a change read through a map. -/
theorem cubeTraceForm_comp {f : VecThree → M} {z : VecThree}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g (f z))
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f z) (v : Fin 3 → VecThree) :
    cubeTraceForm g (f z) (fun i => mfderiv (𝓡 3) (𝓡 3) f z (v i)) =
      cubeTraceForm (g ∘ f) z v := by
  have hm : ∀ w : VecThree, maurerCartan g (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) =
      maurerCartan (g ∘ f) z w := fun w => by
    refine congrArg (Ring.inverse (g (f z)) * ·) ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, EndThree) g (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) =
      mfderiv (𝓡 3) 𝓘(ℝ, EndThree) (g ∘ f) z w
    rw [mfderiv_comp z hg hf]
    rfl
  refine (cubeTraceForm_apply g (f z) _).trans (Eq.trans ?_ (cubeTraceForm_apply (g ∘ f) z v).symm)
  exact Finset.sum_congr rfl fun e _ => by rw [hm, hm, hm]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : VecThree → M}

/-- The sign of a basis carried by an end parametrisation depends on no manifold. -/
theorem frameSign_end (he : IsEndParametrisation o e) {z : VecThree} (hz : z ∈ Metric.ball 0 1)
    (b : Fin (finrank ℝ VecThree) → VecThree) :
    frameSign (o.toFun (e z)) (fun i => mfderiv (𝓡 3) (𝓡 3) e z (b i)) =
      frameSign (-(Orientation.euclidean 3).toFun z) b := by
  obtain ⟨A, hA, hAo⟩ := he.2.2 z hz
  have h : _root_.Orientation.map (Fin (finrank ℝ VecThree)) A
      (-(Orientation.euclidean 3).toFun z) =
      o.toFun (e z) := by
    refine (_root_.Orientation.map_neg A _).trans ?_
    exact (congrArg Neg.neg ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)).trans
      (neg_neg (o.toFun (e z)))
  rw [← h, show (fun i => mfderiv (𝓡 3) (𝓡 3) e z (b i)) = ⇑A ∘ b from
    funext fun i => (hA (b i)).symm]
  exact frameSign_map A _ b

variable [T2Space M] [CompactSpace M]

/-- **A change carried by the end has the integral of its reading.** -/
theorem integral_cubeTraceForm_eq_ball (he : IsEndParametrisation o e) {ρ R : ℝ} (hρR : ρ < R)
    (hR : R ≤ 1) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x)) (h1 : ∀ x, x ∉ e '' Metric.closedBall 0 ρ → g x = 1) :
    Manifold.integral (𝓡 3) o (cubeTraceForm g) =
      ∫ z in Metric.ball (0 : VecThree) R,
        frameSign (-(Orientation.euclidean 3).toFun z) (finBasis ℝ VecThree) •
          cubeTraceForm (g ∘ e) z
            (fun i => finBasis ℝ VecThree (Fin.cast finrank_euclideanSpace_fin.symm i))
        ∂(finBasis ℝ VecThree).addHaar := by
  have hball : Metric.ball (0 : VecThree) R ⊆ Metric.ball 0 1 := Metric.ball_subset_ball hR
  have hd : ∀ z ∈ Metric.ball (0 : VecThree) R, MDifferentiableAt (𝓡 3) (𝓡 3) e z := fun z hz =>
    ((he.1 ⟨z, hball hz⟩).contMDiffAt).mdifferentiableAt (by simp)
  rw [integral_eq_setIntegral_of_null (𝓡 3) o (continuousInCharts_cubeTraceForm hg hgb)
    finrank_euclideanSpace_fin.symm (finBasis ℝ VecThree) Metric.isOpen_ball.measurableSet hd
    (he.2.1.mono hball) fun x => ?_]
  · refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
    show _ • _ = _ • _
    rw [← frameSign_end he (hball hz)]
    exact congrArg (frameSign _ _ • ·)
      (cubeTraceForm_comp ((hg _).mdifferentiableAt (by simp)) (hd z hz) _)
  · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := (finBasis ℝ VecThree).addHaar))
    obtain ⟨-, hne, hmiss⟩ := hy
    refine hne (cubeTraceForm_eventually_one ?_)
    have hcl : IsClosed (e '' Metric.closedBall 0 ρ) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (he.1.contMDiffOn.continuousOn.mono
        ((Metric.closedBall_subset_ball hρR).trans hball))).isClosed
    have hout : (extChartAt (𝓡 3) x).symm y ∉ e '' Metric.closedBall 0 ρ := fun h =>
      hmiss (image_mono (Metric.closedBall_subset_ball hρR) h)
    filter_upwards [hcl.isOpen_compl.mem_nhds hout] with q hq
    exact h1 q hq

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o' : Manifold.Orientation (𝓡 3) N}
  {e' : VecThree → N} {k : N → EndThree}

/-- **Two changes carried by ends with one reading have one integral.** -/
theorem integral_cubeTraceForm_eq_of_ends (he : IsEndParametrisation o e)
    (he' : IsEndParametrisation o' e') {ρ R : ℝ} (hρR : ρ < R) (hR : R ≤ 1)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x))
    (h1 : ∀ x, x ∉ e '' Metric.closedBall 0 ρ → g x = 1)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ k) (hkb : ∀ x, Function.Bijective (k x))
    (h1' : ∀ x, x ∉ e' '' Metric.closedBall 0 ρ → k x = 1)
    (hgk : EqOn (g ∘ e) (k ∘ e') (Metric.ball 0 R)) :
    Manifold.integral (𝓡 3) o (cubeTraceForm g) =
      Manifold.integral (𝓡 3) o' (cubeTraceForm k) := by
  rw [integral_cubeTraceForm_eq_ball he hρR hR hg hgb h1,
    integral_cubeTraceForm_eq_ball he' hρR hR hk hkb h1']
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
  show _ • _ = _ • _
  rw [cubeTraceForm_congr (hgk.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz))]

end Manifold3.KKT

end
