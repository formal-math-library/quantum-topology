/-
The gradients of cylinder functions span the cokernel along a trajectory.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Annihilator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TimeSeparation

/-!
# No cokernel is orthogonal to all gradients

Along a trajectory with distinct critical ends a decaying path of forms in the Coulomb gauge which
solves the adjoint of the linearised equation and is orthogonal in space and time to the gradient
of every cylinder function of the perturbation space vanishes: at each time it is, by separation in
time, a multiple of the velocity plus a tangent to the orbit.

## Main results

* `FarTopology.InstantonClosed.eq_zero_of_orthogonal_gradients`: the statement.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]

/-- A trajectory tends to its ends uniformly. -/
theorem tendstoUniformly_ends_of_isFlowLine {P : PerturbationFamily e} {π : P.Element}
    {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A) (a : Fin 3) :
    TendstoUniformly (fun t => A t a) (α a) atBot ∧
      TendstoUniformly (fun t => A t a) (β a) atTop := by
  obtain ⟨-, -, -, hb, ht⟩ := h
  have key : ∀ (γ : Form M) (S : Set ℝ) (l : Filter ℝ), S ∈ l →
      Tendsto (fun t : ℝ => |t|) l atTop → IsExpSmall e S (fun t => (0, A t - γ)) →
      TendstoUniformly (fun t => A t a) (γ a) l := by
    rintro γ S l hS hl ⟨δ, hδ, hexp⟩
    obtain ⟨C, hC⟩ := hexp 0 []
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have h1 : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (show -δ < 0 by linarith))).const_mul C
    filter_upwards [hS, h1.eventually (eventually_lt_nhds hε)] with t ht hlt x
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hlt
    simpa [OrientedFrame.iteratedDeriv] using (hC t ht x).2 a
  exact ⟨key α _ _ (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hb,
    key β _ _ (Ici_mem_atTop 0) tendsto_abs_atTop_atTop ht⟩

variable [CompactSpace M] [T2Space M]

/-- **No decaying solution of the adjoint equation is orthogonal to all gradients.** -/
theorem eq_zero_of_orthogonal_gradients [ConnectedSpace M] (P : PerturbationSpace e)
    {π : P.Element} (hred : HasOnlyTrivialReducible P.toPerturbationFamily π) {α β : Form M}
    (hα : α ∈ criticalSet P.toPerturbationFamily π) (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hne : α ≠ β) {A w : ℝ → Form M} (h : IsFlowLine P.toPerturbationFamily π α β A)
    (hw : IsSmoothPath w) (hw' : ∀ t, IsConnection (w t))
    (hadj : ∀ t, formVelocity w t =
      -(starCovCurl e (A t) (w t) + P.gradientDeriv π (A t) (w t)))
    {C δ : ℝ} (hδ : 0 < δ) (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|))
    (hcoulomb : ∀ t, covAdjoint e (A t) (w t) = 0)
    (h0 : ∀ i, ∫ t, l2Inner e (P.grad i (A t)) (w t) = 0) : w = 0 := by
  have hA := isSmoothPath_of_isFlowLine h
  refine funext fun t => eq_zero_of_velocity_smul_add_covDeriv h hw hw' hadj hδ hbound hcoulomb
    (fun t₀ => ?_) t
  exact covDeriv_of_integral_loopVariation e hA h.1 hw hw' hδ hbound hα.1 hβ.1
    (fun a => (tendstoUniformly_ends_of_isFlowLine h a).1)
    (fun a => (tendstoUniformly_ends_of_isFlowLine h a).2)
    (isIrreducible_of_isFlowLine hred h hα hβ hne t₀)
    (fun ξ hξ hre => (formVelocity_ne_covDeriv h hne t₀ hξ hre).symm)
    (fun t ht g hg => gaugeTransform_ne_of_isFlowLine h hα.1 hβ.1 hne hg (Ne.symm ht))
    (fun g hg he => gaugeTransform_notMem_criticalSet h hne t₀ hg (he ▸ hα))
    (fun g hg he => gaugeTransform_notMem_criticalSet h hne t₀ hg (he ▸ hβ))
    (fun l x₀ c h' hc hh hinv =>
      integral_loopVariation_eq_zero P hA h.1 hw hw' hδ hbound h0 hc hh hinv)

end FarTopology.InstantonClosed
