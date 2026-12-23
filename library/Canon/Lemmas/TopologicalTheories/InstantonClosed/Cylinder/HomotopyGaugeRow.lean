/-
The gauge fixing row of the linearised operator of interpolating data, by pure gauge sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.HomotopyDerivative
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow

/-!
# Pure gauge along solutions of interpolating data

Interpolating data have smooth frames, constant outside `[0, 1]`, and gradients with a chain rule,
so the results on pure gauge along solutions of time dependent data apply to them.

* `FarTopology.InstantonClosed.Cylinder.hasChainRule_baseGradient`: the chain rule of their
  gradients.
* `FarTopology.InstantonClosed.Cylinder.homotopy_fst_eq_zero_of_orthogonal`: no function part is
  orthogonal to the range.
* `FarTopology.InstantonClosed.Cylinder.homotopy_eq_zero_of_orthogonal`: nothing is orthogonal to
  the range where the 1-form row is onto.
* `FarTopology.InstantonClosed.Cylinder.homotopy_eq_zero_of_damped_orthogonal`: the same with a
  damping in the gauge row.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {A : ℝ → Form M}

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {α β : Form M}

/-- The matrix of the moving frame is smooth in time and point. -/
theorem contMDiff_det_matrix : IsSmoothFamily fun t x => (H.matrix t x).det :=
  contMDiff_det_transition H.smooth_frame

variable [CompactSpace M]

/-- **The chain rule for the gradient of interpolating data along paths of connections.** -/
theorem hasDerivAt_homotopyGradient_path (t : ℝ) {B : ℝ → Form M} (hB : IsSmoothPath B)
    (hc : ∀ s, IsConnection (B s)) (s₀ : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => H.gradient t (B s) a x)
      (deriv (fun r : ℝ => H.gradient t (B s₀ + r • formVelocity B s₀) a x) 0) s₀ := by
  rw [deriv_homotopyGradient_line H t (hc s₀) (isConnection_formVelocity hB hc s₀)]
  exact hasDerivAt_homotopyGradient_velocity H t hB hc s₀ a x

/-- **Interpolating data have a chain rule.** -/
theorem hasChainRule_baseGradient : HasChainRule e H.frame H.baseGradient :=
  fun t _ hB hc => hasDerivAt_homotopyGradient_path H t hB hc

omit [CompactSpace M] in
/-- The pure gauge path in the moving frame is a smooth path of imaginary pairs. -/
theorem homotopyPureGauge_mem_smoothPaths (hA : IsSmoothPath A) (hc : ∀ t, IsConnection (A t))
    {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (hre : ∀ t x, (F t x).re = 0) :
    (fun t => ((fun x => deriv (fun s => F s x) t), covDeriv (H.frame t) (A t) (F t))) ∈
      smoothPaths M :=
  pathPureGauge_mem_smoothPaths H.smooth_frame hA hc hF hre

variable [T2Space M]

/-- **The function part of a decaying section orthogonal to the range vanishes.** -/
theorem homotopy_fst_eq_zero_of_orthogonal (hA : H.IsFlowLine α β A)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : ∀ t x, (c t).1 x = 0 :=
  path_fst_eq_zero_of_orthogonal H.smooth_frame (hasChainRule_baseGradient H)
    (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hc horth

/-- **Nothing but zero is orthogonal to the range** of the linearised operator of a solution of
interpolating data with onto 1-form row, among the decaying sections, for the volume of the first
frame. -/
theorem homotopy_eq_zero_of_orthogonal (hA : H.IsFlowLine α β A)
    (hrow : ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (H.linearizedOperator A u t).2 = (w t).2)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : c = 0 :=
  path_eq_zero_of_orthogonal H.smooth_frame (hasChainRule_baseGradient H)
    (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hrow hc horth

/-- **Nothing but zero is orthogonal to the range of the damped operator** of a solution of
interpolating data with onto 1-form row, among the decaying sections, if the damping grows at most
at the rate of the damping times the trace of the velocity of the frames. -/
theorem homotopy_eq_zero_of_damped_orthogonal (hA : H.IsFlowLine α β A)
    (hrow : ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (H.linearizedOperator A u t).2 = (w t).2)
    {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t) (hd'c : Continuous d')
    (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e H.frame t x).trace) (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (H.linearizedOperator A u t - (d t • (u t).1, 0)) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : c = 0 := by
  obtain ⟨hγ, hb, hcre, hsmall⟩ := hc
  obtain ⟨u, hu, huw⟩ := hrow c ⟨hγ, hb, hcre, hsmall⟩
  exact eq_zero_of_row
    (path_fst_eq_zero_of_damped_orthogonal H.smooth_frame (hasChainRule_baseGradient H)
      (fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB) zero_le_one
      (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
      (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hA hd hd'c hrate hdb
      ⟨hγ, hb, hcre, hsmall⟩ horth) hb hsmall
    (fun t => by simpa using huw t) (horth u hu)

end FarTopology.InstantonClosed.Cylinder

end
