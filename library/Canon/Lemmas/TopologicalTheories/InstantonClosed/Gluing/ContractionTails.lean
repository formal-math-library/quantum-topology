/-
The contraction outside its window of time is the constant data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions

/-!
# The tails of a contraction

If the frames of a contraction are the first frame and the extra coefficients vanish at the times
`T + 1 ≤ |t|`, the equation there is that of the first perturbation at every parameter.  So the
linearisation in the parameter and the path is there the linearised operator of the trajectories:
the term of the parameter is supported in the window.

* `FarTopology.InstantonClosed.concatGradient_of_lt`: the gradient of the composite there.
* `FarTopology.InstantonClosed.pathField_contraction_of_lt`: the equation there.
* `FarTopology.InstantonClosed.parametrisedLinearization_of_lt`: the linearisation there.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → ℝ → OrientedFrame o}

/-- Outside the window the gradient of the composite is that of the first perturbation. -/
theorem concatGradient_of_lt (hT : 0 ≤ T) {t : ℝ} (ht : T + 1 < |t|) (A : Form M) :
    concatGradient H K T t A = P.gradient π A := by
  rcases le_total t 0 with h0 | h0
  · rw [abs_of_nonpos h0] at ht
    have hs : Real.smoothTransition (t + T) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hc : H.coeff (t + T) = 0 := H.coeff_support _ fun h => by linarith [h.1]
    funext a x
    simp [concatGradient, if_pos h0, Homotopy.baseGradient, hs, hc]
  · rw [abs_of_nonneg h0] at ht
    have hs : Real.smoothTransition (t - T) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hc : K.coeff (t - T) = 0 := K.coeff_support _ fun h => by linarith [h.2]
    have hneg : ¬ t ≤ 0 := by linarith
    have hRS : ∀ x, e'.transition e x * e.transition e' x = 1 := fun x => by
      rw [transition_mul_transition, transition_self_eq_one]
    have hin : matForm (e'.transition e) (matForm (e.transition e') A) = A := by
      rw [matForm_matForm]
      exact (congrArg (matForm · A) (funext hRS)).trans (matForm_one _)
    have hout : ((fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ) *
        fun x => ((e'.transition e x).det)⁻¹ • (e'.transition e x)ᵀ) =
          fun _ : M => (1 : Matrix (Fin 3) (Fin 3) ℝ) := funext fun x => by
      simp only [Pi.mul_apply]
      rw [smul_mul_smul_comm, ← Matrix.transpose_mul, hRS, Matrix.transpose_one, ← mul_inv,
        mul_comm (e.transition e' x).det, ← Matrix.det_mul, hRS, Matrix.det_one, inv_one, one_smul]
    have hbase : K.baseGradient (t - T) (matForm (e.transition e') A) =
        matForm (fun x => ((e'.transition e x).det)⁻¹ • (e'.transition e x)ᵀ)
          (P.gradient π A) := by
      funext a x
      simp [Homotopy.baseGradient, hs, hc, hin]
    rw [concatGradient, if_neg hneg, hbase, matForm_matForm]
    exact (congrArg (matForm · _) hout).trans (matForm_one _)

variable (hT : 0 ≤ T) (hF : ∀ r t, T + 1 ≤ |t| → F r t = e)
  (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0)

include hT hF hc in
/-- Outside the window the gradient of the contraction is that of the first perturbation. -/
theorem pathGradient_contraction_of_lt (r : ℝ) {t : ℝ} (ht : T + 1 < |t|) :
    pathGradient e (F r) (contractionGradient H K T c r) t = P.gradient π := by
  funext A a x
  simp only [pathGradient, hF r t ht.le, transition_self_eq_one, Matrix.det_one, one_smul,
    Matrix.transpose_one, inv_one, matForm_one, contractionGradient, hc r t ht.le,
    concatGradient_of_lt H K hT ht]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_smul, tsum_zero, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul]

omit [MeasurableSpace M] [BorelSpace M] in
include hF in
/-- Outside the window the frames are near that time the first frame. -/
theorem eventually_frame_eq (r : ℝ) {t : ℝ} (ht : T + 1 < |t|) : ∀ᶠ s in nhds t, F r s = e :=
  (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun s hs => hF r s hs.le

include hT hF hc in
/-- **Outside the window the equation is that of the first perturbation**, at every parameter. -/
theorem pathField_contraction_of_lt (r : ℝ) {t : ℝ} (ht : T + 1 < |t|) (A : Form M) :
    pathField e (F r) (contractionGradient H K T c r) t A = vectorField P π A := by
  rw [pathField_congr (F' := fun _ => e) (G' := contractionGradient H K T c r)
    (eventually_frame_eq hF r ht) rfl, pathField, pathVelocity_const, matForm_zero, zero_add,
    vectorField]
  congr 1
  have h := congrFun (pathGradient_contraction_of_lt H K hT hF hc r ht) A
  rw [pathGradient, hF r t ht.le] at h
  exact h

include hT hF hc in
/-- Outside the window a solution of the contraction solves the equation of the trajectories. -/
theorem deriv_eq_vectorField_of_lt {r : ℝ} {α β : Form M} {A : ℝ → Form M}
    (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A) {t : ℝ}
    (ht : T + 1 < |t|) (a : Fin 3) (x : M) :
    deriv (fun s => A s a x) t = vectorField P π (A t) a x := by
  rw [hA.2.2.1 t a x, pathField_contraction_of_lt H K hT hF hc r ht]

include hT hF hc in
/-- **Outside the window the linearisation is the linearised operator of the trajectories**, and
the parameter does not enter it. -/
theorem parametrisedLinearization_of_lt (r : ℝ) (A : ℝ → Form M) (τ : ℝ) (u : PairPath M) {t : ℝ}
    (ht : T + 1 < |t|) :
    parametrisedLinearization e F (contractionGradient H K T c) r A τ u t =
      linearizedOperator P π A u t := by
  have hzero : (fun a x => deriv
      (fun s => pathField e (F s) (contractionGradient H K T c s) t (A t) a x) r) = (0 : Form M) :=
    funext fun a => funext fun x => by
      simp [pathField_contraction_of_lt H K hT hF hc _ ht]
  have hvel : pathVelocity e (F r) t = fun _ => 0 := by
    funext x
    have : Matrix.of (fun a b => deriv (fun s => e.transition (F r s) x a b) t) = 0 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.zero_apply]
      rw [EventuallyEq.deriv_eq ((eventually_frame_eq hF r ht).mono fun s hs =>
        show _ = e.transition e x a b by rw [hs])]
      exact deriv_const _ _
    rw [pathVelocity, this, zero_mul]
  simp only [parametrisedLinearization, hzero, pathLinearization, linearizedOperator,
    pathOperatorAt, hvel, pathGradient_contraction_of_lt H K hT hF hc r ht, hF r t ht.le,
    hessian, Matrix.trace_zero, zero_smul, matForm_zero, add_zero]
  rw [show ((0, 0) : Pair M) = 0 from rfl, smul_zero, sub_zero]
  rfl

end FarTopology.InstantonClosed

end
