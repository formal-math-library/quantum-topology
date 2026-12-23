/-
The derivative of the gradient of interpolating data, by the derivatives of the gradients of their
perturbations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CoefficientElement
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The derivative of the gradient of interpolating data

At each time the gradient of interpolating data is a combination of three gradients of
perturbations, moved between frames by fields of matrices.  So along a smooth path of connections
it has the derivative given by the derivatives of these gradients, which is linear in the velocity
and maps connections to connections.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.homotopyGradientDeriv`: the derivative.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_homotopyGradient_velocity`: the chain rule.
* `FarTopology.InstantonClosed.Cylinder.deriv_homotopyGradient_line`: the derivative along lines.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Matrix

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a fixed field of matrices applied to a path. -/
theorem formVelocity_matForm (T : M → Matrix (Fin 3) (Fin 3) ℝ) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (t : ℝ) :
    formVelocity (fun s => matForm T (A s)) t = matForm T (formVelocity A t) := by
  funext a x
  exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun b _ =>
    (hasDerivAt_formVelocity hA t b x).const_smul (T x a b)).deriv

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- The derivative of the gradient at the time `t` and the connection `A`, at the form `b`. -/
def homotopyGradientDeriv (t : ℝ) (A b : Form M) : Form M :=
  matForm (cofactorField e (H.frame t))
    ((1 - Real.smoothTransition t) • P.gradientDeriv π
        (matForm ((H.frame t).transition e) A) (matForm ((H.frame t).transition e) b) +
      Real.smoothTransition t • matForm (cofactorField e' e)
        (P'.gradientDeriv π' (matForm (e.transition e') (matForm ((H.frame t).transition e) A))
          (matForm (e.transition e') (matForm ((H.frame t).transition e) b))) +
      P.gradientDeriv (coeffElement H t)
        (matForm ((H.frame t).transition e) A) (matForm ((H.frame t).transition e) b))

variable [CompactSpace M]

/-- **The chain rule for the gradient of interpolating data**, with the derivative by name. -/
theorem hasDerivAt_homotopyGradient_velocity (t : ℝ) {C : ℝ → Form M} (hC : IsSmoothPath C)
    (hc : ∀ s, IsConnection (C s)) (s : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun r => H.gradient t (C r) a x)
      (homotopyGradientDeriv H t (C s) (formVelocity C s) a x) s := by
  set U := (H.frame t).transition e
  have hN : cofactorField e' e =
      fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ := funext fun x => by
    have hu : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
    rw [cofactorField, ← congrFun (inv_transition e e') x, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose])]
  have hC₁ : IsSmoothPath fun r => matForm U (C r) := isSmoothPath_matForm
    (fun i j => (contMDiff_transition _ _ i j).comp contMDiff_snd) hC
  have hc₁ : ∀ r, IsConnection (matForm U (C r)) := fun r => isConnection_matForm _ _ (hc r)
  have hC₂ := isSmoothPath_matForm (T := fun _ => e.transition e')
    (fun i j => (contMDiff_transition _ _ i j).comp contMDiff_snd) hC₁
  have hc₂ : ∀ r, IsConnection (matForm (e.transition e') (matForm U (C r))) := fun r =>
    isConnection_matForm _ _ (hc₁ r)
  have h1 := fun b => hasDerivAt_gradient_path (P := P) (π := π) hC₁ hc₁ s b x
  have h2 := fun b => hasDerivAt_gradient_path (P := P') (π := π') hC₂ hc₂ s b x
  have h3 := fun b => hasDerivAt_gradient_path (P := P) (π := coeffElement H t) hC₁ hc₁ s b x
  simp only [formVelocity_matForm _ hC₁, formVelocity_matForm _ hC] at h1 h2 h3
  refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun b _ =>
    ((((h1 b).const_smul (1 - Real.smoothTransition t)).fun_add
      ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun c _ =>
        (h2 c).const_smul (cofactorField e' e x b c)).const_smul
          (Real.smoothTransition t))).fun_add
      (h3 b)).const_smul (cofactorField e (H.frame t) x a b)).congr_deriv ?_
        |>.congr_of_eventuallyEq (.of_forall fun r => ?_)
  · simp [homotopyGradientDeriv, U, matForm, Pi.add_apply, Pi.smul_apply]
  · rw [hN]
    simp [Homotopy.gradient, Homotopy.baseGradient, matForm, PerturbationFamily.gradient,
      cofactorField, U, coeffElement, Homotopy.matrix, ← inv_transition e (H.frame t)]

/-- **The derivative of the gradient along a line** is the derivative by name. -/
theorem deriv_homotopyGradient_line (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) (x : M) :
    deriv (fun r : ℝ => H.gradient t (A + r • b) a x) 0 = homotopyGradientDeriv H t A b a x := by
  have hC : IsSmoothPath fun r : ℝ => A + r • b := fun c =>
    ((hA c).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb c).1.comp contMDiff_snd))
  have hv : formVelocity (fun r : ℝ => A + r • b) 0 = b := by
    funext c y
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const (b c y)).const_add
      (A c y)).congr_deriv (one_smul _ _)).deriv
  simpa [hv] using (hasDerivAt_homotopyGradient_velocity H t hC
    (fun r => hA.add (hb.smul r)) 0 a x).deriv

/-- The derivative at a connection maps connections to connections. -/
theorem isConnection_homotopyGradientDeriv (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : IsConnection (homotopyGradientDeriv H t A b) := by
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  exact isConnection_matForm_cofactor _ _
    ((((isConnection_gradientDeriv P π hA₁ hb₁).smul _).add
      ((isConnection_matForm_cofactor _ _ (isConnection_gradientDeriv P' π'
        (isConnection_matForm _ _ hA₁) (isConnection_matForm _ _ hb₁))).smul _)).add
      (isConnection_gradientDeriv P (coeffElement H t) hA₁ hb₁))

/-- The derivative is additive. -/
theorem homotopyGradientDeriv_add (t : ℝ) {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) :
    homotopyGradientDeriv H t A (b + c) =
      homotopyGradientDeriv H t A b + homotopyGradientDeriv H t A c := by
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  have hc₁ := isConnection_matForm (H.frame t) e hc
  simp only [homotopyGradientDeriv]
  rw [← matForm_add]
  refine congrArg _ ?_
  simp only [matForm_add, gradientDeriv_add P _ hA₁ hb₁ hc₁,
    gradientDeriv_add P' _ (isConnection_matForm _ _ hA₁) (isConnection_matForm _ _ hb₁)
      (isConnection_matForm _ _ hc₁), smul_add]
  abel

/-- The derivative is homogeneous. -/
theorem homotopyGradientDeriv_smul (t r : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    homotopyGradientDeriv H t A (r • b) = r • homotopyGradientDeriv H t A b := by
  have hA₁ := isConnection_matForm (H.frame t) e hA
  have hb₁ := isConnection_matForm (H.frame t) e hb
  simp only [homotopyGradientDeriv, matForm_smul, gradientDeriv_smul P _ hA₁ hb₁,
    gradientDeriv_smul P' _ (isConnection_matForm _ _ hA₁) (isConnection_matForm _ _ hb₁)]
  rw [← matForm_smul (cofactorField e (H.frame t))]
  simp only [smul_add, smul_comm r]

end FarTopology.InstantonClosed.Cylinder
