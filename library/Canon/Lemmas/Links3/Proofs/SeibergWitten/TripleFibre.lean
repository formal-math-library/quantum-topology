/-
The principal part on the flat three-torus and the rotation of the triples by a gauge transformation
are given by the official notions.
-/
import Canon.Lemmas.SeibergWitten.TorusGaugeAction
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation
import Canon.Lemmas.SeibergWitten.TorusSolve
import Canon.Published3.SeibergWitten.LinearizedOperator
import Canon.Published3.SeibergWitten.TangentGaugeAction

/-!
# The fibres of the linearised Seiberg-Witten operator in the proofs

The proofs describe the linearised Seiberg-Witten operator on the Fourier modes of the flat
three-torus by its principal part, and rotate the spinor of a triple by a complex number.

* The principal part at `ξ` is the official principal symbol at the covector `ξ`, at every point of
  every three-manifold with a frame and at every configuration.
* The rotation of the triples by a number of modulus one is the official action of gauge
  transformations on tangent vectors, at a point.  Every other number is a real multiple of such a
  one, and every unit vector is the direction of a field on flat space.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace Published3.Links.TripleFibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The gauge action.**  The rotation of the triples by the inverse of the value of a gauge
transformation, for the direction of the field `u`, is the official action on the spinor and the
one-form, and keeps the function. -/
theorem gaugeRotation_direction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (γ : M → Circle) (v : M → ℍ[ℝ] × (Fin 3 → ℝ)) (f : ℝ) (x : M) :
    SeibergWitten.gaugeRotation (SeibergWitten.direction he u x) (γ x)⁻¹ ((v x).1, (v x).2, f) =
      ((SeibergWitten.tangentGaugeAction he u γ v x).1,
        (SeibergWitten.tangentGaugeAction he u γ v x).2, f) :=
  rfl

/-- **The rotation of the triples by any number.**  The rotation by `w`, for a unit vector `n`, is
given by the official action, on flat space with the constant field `n`, of the constant gauge
transformation `exp (-i arg w)`: the spinor is multiplied with the modulus of `w` besides. -/
theorem gaugeRotation_eq {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (w : ℂ) (φ : ℍ[ℝ])
    (b x : Fin 3 → ℝ) (f : ℝ) :
    SeibergWitten.gaugeRotation n w (φ, b, f) =
      (‖w‖ • (SeibergWitten.tangentGaugeAction isLocalFrameOn_stdFrame (fun _ => n)
        (fun _ => Circle.exp (-w.arg)) (fun _ => (φ, b)) x).1, b, f) := by
  have hd : SeibergWitten.direction isLocalFrameOn_stdFrame (fun _ => n) x = n := by
    simp only [SeibergWitten.direction, coeff_stdFrame, Fin.sum_univ_three, hn, Real.sqrt_one,
      inv_one, one_smul]
  obtain ⟨z, hz, hw⟩ : ∃ z : ℂ, ((Circle.exp (-w.arg) : ℂ))⁻¹ = z ∧ w = ‖w‖ * z := by
    refine ⟨_, rfl, ?_⟩
    rw [Circle.coe_exp, ← Complex.exp_neg]
    simp
  refine Prod.ext ?_ rfl
  change SeibergWitten.spinorSMul n w φ = ‖w‖ • SeibergWitten.spinorSMul _ _⁻¹ φ
  rw [hd, hz, SeibergWitten.spinorSMul_eq_re_smul_sub_im_smul,
    SeibergWitten.spinorSMul_eq_re_smul_sub_im_smul, smul_sub, smul_smul, smul_smul,
    ← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul, ← hw]

/-- **The principal symbol.**  The principal part of the operator on the Fourier modes of the flat
three-torus is the official principal symbol, whichever three-manifold, point and configuration the
symbol is taken at. -/
theorem torusPrincipalEnd_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (a ξ : Fin 3 → ℝ) :
    SeibergWitten.torusPrincipalEnd ξ = monopolePrincipalSymbol he u x ψ a ξ := by
  refine LinearMap.ext fun v => ?_
  change _ = SeibergWitten.linearizationSymbol he u x ψ a (0, fun i => ξ i • v)
  rw [SeibergWitten.torusPrincipalEnd_apply]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [SeibergWitten.torusPrincipal, SeibergWitten.linearizationSymbol,
      SeibergWitten.linearizationSpinor, SeibergWitten.dirac, SeibergWitten.spinorDeriv,
      SeibergWitten.clifford, SeibergWitten.spinorSMul, Fin.sum_univ_three]
    ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK] <;> ring
  · simp [SeibergWitten.torusPrincipal, SeibergWitten.linearizationSymbol,
      SeibergWitten.linearizationForm, SeibergWitten.quadraticPolar_eq, SeibergWitten.spinorInner,
      SeibergWitten.spinorSMul]
  · simp [SeibergWitten.torusPrincipal, SeibergWitten.linearizationSymbol,
      SeibergWitten.linearizationFunction, SeibergWitten.spinorInner]

end Published3.Links.TripleFibre
