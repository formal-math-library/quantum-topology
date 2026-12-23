/-
Moments of the traces of a Gaussian series of open diagrams in translated variables.
-/
import Canon.Lemmas.Jacobi.TensorColours.Gaussian
import Canon.Lemmas.WRT.FormalGaussTransport
import Canon.Lemmas.WRT.GaussianShift.ByParts
import Canon.Lemmas.WRT.GaussianShift.Raising
import Canon.Lemmas.WRT.OhtsukiCongruence.PolynomialSum
import Canon.Lemmas.WRT.PSUWeight.StrutRule

/-!
# Moments of traces of a Gaussian series of open diagrams

An orbit map raises degrees by the degree of a polynomial `D`, turns squared lengths into those of
the weights, has Wick pairings for its Gaussian moments against `D`, and is the image of a trace
map under operators fixing `D`. Then the traces of a Gaussian series, times `D`, have for their
formal moments the weight of the formal Gaussian integral, in the weights and in every translate
of them.

Route: the strut exponential leaves the orbit images of the perturbation as a Gaussian, whose
moments are read degree by degree; by parts the operators drop beside `D`, and translations keep
the moments.

## Main results

* `Jacobi.moments_mul_expQuadratic_mul_trace`
* `Jacobi.moments_expLinear_mul_translate_trace`
-/

noncomputable section

open Finset MvPolynomial FormalGauss

namespace Jacobi

variable {m : ℕ} {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  {f : ι → ι → ι → ℂ} (hf : IsStructureTensor f) {c : σ → ℂ} (hc : ∀ p, c p ≠ 0)
  {g₀ : ℕ} {D : MvPolynomial σ ℂ} (hD : D.IsHomogeneous g₀) (hD0 : D ≠ 0)
  {Φ Ψ : MvPolynomial (Colour m × ι) ℂ →ₗ[ℂ] MvPolynomial σ ℂ}
  (hΦ : ∀ k h, MvPolynomial.IsHomogeneous h k → (Φ h).IsHomogeneous (k + g₀))
  {U : ℕ → MvPolynomial σ ℂ} (hU0 : U 0 = 1) (hUh : ∀ i, (U i).IsHomogeneous i)
  (hUD : ∀ i ≠ 0, diffOperator (U i) D = 0)
  (hΨ : ∀ h, Φ h = ∑ i ∈ range ((Ψ h).totalDegree + 1), diffOperator (U i) (Ψ h))
  {g : Colour m → ℂ}
  (hsq : ∀ h, Φ ((∑ x, C (-g x / 2) * ∑ a, X (x, a) ^ 2) * h) =
    (∑ p, C (1 / (2 * c p)) * X p ^ 2) * Φ h)
  {κ : ℂ}
  (hmom : ∀ k h, MvPolynomial.IsHomogeneous h k →
    ∑ e ∈ (D * Φ h).support, pairing c e * (D * Φ h).coeff e =
      κ * wickPairing (formExtension ℂ m (Matrix.diagonal g)⁻¹) h)
  {G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}
  (hG : IsGaussian (Matrix.diagonal g) G)
  {W : PowerSeries ℂ}
  (hW : ∀ k, PowerSeries.coeff k W = ∑ d ∈ Icc k (4 * k),
    wickPairing (formExtension ℂ m (Matrix.diagonal g)⁻¹) (homogeneousComponent (2 * d - 2 * k)
      (tensorPolynomial ℂ m hf
        (GradedCompletion.component _ d (gaussianPerturbation (Matrix.diagonal g) G)))))

include hc hD hD0 hΦ hU0 hUh hUD hΨ hsq hmom hG hW in
/-- **The moments of the traces in the weights.** -/
theorem moments_mul_expQuadratic_mul_trace :
    IsSummable (PowerSeries.C D * (expQuadratic c * (PowerSeries.X ^ g₀ *
        PowerSeries.mk fun d => Ψ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G))))) ∧
      moments c (PowerSeries.C D * (expQuadratic c * (PowerSeries.X ^ g₀ *
        PowerSeries.mk fun d => Ψ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G))))) =
        PowerSeries.C κ * W := by
  set P : ℕ → MvPolynomial (Colour m × ι) ℂ := fun d => tensorPolynomial ℂ m hf
    (GradedCompletion.component _ d (gaussianPerturbation (Matrix.diagonal g) G)) with hP
  obtain ⟨hS, hM⟩ := coeff_moments_X_pow_mul_C_mul_map hD hΦ (f := P)
    (fun d => totalDegree_tensorPolynomial_le hf (hG.2 d) (GradedCompletion.component_mem _ _)) c
  set A := PowerSeries.X ^ g₀ *
    PowerSeries.mk fun d => Ψ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G))
  set B := PowerSeries.X ^ g₀ *
    PowerSeries.mk fun d => Φ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G)) with hB
  have heq : PowerSeries.C D * (expQuadratic c * B) =
      PowerSeries.X ^ g₀ * (PowerSeries.C D * PowerSeries.mk fun d => Φ (P d)) := by
    rw [← expQuadratic_mul_mk_orbit hf g c hsq G, hB]
    ring
  have hAB : ∀ d, PowerSeries.coeff d B = ∑ i ∈ range ((PowerSeries.coeff d A).totalDegree + 1),
      diffOperator (U i) (PowerSeries.coeff d A) := fun d => by
    simp only [A, hB, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    split_ifs
    · exact hΨ _
    · simp
  have hBs : IsSummable (PowerSeries.C D * (expQuadratic c * B)) := by
    rw [heq]
    exact hS
  clear_value A B
  obtain ⟨hA, hAm⟩ := moments_mul_expQuadratic_eq_of_eq_sum_diffOperator (c := c) hc hD hD0 hU0
    hUh hUD hBs (fun _ => Nat.lt_succ_self _) hAB
  refine ⟨hA, hAm.trans ?_⟩
  ext k
  rw [heq, hM, PowerSeries.coeff_C_mul, hW, mul_sum]
  exact sum_congr rfl fun d _ => hmom _ _ (homogeneousComponent_isHomogeneous _ _)

include hc hD hD0 hΦ hU0 hUh hUD hΨ hsq hmom hG hW in
/-- **The moments of the traces in translated weights**, the Gaussian and the linear exponential
of the translation removed. -/
theorem moments_expLinear_mul_translate_trace (s : σ → ℂ) (u : PowerSeries ℂ) :
    let R := PowerSeries.map MvPolynomial.C (u * PowerSeries.X ^ g₀) * (expQuadratic c *
      (expLinear (fun p => s p / c p) * PowerSeries.map (taylorShift s).toRingHom
        (PowerSeries.C D * PowerSeries.mk fun d =>
          Ψ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G)))))
    IsSummable R ∧ IsSummable (expLinear (fun p => -(s p / c p)) * R) ∧
      moments c (expLinear (fun p => -(s p / c p)) * R) = u * PowerSeries.C κ * W := by
  intro R
  obtain ⟨hA, hAm⟩ := moments_mul_expQuadratic_mul_trace hf hc hD hD0 hΦ hU0 hUh hUD hΨ hsq hmom
    hG hW
  simp only [R]
  generalize (PowerSeries.mk fun d =>
    Ψ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G))) = T at hA hAm ⊢
  rw [mul_left_comm] at hA hAm
  obtain ⟨hT, hTm⟩ := moments_expQuadratic_mul_translate hc s hA
  have hb : expLinear (fun p => -(s p / c p)) * expLinear (fun p => s p / c p) =
      (1 : PowerSeries (MvPolynomial σ ℂ)) := by
    rw [← expLinear_add, show ((fun p => -(s p / c p)) + fun p => s p / c p : σ → ℂ) = 0 by
      funext p; simp, expLinear_zero]
  generalize (taylorShift s).toRingHom = τ at hT hTm ⊢
  generalize hF : PowerSeries.map τ (PowerSeries.C D * T) = F
  have hX : PowerSeries.map τ (PowerSeries.C D * (PowerSeries.X ^ g₀ * T)) =
      PowerSeries.X ^ g₀ * F := by
    rw [mul_left_comm, map_mul, map_pow, PowerSeries.map_X, hF]
  rw [hX] at hT hTm
  generalize expLinear (fun p => -(s p / c p)) = L at hb ⊢
  set R' := PowerSeries.map MvPolynomial.C u * (expQuadratic c * (PowerSeries.X ^ g₀ * F)) with hR'
  have hR : L * (PowerSeries.map MvPolynomial.C (u * PowerSeries.X ^ g₀) *
      (expQuadratic c * (expLinear (fun p => s p / c p) * F))) = R' := by
    rw [hR', map_mul, map_pow, PowerSeries.map_X]
    linear_combination (PowerSeries.map MvPolynomial.C u * PowerSeries.X ^ g₀ * expQuadratic c *
      F) * hb
  have h2 : IsSummable R' := IsSummable.map_C_mul hT u
  rw [hR]
  refine ⟨?_, h2, ?_⟩
  · have h := (isExpType_expLinear fun p => s p / c p).mul_isSummable h2
    rwa [← hR, ← mul_assoc, mul_comm (expLinear _) L, hb, one_mul] at h
  · rw [hR', moments_map_C_mul hT, hTm, hAm, mul_assoc]

end Jacobi

end
