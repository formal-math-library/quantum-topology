/-
The Seiberg-Witten map is orthogonal to the orbits of the gauge group, up to the exterior
derivative of the perturbation.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.SpinRotation
import Canon.Lemmas.SeibergWitten.DiracAdjoint
import Mathlib.Algebra.Order.Chebyshev
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock

/-!
# The Seiberg-Witten map and the infinitesimal gauge action

The infinitesimal gauge transformation `i w`, for a real function `w`, moves the configuration
`(ψ, A₀ + i a)` in the direction `(-w i ψ, 2 i dw)`; in the quaternionic frame model this is the
pair `(w ψ n, 2 dw)`, with `n` the direction of the vector field of the spin-c structure.

At every point of a manifold with a frame, the scalar product of the perturbed Seiberg-Witten
map with this direction is minus one half of two divergences, for the volume of the frame, minus
twice the value on the frame of `dw ∧ (F_{A₀} / i + η)`
(`SeibergWitten.configurationPairing_seibergWittenAt_gaugeDirectionJet`): the divergence of
`w q(ψ) / i` is `w Re ⟨D_A ψ, -i ψ⟩ + q(ψ) (dw) / i`, and the exterior derivative of `a` pairs
with `dw` to a divergence because the second derivatives of `w` along the frame differ by the
derivative along the bracket of the frame fields.

On a compact Hausdorff manifold without boundary the divergences integrate to zero, and so does
`dw ∧ F_{A₀}`, the curvature of the base gauge field being closed: its components are
`-n · (e_j n × e_k n)`, the pull-back by `n` of the area form of the sphere
(`SeibergWitten.integral_sum_frameDeriv_mul_curvature_zero`).  Hence the integral of the scalar
product of the Seiberg-Witten map with the gauge direction is `-2 ∫ dw ∧ η`
(`SeibergWitten.integral_configurationPairing_seibergWittenAt_gaugeDirectionField`): the weak
form of `G^* ∘ SW_η = -2 d^* (∗η)`.

## Main definitions and results

* `SeibergWitten.gaugeDirectionJet`: the first-order jet of the gauge direction.
* `SeibergWitten.configurationPairing_seibergWittenAt_gaugeDirectionJet`: the pointwise
  identity.
* `SeibergWitten.sum_re_imQ_mul_deriv_eq_zero`: the algebra of the Bianchi identity for the
  pull-back of the area form of the sphere, in a frame.
* `SeibergWitten.integral_sum_frameDeriv_mul_curvature_zero`: the curvature of the base gauge
  field is closed in the weak sense.
* `SeibergWitten.gaugeDirectionField`, `SeibergWitten.gaugeDirectionField_jet`: the gauge
  direction of a continuously differentiable pair, and its derivatives.
* `SeibergWitten.integral_configurationPairing_seibergWittenAt_gaugeDirectionField`: the
  integral identity.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The first-order jet of the infinitesimal gauge transformation `i w` applied to the
configuration with jet `J`: the pair `(-w i ψ, 2 dw)` of Proposition (I, 2.8), that is
`(w ψ n, 2 dw)` in the quaternions, with its derivatives by the product rule.  Here `n` is the
direction of the field with derivatives `dn`, and `dw`, `ddw` are the first and second
derivatives of `w`. -/
def gaugeDirectionJet (n : Fin 3 → ℝ) (dn : Fin 3 → Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (w : ℝ) (dw : Fin 3 → ℝ)
    (ddw : Fin 3 → Fin 3 → ℝ) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  ((w • (J.1.1 * imQ n), (2 : ℝ) • dw),
    fun i => (dw i • (J.1.1 * imQ n) + w • ((J.2 i).1 * imQ n + J.1.1 * imQ (dn i)),
      (2 : ℝ) • ddw i))

/-- **The Seiberg-Witten map against the infinitesimal gauge action**, at a point `x` of a
manifold with a frame where the direction of `u` has length one, with derivatives `dn i` along
the frame.  The scalar product of the perturbed Seiberg-Witten map at the jet `J` with the gauge
direction of `w` is minus one half of two divergences for the volume of the frame (of the
boundary forms `SeibergWitten.chernSimonsDiracBoundary` on the pairs and on their one-form
parts: the derivative parts `SeibergWitten.chernSimonsDiracDivergence` and the components times
the divergences of the frame fields) minus twice the value on the frame of
`dw ∧ (F_{A₀} / i + η)`.  The second derivatives `ddw i j` of `w`, first along `e j` and then
along `e i`, commute up to the derivative along the bracket of the frame fields. -/
theorem configurationPairing_seibergWittenAt_gaugeDirectionJet (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (dn : Fin 3 → Fin 3 → ℝ)
    (hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x = imQ (dn i))
    (hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (w : ℝ) (dw : Fin 3 → ℝ)
    (ddw : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, ddw i j - ddw j i = ∑ k, structureFunction he i j k x * dw k) :
    configurationPairing (seibergWittenAt he u η x J)
        (gaugeDirectionJet (direction he u x) dn J w dw ddw).1 =
      -(1 / 2) * (chernSimonsDiracDivergence J
          (gaugeDirectionJet (direction he u x) dn J w dw ddw)
        + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i J.1
          (gaugeDirectionJet (direction he u x) dn J w dw ddw).1
        + (chernSimonsDiracDivergence ((0, J.1.2), fun i => (0, (J.2 i).2))
            ((0, (2 : ℝ) • dw), fun i => (0, (2 : ℝ) • ddw i))
          + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (0, J.1.2)
            (0, (2 : ℝ) • dw)))
      - 2 * ∑ k, dw k * (curvature he u x 0 0 (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x]) := by
  obtain ⟨⟨ψ, a⟩, dJ⟩ := J
  set n := direction he u x with hndef
  set dψ : Fin 3 → ℍ[ℝ] := fun i => (dJ i).1
  set da : Fin 3 → Fin 3 → ℝ := fun i => (dJ i).2
  have hN : imQ n * imQ n = -1 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith
  -- the part of the one-form: the derivatives of `w` commute up to the bracket
  have hF : ∀ k, curvature he u x ((2 : ℝ) • dw) (fun i => (2 : ℝ) • ddw i) (k + 1) (k + 2) =
      curvature he u x 0 0 (k + 1) (k + 2) := fun k => by
    have := hsym (k + 1) (k + 2)
    simp only [Fin.sum_univ_three] at this
    simp only [curvature, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three]
    linear_combination 2 * this
  have h2 := sum_mul_curvature_sub he u x a ((2 : ℝ) • dw) da fun i => (2 : ℝ) • ddw i
  simp only [hF, sub_self, mul_zero, Finset.sum_const_zero, sub_zero] at h2
  -- the part of the spinor
  have h1 : (dirac he u x a ψ dψ * star (w • (ψ * imQ n))).re =
      -(1 / 2) * ∑ i, ((dψ i * star (imQ (Pi.single i 1) * (w • (ψ * imQ n)))).re
          + (ψ * star (imQ (Pi.single i 1)
            * (dw i • (ψ * imQ n) + w • (dψ i * imQ n + ψ * imQ (dn i))))).re
          + frameDivergence he i x * (ψ * star (imQ (Pi.single i 1) * (w • (ψ * imQ n)))).re)
        - ∑ k, dw k * (quadratic n ψ (Pi.single k 1)).im := by
    have hs : star (imQ n) = -imQ n := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have hr : ∀ p : ℍ[ℝ], (p * star (ψ * imQ n)).re = -(ψ * star (p * imQ n)).re := fun p => by
      rw [← re_mul_star_of_star_eq_neg hs, ← Quaternion.re_star, star_mul, star_star]
    have hl : ∀ (i : Fin 3) (p q : ℍ[ℝ]), (p * star (imQ (Pi.single i 1) * q)).re =
        -(imQ (Pi.single i 1) * p * star q).re := fun i p q => by
      have : star (imQ (Pi.single i 1)) = -imQ (Pi.single i 1) := by
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [re_mul_star_left_adjoint, this, neg_mul, star_neg, mul_neg, Quaternion.re_neg, neg_neg]
    have hz : ∀ i, (ψ * star (imQ (Pi.single i 1) * ψ)).re = 0 := fun i => by
      have h := hl i ψ ψ
      have h' : (imQ (Pi.single i 1) * ψ * star ψ).re =
          (ψ * star (imQ (Pi.single i 1) * ψ)).re := by
        rw [← Quaternion.re_star, star_mul, star_star]
      linarith
    have hi : ∀ i, (clifford (Pi.single i 1) (spinorDeriv he u x a ψ dψ i)
        * star (ψ * imQ n)).re =
        -(ψ * star (imQ (Pi.single i 1) * (dψ i * imQ n))).re
          - 1 / 2 * (ψ * star (imQ (Pi.single i 1) * spinCoeff he i x * (ψ * imQ n))).re
          - 1 / 2 * (ψ * star (imQ (Pi.single i 1) * (ψ * imQ (dn i)))).re := fun i => by
      have h : clifford (Pi.single i 1) (spinorDeriv he u x a ψ dψ i) * imQ n =
          imQ (Pi.single i 1) * (dψ i * imQ n)
            + (1 / 2 : ℝ) • (imQ (Pi.single i 1) * spinCoeff he i x * (ψ * imQ n))
            + (1 / 2 : ℝ) • (imQ (Pi.single i 1) * (ψ * imQ (dn i)))
            + (a i / 2) • (imQ (Pi.single i 1) * ψ) := by
        rw [clifford, spinorDeriv, hdq, ← hndef]
        simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
          hN, mul_neg, mul_one, smul_neg, sub_neg_eq_add]
      rw [hr, h]
      simp only [star_add, Quaternion.star_smul, mul_add, mul_smul_comm, Quaternion.re_add,
        Quaternion.re_smul, smul_eq_mul, hz]
      ring
    have hA : ∀ i, (dψ i * star (imQ (Pi.single i 1) * (ψ * imQ n))).re =
        (ψ * star (imQ (Pi.single i 1) * (dψ i * imQ n))).re := fun i => by
      rw [hl, hr, neg_neg, mul_assoc]
    have hV : ∀ i, (ψ * star (imQ (Pi.single i 1) * (ψ * imQ n))).re =
        -(2 * (quadratic n ψ (Pi.single i 1)).im) := fun i => by
      simpa [Pi.single_apply] using re_mul_star_imQ_mul n (Pi.single i 1) ψ
    have hG : ∀ i, (ψ * star ((imQ (Pi.single i 1) * spinCoeff he i x
        - star (imQ (Pi.single i 1) * spinCoeff he i x)) * (ψ * imQ n))).re =
        2 * (ψ * star (imQ (Pi.single i 1) * spinCoeff he i x * (ψ * imQ n))).re := fun i => by
      rw [sub_mul, star_sub, mul_sub, Quaternion.re_sub, ← re_mul_star_left_adjoint, hr,
        mul_assoc _ ψ]
      ring
    have hS := congrArg (fun q => (ψ * star (q * (ψ * imQ n))).re) (sum_imQ_mul_spinCoeff he x)
    simp only [Fin.sum_univ_three, add_mul, star_add, mul_add, Quaternion.re_add, smul_mul_assoc,
      Quaternion.star_smul, mul_smul_comm, Quaternion.re_smul, smul_eq_mul, hG] at hS
    simp only [dirac, Fin.sum_univ_three, add_mul, mul_add, star_add, Quaternion.star_smul,
      mul_smul_comm, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, hi, hA, hV] at hS ⊢
    linear_combination -(w / 4) * hS
  simp only [configurationPairing, seibergWittenAt, gaugeDirectionJet,
    chernSimonsDiracDivergence, chernSimonsDiracBoundary_apply, dotProduct, Fin.sum_univ_three,
    zero_mul, Quaternion.re_zero, zero_add, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 - h2

end Pointwise

/-- The algebra of the Bianchi identity, in a frame with structure constants `c`, for the
pull-back of the area form of the sphere by a map `n` of length one, with first derivatives
`d j` orthogonal to `n` and second derivatives `h k j` which commute up to the derivative along
the bracket: the sum over `k` of the derivative along the `k`-th field of
`Re (n (d (k + 1)) (d (k + 2)))`, computed by the product rule, and of this component times the
divergence `∑ j, c j k j` of the `k`-th field, vanishes. -/
theorem sum_re_imQ_mul_deriv_eq_zero (n : Fin 3 → ℝ) (d : Fin 3 → Fin 3 → ℝ)
    (h : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hc : ∀ i j k, c i j k = -c j i k)
    (hsym : ∀ k j, h k j - h j k = ∑ m, c k j m • d m)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hk : ∀ j, n ⬝ᵥ d j = 0) :
    ∑ k : Fin 3, ((imQ (d k) * imQ (d (k + 1)) * imQ (d (k + 2))
      + imQ n * imQ (h k (k + 1)) * imQ (d (k + 2))
      + imQ n * imQ (d (k + 1)) * imQ (h k (k + 2))).re
      + (∑ j, c j k j) * (imQ n * imQ (d (k + 1)) * imQ (d (k + 2))).re) = 0 := by
  have h0 : ∀ i k, c i i k = 0 := fun i k => by
    have := hc i i k
    exact self_eq_neg.1 this
  have hk0 := hk 0
  have hk1 := hk 1
  have hk2 := hk 2
  have s10 := hsym 1 0
  have s20 := hsym 2 0
  have s21 := hsym 2 1
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [sub_eq_iff_eq_add] at s10 s20 s21
  simp only [Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, s10, s20, s21,
    dotProduct] at hk0 hk1 hk2 ⊢
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h0, hc 1 0, hc 2 0, hc 2 1]
  linear_combination
    (3 * (d 0 0 * (d 1 1 * d 2 2 - d 1 2 * d 2 1) - d 0 1 * (d 1 0 * d 2 2 - d 1 2 * d 2 0)
      + d 0 2 * (d 1 0 * d 2 1 - d 1 1 * d 2 0))) * hn
    - 3 * (n 0 * (d 1 1 * d 2 2 - d 1 2 * d 2 1) - n 1 * (d 1 0 * d 2 2 - d 1 2 * d 2 0)
      + n 2 * (d 1 0 * d 2 1 - d 1 1 * d 2 0)) * hk0
    - 3 * (n 0 * (d 2 1 * d 0 2 - d 2 2 * d 0 1) - n 1 * (d 2 0 * d 0 2 - d 2 2 * d 0 0)
      + n 2 * (d 2 0 * d 0 1 - d 2 1 * d 0 0)) * hk1
    - 3 * (n 0 * (d 0 1 * d 1 2 - d 0 2 * d 1 1) - n 1 * (d 0 0 * d 1 2 - d 0 2 * d 1 0)
      + n 2 * (d 0 0 * d 1 1 - d 0 1 * d 1 0)) * hk2

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The curvature of the base gauge field on the frame fields `e (k + 1), e (k + 2)` is the real
part of the product of the imaginary quaternions of the direction and of its two derivatives. -/
theorem curvature_zero_eq_re (he : IsLocalFrameOn I E ∞ e univ) (x : M) (k : Fin 3) :
    curvature he u x 0 0 (k + 1) (k + 2) =
      (imQ (direction he u x) * imQ (frameDeriv e (k + 1) (direction he u) x)
        * imQ (frameDeriv e (k + 2) (direction he u) x)).re := by
  simp only [curvature, dotProduct, cross_apply, Fin.sum_univ_three]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- **The curvature of the base gauge field is closed**, in the weak sense, on a Hausdorff,
σ-compact manifold without boundary with a smooth frame: for a field whose direction is smooth
of length one, with derivatives orthogonal to it, and a smooth function `w` with compact
support, the function `(dw ∧ F_{A₀} / i) (e 0, e 1, e 2)` is integrable with integral zero. -/
theorem integral_sum_frameDeriv_mul_curvature_zero [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hk : ∀ i x, direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    Integrable (fun x => ∑ k, frameDeriv e k w x * curvature he u x 0 0 (k + 1) (k + 2))
      (frameVolume e) ∧
    ∫ x, ∑ k, frameDeriv e k w x * curvature he u x 0 0 (k + 1) (k + 2) ∂frameVolume e = 0 := by
  set n := direction he u with hndef
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h10 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  -- the derivatives of the direction
  have hD : ∀ j, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (frameDeriv e j n) := fun j =>
    contMDiff_frameDeriv (hei j) hdir
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (n x) := imQCLM.contMDiff.comp hdir
  have hND : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (frameDeriv e j n x) := fun j =>
    imQCLM.contMDiff.comp (hD j)
  have hdN : ∀ i x, frameDeriv e i (fun y => imQ (n y)) x = imQ (frameDeriv e i n x) :=
    fun i x => frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt h10)
  have hdND : ∀ i j x, frameDeriv e i (fun y => imQ (frameDeriv e j n y)) x =
      imQ (frameDeriv e i (frameDeriv e j n) x) := fun i j x =>
    frameDeriv_clm_apply e i imQCLM ((hD j).mdifferentiableAt h10)
  -- the components of the curvature
  set F : Fin 3 → M → ℍ[ℝ] := fun k x =>
    imQ (n x) * imQ (frameDeriv e (k + 1) n x) * imQ (frameDeriv e (k + 2) n x) with hF
  have hNND : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (n x) * imQ (frameDeriv e k n x) :=
    fun k => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hN (hND k)
  have hFs : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F k) := fun k =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hNND (k + 1)) (hND (k + 2))
  have hc : ∀ k, ContMDiff I 𝓘(ℝ) 1 fun x => (F k x).re := fun k =>
    ((quaternionCoord 0).contMDiff.comp (hFs k)).of_le h1
  have hdF : ∀ k x, frameDeriv e k (fun y => (F k y).re) x =
      (imQ (frameDeriv e k n x) * imQ (frameDeriv e (k + 1) n x)
          * imQ (frameDeriv e (k + 2) n x)
        + imQ (n x) * imQ (frameDeriv e k (frameDeriv e (k + 1) n) x)
          * imQ (frameDeriv e (k + 2) n x)
        + imQ (n x) * imQ (frameDeriv e (k + 1) n x)
          * imQ (frameDeriv e k (frameDeriv e (k + 2) n) x)).re := by
    intro k x
    have e1 : frameDeriv e k (fun y => (F k y).re) x = (frameDeriv e k (F k) x).re :=
      frameDeriv_clm_apply e k (quaternionCoord 0) ((hFs k).mdifferentiableAt h10)
    have e2 := frameDeriv_fun_mul e k ((hNND (k + 1)).mdifferentiableAt h10 (x := x))
      ((hND (k + 2)).mdifferentiableAt h10)
    have e3 := frameDeriv_fun_mul e k (hN.mdifferentiableAt h10 (x := x))
      ((hND (k + 1)).mdifferentiableAt h10)
    have e4 : frameDeriv e k (F k) x =
        imQ (n x) * imQ (frameDeriv e (k + 1) n x)
          * frameDeriv e k (fun y => imQ (frameDeriv e (k + 2) n y)) x
        + (imQ (n x) * frameDeriv e k (fun y => imQ (frameDeriv e (k + 1) n y)) x
          + frameDeriv e k (fun y => imQ (n y)) x * imQ (frameDeriv e (k + 1) n x))
          * imQ (frameDeriv e (k + 2) n x) := by
      rw [← e3]
      exact e2
    rw [e1, e4, hdN, hdND, hdND]
    congr 1
    noncomm_ring
  -- integration by parts
  obtain ⟨i1, hint⟩ := integral_sum_frameDeriv_mul_eq_neg he (c := fun x k => (F k x).re) hc hw
    hcs
  have hcurv : ∀ x k, curvature he u x 0 0 (k + 1) (k + 2) = (F k x).re :=
    fun x k => curvature_zero_eq_re he x k
  simp only [hcurv]
  refine ⟨i1, ?_⟩
  rw [hint, neg_eq_zero]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.zero_apply, hdF]
  have hb := sum_re_imQ_mul_deriv_eq_zero (n x) (fun j => frameDeriv e j n x)
    (fun k j => frameDeriv e k (frameDeriv e j n) x)
    (fun i j k => structureFunction he i j k x)
    (fun i j k => structureFunction_swap he i j k x)
    (fun k j => frameDeriv_frameDeriv_sub he k j hdir x) (hn x) (fun j => hk j x)
  rw [show (∑ k : Fin 3, ((imQ (frameDeriv e k n x) * imQ (frameDeriv e (k + 1) n x)
          * imQ (frameDeriv e (k + 2) n x)
        + imQ (n x) * imQ (frameDeriv e k (frameDeriv e (k + 1) n) x)
          * imQ (frameDeriv e (k + 2) n x)
        + imQ (n x) * imQ (frameDeriv e (k + 1) n x)
          * imQ (frameDeriv e k (frameDeriv e (k + 2) n) x)).re
      + frameDivergence he k x * (F k x).re)) = 0 from hb, mul_zero]

/-- The infinitesimal gauge transformation `i w` applied to the pair `f = (ψ, a)`, for the spin-c
structure of the field `u`: the pair `(-w i ψ, 2 dw) = (w ψ n, 2 dw)`, with `n` the direction
of `u` and the one-form `2 dw` given by its components in the frame. -/
def gaugeDirectionField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (f : M → ℍ[ℝ] × (Fin 3 → ℝ)) (w : M → ℝ) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (w x • ((f x).1 * imQ (direction he u x)), (2 : ℝ) • fun k => frameDeriv e k w x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The gauge direction of a continuously differentiable pair and a smooth function, for a field
with smooth direction, is continuously differentiable, and its value and derivatives along the
frame form the jet `SeibergWitten.gaugeDirectionJet`. -/
theorem gaugeDirectionField_jet (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 f)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 (gaugeDirectionField he u f w) ∧
    ∀ x, (gaugeDirectionField he u f w x,
        fun i => frameDeriv e i (gaugeDirectionField he u f w) x) =
      gaugeDirectionJet (direction he u x) (fun i => frameDeriv e i (direction he u) x)
        (f x, fun i => frameDeriv e i f x) (w x) (fun k => frameDeriv e k w x)
        (fun i j => frameDeriv e i (frameDeriv e j w) x) := by
  set n := direction he u with hndef
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h11 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hw1 : ContMDiff I 𝓘(ℝ) 1 w := hw.of_le h1
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 fun x => imQ (n x) :=
    imQCLM.contMDiff.comp (hdir.of_le h1)
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 fun x => (f x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf
  have hψN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 fun x => (f x).1 * imQ (n x) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ hN
  have hdw : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 fun x k => frameDeriv e k w x :=
    contMDiff_pi_space.2 fun k =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hw).of_le h1
  have hG1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 fun x => w x • ((f x).1 * imQ (n x)) := hw1.smul hψN
  have hG2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 fun x => (2 : ℝ) • fun k => frameDeriv e k w x :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hdw
  have hG : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 (gaugeDirectionField he u f w) :=
    hG1.prodMk_space hG2
  refine ⟨hG, fun x => ?_⟩
  refine Prod.ext rfl (funext fun i => ?_)
  have e1 := frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
    (hG.mdifferentiableAt h11 (x := x))
  have e2 := frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
    (hG.mdifferentiableAt h11 (x := x))
  have e3 := frameDeriv_fun_smul e i (hw1.mdifferentiableAt h11 (x := x))
    (hψN.mdifferentiableAt h11)
  have e4 := frameDeriv_fun_mul e i (hψ.mdifferentiableAt h11 (x := x))
    (hN.mdifferentiableAt h11)
  have e5 := frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
    (hf.mdifferentiableAt h11 (x := x))
  have e6 := frameDeriv_clm_apply e i imQCLM ((hdir.of_le h1).mdifferentiableAt h11 (x := x))
  have e7 := frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
    (hdw.mdifferentiableAt h11 (x := x))
  have e8 : frameDeriv e i (fun x k => frameDeriv e k w x) x =
      fun j => frameDeriv e i (frameDeriv e j w) x := by
    funext j
    exact (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) j) (hdw.mdifferentiableAt h11 (x := x))).symm
  refine Prod.ext ?_ ?_
  · refine e1.symm.trans ?_
    refine e3.trans ?_
    rw [e4]
    simp only [ContinuousLinearMap.coe_fst'] at e5
    rw [e5]
    simp only [imQCLM_apply] at e6
    rw [e6]
    simp only [gaugeDirectionJet]
    rw [add_comm (frameDeriv e i w x • _), add_comm ((f x).1 * _)]
  · refine e2.symm.trans ?_
    refine e7.trans ?_
    rw [e8]
    rfl

/-- **The Seiberg-Witten map is orthogonal to the gauge orbits up to the exterior derivative of
the perturbation**, on a compact Hausdorff manifold without boundary with a smooth frame.  For
the spin-c structure of a field whose direction is smooth of length one, with derivatives
orthogonal to it, a perturbation with integrable components, a continuously differentiable pair
`f = (ψ, a)` and a smooth function `w`, the integral of the scalar product of the Seiberg-Witten
map at the jet of `f` with the gauge direction `(w ψ n, 2 dw)` is `-2` times the integral of
`(dw ∧ η) (e 0, e 1, e 2)`. -/
theorem integral_configurationPairing_seibergWittenAt_gaugeDirectionField [T2Space M]
    [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hk : ∀ i x, direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0)
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 f)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ∫ x, configurationPairing
        (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        (gaugeDirectionField he u f w x) ∂frameVolume e =
      -2 * ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e := by
  set n := direction he u with hndef
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h11 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hw1 : ContMDiff I 𝓘(ℝ) 1 w := hw.of_le h1
  have hdir1 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 n := hdir.of_le h1
  obtain ⟨hG, hjet⟩ := gaugeDirectionField_jet he hdir hf hw
  -- the one-form parts
  set L₀ : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) with hL₀
  have hL₀a : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ), L₀ v = (0, v.2) := fun v => rfl
  have hfa : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 fun x => L₀ (f x) :=
    L₀.contMDiff.comp hf
  have hGa : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1
      fun x => L₀ (gaugeDirectionField he u f w x) := L₀.contMDiff.comp hG
  have hdfa : ∀ i x, frameDeriv e i (fun x => L₀ (f x)) x = (0, (frameDeriv e i f x).2) :=
    fun i x => (frameDeriv_clm_apply e i L₀ (hf.mdifferentiableAt h11)).trans (hL₀a _)
  have hdGa : ∀ i x, frameDeriv e i (fun x => L₀ (gaugeDirectionField he u f w x)) x =
      (0, (frameDeriv e i (gaugeDirectionField he u f w) x).2) := fun i x =>
    (frameDeriv_clm_apply e i L₀ (hG.mdifferentiableAt h11)).trans (hL₀a _)
  obtain ⟨hI1, hZ1⟩ := integral_chernSimonsDiracDivergence he hf hG
  obtain ⟨hI2, hZ2⟩ := integral_chernSimonsDiracDivergence he hfa hGa
  obtain ⟨hI3, hZ3⟩ := integral_sum_frameDeriv_mul_curvature_zero he hdir hn hk hw
    (HasCompactSupport.of_compactSpace w)
  -- the perturbation term
  have hI4 : Integrable (fun x => ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x])
      (frameVolume e) := by
    refine integrable_finsetSum _ fun k _ => ?_
    have hc : Continuous (frameDeriv e k w) := continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hw1 le_rfl
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (hη k).bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun x => hC x (mem_univ x))
  -- the pointwise identity
  have key : ∀ x, configurationPairing
      (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        (gaugeDirectionField he u f w x) =
      -(1 / 2) * ((chernSimonsDiracDivergence (f x, fun i => frameDeriv e i f x)
          (gaugeDirectionField he u f w x,
            fun i => frameDeriv e i (gaugeDirectionField he u f w) x)
          + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (f x)
            (gaugeDirectionField he u f w x))
        + (chernSimonsDiracDivergence
          (L₀ (f x), fun i => frameDeriv e i (fun x => L₀ (f x)) x)
          (L₀ (gaugeDirectionField he u f w x),
            fun i => frameDeriv e i (fun x => L₀ (gaugeDirectionField he u f w x)) x)
          + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (L₀ (f x))
            (L₀ (gaugeDirectionField he u f w x))))
      - 2 * ∑ k, frameDeriv e k w x * curvature he u x 0 0 (k + 1) (k + 2)
      - 2 * ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] := by
    intro x
    have hA := configurationPairing_seibergWittenAt_gaugeDirectionJet he u η x
      (fun i => frameDeriv e i n x)
      (fun i => frameDeriv_imQ_direction_of_contMDiff he hdir1 i x) (hn x)
      (f x, fun i => frameDeriv e i f x) (w x) (fun k => frameDeriv e k w x)
      (fun i j => frameDeriv e i (frameDeriv e j w) x)
      (fun i j => frameDeriv_frameDeriv_sub he i j hw x)
    rw [← hjet x] at hA
    have e1 : ∀ i, frameDeriv e i (fun x => L₀ (f x)) x = (0, (frameDeriv e i f x).2) :=
      fun i => hdfa i x
    have e2 : ∀ i, frameDeriv e i (fun x => L₀ (gaugeDirectionField he u f w x)) x =
        (0, (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j w) x) := by
      intro i
      rw [hdGa i x]
      have h2 := congrArg (fun J => (J.2 i).2) (hjet x)
      exact congrArg (Prod.mk 0) h2
    rw [funext e1, funext e2, hL₀a, hL₀a]
    have hA' : configurationPairing
        (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        (gaugeDirectionField he u f w x) = _ := hA
    rw [hA']
    simp only [mul_add, Finset.sum_add_distrib]
    have e3 : (gaugeDirectionField he u f w x).2 = (2 : ℝ) • fun k => frameDeriv e k w x := rfl
    rw [e3]
    ring
  simp only [key]
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hI1 hI2, hZ1, hZ2, hZ3]
  · ring
  · exact (hI1.add hI2).const_mul _
  · exact hI3.const_mul _
  · exact ((hI1.add hI2).const_mul _).sub (hI3.const_mul _)
  · exact hI4.const_mul _

end Integral

end SeibergWitten
