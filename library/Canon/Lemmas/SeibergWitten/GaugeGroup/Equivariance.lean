/-
The Seiberg-Witten map on the first-order jet of a gauge transformed pair.
-/
import Canon.SeibergWitten.Monopole
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# Pointwise equivariance of the Seiberg-Witten map

For a unit vector `n` the scalar `z` acts on spinors as right multiplication by the quaternion
`q = z.re - z.im • n`, which commutes with `n`.  The derivative `D` of `n` anticommutes with `n`,
so `q * D * n = D * n * q - 2 z.im • D`.  This is the one identity behind the equivariance of
the connection on spinors, and hence of the whole map.

## Main results

* `SeibergWitten.spinorDeriv_gaugeJet`: the connection commutes with gauge transformations.
* `SeibergWitten.spinorInner_spinorSMul_unit`, `SeibergWitten.quadratic_spinorSMul_unit`: the
  Hermitian product and the quadratic map only see the orbit of spinors.
* `SeibergWitten.seibergWittenAt_gaugeJet`: the map on the transformed jet.
-/

open Set Quaternion Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section Algebra

variable {n : Fin 3 → ℝ}

/-- An imaginary unit quaternion squares to minus one. -/
theorem imQ_mul_imQ_of_unit (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : imQ n * imQ n = -1 := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-- The quaternion of a complex scalar of modulus one has norm one. -/
theorem normSq_scalar_of_unit (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) : normSq ((z.re : ℍ[ℝ]) - z.im • imQ n) = 1 := by
  rw [normSq_def']
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination hz + z.im ^ 2 * hn

/-- Multiplication by complex scalars commutes. -/
theorem spinorSMul_comm (n : Fin 3 → ℝ) (z w : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z (spinorSMul n w ψ) = spinorSMul n w (spinorSMul n z ψ) := by
  simp only [spinorSMul, mul_assoc]
  congr 1
  simp only [sub_mul, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    smul_mul_assoc, mul_smul_comm, smul_sub]
  ext <;> simp <;> ring

/-- **The Hermitian product is invariant under complex scalars of modulus one.** -/
theorem spinorInner_spinorSMul_unit (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (ψ φ : ℍ[ℝ]) :
    spinorInner n (spinorSMul n z ψ) (spinorSMul n z φ) = spinorInner n ψ φ := by
  set q : ℍ[ℝ] := (z.re : ℍ[ℝ]) - z.im • imQ n with hq
  have hqq : q * star q = 1 := by
    rw [self_mul_star, hq, normSq_scalar_of_unit hn hz, Quaternion.coe_one]
  have hprod : ∀ p r : ℍ[ℝ], spinorSMul n z p * star (spinorSMul n z r) = p * star r := fun p r => by
    show p * q * star (r * q) = _
    rw [star_mul, mul_assoc, ← mul_assoc q, hqq, one_mul]
  simp only [spinorInner, spinorSMul_comm n Complex.I z, hprod]

/-- **The quadratic map is invariant under complex scalars of modulus one.** -/
theorem quadratic_spinorSMul_unit (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic n (spinorSMul n z ψ) v = quadratic n ψ v := by
  rw [quadratic, quadratic, ← spinorInner_spinorSMul_unit hn hz (clifford v ψ) ψ]
  simp only [clifford, spinorSMul, mul_assoc]

/-- **The polarised quadratic map is invariant under complex scalars of modulus one.** -/
theorem quadraticPolar_spinorSMul_unit (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n (spinorSMul n z ψ) (spinorSMul n z φ) v = quadraticPolar n ψ φ v := by
  simp only [quadraticPolar, ← quadratic_spinorSMul_unit hn hz (ψ + φ) v,
    ← quadratic_spinorSMul_unit hn hz (ψ - φ) v, spinorSMul, add_mul, sub_mul]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The derivative of a unit direction anticommutes with it, also where the direction is not
differentiable, as its derivative is then zero. -/
theorem frameDeriv_imQ_mul_add_mul_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (i : Fin 3) :
    frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x) +
      imQ (direction he u x) * frameDeriv e i (fun y => imQ (direction he u y)) x = 0 := by
  set N : M → ℍ[ℝ] := fun y => imQ (direction he u y) with hN
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) N x
  · have h1 := (hd.hasMFDerivAt.mul' hd.hasMFDerivAt).mfderiv
    have h2 : N * N = fun _ => (-1 : ℍ[ℝ]) := funext fun y =>
      imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu y))
    rw [h2, mfderiv_const] at h1
    have h3 := congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) h1
    exact (add_comm _ _).trans h3.symm
  · have h0 : frameDeriv e i N x = 0 := by
      simp only [frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hd]
      rfl
    rw [h0, zero_mul, mul_zero, add_zero]

/-- **The connection on spinors commutes with gauge transformations.**  The spinor is multiplied
by `z`, the one-form moves by `2 θ` and `z` has the logarithmic derivative `-i θ`. -/
theorem spinorDeriv_gaugeJet (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (z : ℂ) (θ : Fin 3 → ℝ)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he u x (a + (2 : ℝ) • θ) (spinorSMul (direction he u x) z ψ)
        (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) ψ
          + (spinorSMul (direction he u x) z (dψ j)
            - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x))) i =
      spinorSMul (direction he u x) z (spinorDeriv he u x a ψ dψ i) := by
  have hDN := frameDeriv_imQ_mul_add_mul_eq_zero he u hu x i
  have hNN := imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu x))
  simp only [spinorDeriv, spinorSMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize frameDeriv e i (fun y => imQ (direction he u y)) x = D at hDN ⊢
  generalize imQ (direction he u x) = N at hDN hNN ⊢
  have hND : N * D = -(D * N) := eq_neg_of_add_eq_zero_right hDN
  set q : ℍ[ℝ] := (z.re : ℍ[ℝ]) - z.im • N with hq
  have hqN : q * N = z.re • N + z.im • (1 : ℍ[ℝ]) := by
    simp [hq, sub_mul, Quaternion.coe_mul_eq_smul, hNN]
  have hNq : N * q = z.re • N + z.im • (1 : ℍ[ℝ]) := by
    simp [hq, mul_sub, Quaternion.mul_coe_eq_smul, hNN]
  have hkey : q * (D * N) = D * (N * q) - (2 * z.im) • D := by
    have hNDN : N * (D * N) = D := by
      rw [← mul_assoc, hND, neg_mul, mul_assoc, hNN, mul_neg_one, neg_neg]
    rw [hNq, hq, sub_mul, smul_mul_assoc, hNDN, Quaternion.coe_mul_eq_smul, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one]
    module
  have hθ : ((-Complex.I * θ i * z).re : ℍ[ℝ]) - (-Complex.I * θ i * z).im • N =
      θ i • (q * N) := by
    rw [hqN, Quaternion.coe_inj.2 (show (-Complex.I * θ i * z).re = θ i * z.im by simp),
      show (-Complex.I * θ i * z).im = -(θ i * z.re) by simp]
    rw [← mul_one ((θ i * z.im : ℝ) : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
    module
  rw [hθ]
  simp only [mul_assoc, hkey, hNq, hqN, mul_sub, mul_add, add_mul, sub_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub, mul_one]
  module

/-- The Dirac operator commutes with gauge transformations, on first-order jets. -/
theorem dirac_gaugeJet (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (z : ℂ) (θ : Fin 3 → ℝ)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x (a + (2 : ℝ) • θ) (spinorSMul (direction he u x) z ψ)
        (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) ψ
          + (spinorSMul (direction he u x) z (dψ j)
            - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x))) =
      spinorSMul (direction he u x) z (dirac he u x a ψ dψ) := by
  simp only [dirac, spinorDeriv_gaugeJet he u hu]
  simp only [clifford, spinorSMul, Finset.sum_mul, mul_assoc]

/-- The curvature only sees the one-form up to closed one-forms. -/
theorem curvature_add_two_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) {θ : Fin 3 → ℝ} {dθ : Fin 3 → Fin 3 → ℝ}
    (hθ : ∀ i j, dθ i j - dθ j i = ∑ k, structureFunction he i j k x * θ k) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he u x (a + (2 : ℝ) • θ) (fun l => da l + (2 : ℝ) • dθ l) i j =
      curvature he u x a da i j := by
  have h := hθ i j
  simp only [Fin.sum_univ_three] at h
  simp only [curvature, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  linear_combination 2 * h

/-- **The Seiberg-Witten map on the jet of a gauge transformed pair.**  With `z` the inverse of
the gauge transformation and `θ` its logarithmic derivative divided by `i`, the spinor component
is multiplied by `z` and the other one is unchanged. -/
theorem seibergWittenAt_gaugeJet (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (z : ℂ)
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (θ : Fin 3 → ℝ) (dθ : Fin 3 → Fin 3 → ℝ)
    (hθ : ∀ i j, dθ i j - dθ j i = ∑ k, structureFunction he i j k x * θ k)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he u η x ((spinorSMul (direction he u x) z ψ, a + (2 : ℝ) • θ),
        fun j => (spinorSMul (direction he u x) (-Complex.I * θ j * z) ψ
          + (spinorSMul (direction he u x) z (dψ j)
            - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x)),
          da j + (2 : ℝ) • dθ j)) =
      (spinorSMul (direction he u x) z (seibergWittenAt he u η x ((ψ, a), fun j => (dψ j, da j))).1,
        (seibergWittenAt he u η x ((ψ, a), fun j => (dψ j, da j))).2) := by
  refine Prod.ext (dirac_gaugeJet he u hu x z θ ψ a dψ) (funext fun k => ?_)
  simp only [seibergWittenAt, curvature_add_two_smul he u x hθ,
    quadratic_spinorSMul_unit (direction_sq_add_sq_add_sq he u (hu x)) hz]

end SeibergWitten
