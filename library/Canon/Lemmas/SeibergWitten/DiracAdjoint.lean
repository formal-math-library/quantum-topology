/-
The Dirac operator and the curl of a frame are formally self-adjoint.
-/
import Canon.Lemmas.SeibergWitten.Dirac

/-!
# The Dirac operator and the curl are formally self-adjoint

In the frame model the operators of Seiberg-Witten theory are first-order operators on
quaternion-valued functions and on one-forms given by their components.  At every point the
difference of the two scalar products in which such an operator occurs is a divergence, for the
volume of the frame: the spin connection contributes the divergences of the frame fields, and the
other terms of order zero are symmetric.

## Main results

* `SeibergWitten.dirac_add_smul_form`: how the Dirac operator depends on the one-form.
* `SeibergWitten.re_mul_star_dirac_sub`: the Dirac operator is formally self-adjoint.
* `SeibergWitten.sum_mul_curvature_sub`: the curl is formally self-adjoint.
* `SeibergWitten.re_mul_star_imQ_mul`: Clifford multiplication and the quadratic map.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold Matrix

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

private theorem structureFunction_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : Fin 3) (x : M) :
    structureFunction he i j k x = -structureFunction he j i k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- The Dirac operator depends on the one-form through the term `-(1/2) c(a) ψ n`. -/
theorem dirac_add_smul_form (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (t : ℝ) (ψ : ℍ[ℝ])
    (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x (a + t • b) ψ dψ =
      dirac he u x a ψ dψ - (t / 2) • (imQ b * (ψ * imQ (direction he u x))) := by
  have hb : imQ b = ∑ i, b i • imQ (Pi.single i 1) := by
    ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [hb, Finset.sum_mul, Finset.smul_sum]
  simp only [dirac, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, smul_smul, ← mul_smul_comm, clifford, clifford, ← mul_sub]
  congr 1
  rw [spinorDeriv, spinorDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
    mul_div_right_comm, add_smul, ← sub_sub]

/-- Left multiplication by a quaternion has left multiplication by the conjugate as adjoint. -/
theorem re_mul_star_left_adjoint (g p q : ℍ[ℝ]) :
    (g * p * star q).re = (p * star (star g * q)).re := by
  simp
  ring

/-- Right multiplication by an imaginary quaternion is skew. -/
theorem re_mul_star_of_star_eq_neg {w : ℍ[ℝ]} (hw : star w = -w) (p q : ℍ[ℝ]) :
    (p * w * star q).re = -(p * star (q * w)).re := by
  rw [star_mul, hw, neg_mul, mul_neg, Quaternion.re_neg, neg_neg, mul_assoc]

private theorem star_imQ (v : Fin 3 → ℝ) : star (imQ v) = -imQ v := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

private theorem star_imQ_mul_imQ {v w : Fin 3 → ℝ} (h : w ⬝ᵥ v = 0) :
    star (imQ v * imQ w) = -(imQ v * imQ w) := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-- The spin connection contributes the divergences of the frame fields. -/
theorem sum_imQ_mul_spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    ∑ i, (imQ (Pi.single i 1) * spinCoeff he i x - star (imQ (Pi.single i 1) * spinCoeff he i x)) =
      ∑ i, (2 * frameDivergence he i x) • imQ (Pi.single i 1) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => structureFunction_swap he i j k x
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
    have := hc i i k
    linarith
  have sr : ∀ i, (spinCoeff he i x).re = 0 := fun _ => rfl
  have si : ∀ i, (spinCoeff he i x).imI = frameLeviCivitaCoeff he i 1 2 x := fun _ => rfl
  have sj : ∀ i, (spinCoeff he i x).imJ = frameLeviCivitaCoeff he i 2 0 x := fun _ => rfl
  have sk : ∀ i, (spinCoeff he i x).imK = frameLeviCivitaCoeff he i 0 1 x := fun _ => rfl
  ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK, sr, si, sj, sk,
    frameLeviCivitaCoeff, frameDivergence, h0, hc 1 0, hc 2 0, hc 2 1] <;> ring

/-- **The Dirac operator is formally self-adjoint**: the difference of the two scalar products is
the divergence of the vector field with components `Re ⟨ψ, c(e i) φ⟩`. -/
theorem re_mul_star_dirac_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (dn : Fin 3 → Fin 3 → ℝ)
    (hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x = imQ (dn i))
    (hk : ∀ i, direction he u x ⬝ᵥ dn i = 0)
    (a : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (dψ dφ : Fin 3 → ℍ[ℝ]) :
    (ψ * star (dirac he u x a φ dφ)).re - (dirac he u x a ψ dψ * star φ).re =
      ∑ i, ((dψ i * star (imQ (Pi.single i 1) * φ)).re
          + (ψ * star (imQ (Pi.single i 1) * dφ i)).re
          + frameDivergence he i x * (ψ * star (imQ (Pi.single i 1) * φ)).re) := by
  set n := direction he u x with hn
  have hN : star (imQ n) = -imQ n := star_imQ n
  have hW : ∀ i, star (imQ (dn i) * imQ n) = -(imQ (dn i) * imQ n) := fun i =>
    star_imQ_mul_imQ (hk i)
  have hG : ∀ i, (ψ * star (clifford (Pi.single i 1) (spinorDeriv he u x a φ dφ i))).re
      - (clifford (Pi.single i 1) (spinorDeriv he u x a ψ dψ i) * star φ).re =
      (dψ i * star (imQ (Pi.single i 1) * φ)).re + (ψ * star (imQ (Pi.single i 1) * dφ i)).re
        + (1 / 2) * (ψ * star ((imQ (Pi.single i 1) * spinCoeff he i x
          - star (imQ (Pi.single i 1) * spinCoeff he i x)) * φ)).re := by
    intro i
    have hE := star_imQ (Pi.single i 1)
    simp only [clifford]
    generalize imQ (Pi.single i 1) = e at hE ⊢
    have h1 : ∀ w : ℍ[ℝ], star w = -w →
        (e * (ψ * w) * star φ).re = (ψ * star (e * (φ * w))).re := fun w hw => by
      rw [re_mul_star_left_adjoint, re_mul_star_of_star_eq_neg hw, hE, neg_mul, neg_mul, star_neg, mul_neg,
        Quaternion.re_neg, neg_neg, mul_assoc]
    have h2 : (e * dψ i * star φ).re = -(dψ i * star (e * φ)).re := by
      rw [re_mul_star_left_adjoint, hE, neg_mul, star_neg, mul_neg, Quaternion.re_neg]
    have h3 : (e * (spinCoeff he i x * ψ) * star φ).re =
        (ψ * star (star (e * spinCoeff he i x) * φ)).re := by
      rw [← mul_assoc, re_mul_star_left_adjoint]
    have h4 := h1 _ hN
    have h5 : (e * (ψ * imQ (dn i) * imQ n) * star φ).re =
        (ψ * star (e * (φ * imQ (dn i) * imQ n))).re := by
      rw [mul_assoc ψ, mul_assoc φ]
      exact h1 _ (hW i)
    have hl : ∀ (p q₁ q₂ q₃ q₄ : ℍ[ℝ]) (r : ℝ),
        (p * star (e * (q₁ + (1 / 2 : ℝ) • q₂ - (1 / 2 : ℝ) • q₃ - r • q₄))).re =
          (p * star (e * q₁)).re + 1 / 2 * (p * star (e * q₂)).re
            - 1 / 2 * (p * star (e * q₃)).re - r * (p * star (e * q₄)).re := by
      intro p q₁ q₂ q₃ q₄ r
      simp only [mul_add, mul_sub, mul_smul_comm, star_add, star_sub, Quaternion.star_smul,
        Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
    have hr : ∀ (q p₁ p₂ p₃ p₄ : ℍ[ℝ]) (r : ℝ),
        (e * (p₁ + (1 / 2 : ℝ) • p₂ - (1 / 2 : ℝ) • p₃ - r • p₄) * star q).re =
          (e * p₁ * star q).re + 1 / 2 * (e * p₂ * star q).re
            - 1 / 2 * (e * p₃ * star q).re - r * (e * p₄ * star q).re := by
      intro q p₁ p₂ p₃ p₄ r
      simp only [mul_add, mul_sub, mul_smul_comm, add_mul, sub_mul, smul_mul_assoc,
        Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
    rw [spinorDeriv, spinorDeriv, hdq, ← hn, hl, hr, h2, h3, h4, h5, sub_mul, star_sub, mul_sub,
      Quaternion.re_sub, mul_assoc e]
    ring
  have hS := congrArg (fun q => (ψ * star (q * φ)).re) (sum_imQ_mul_spinCoeff he x)
  simp only [Fin.sum_univ_three, add_mul, star_add, mul_add, Quaternion.re_add, smul_mul_assoc,
    Quaternion.star_smul, mul_smul_comm, Quaternion.re_smul, smul_eq_mul] at hS
  simp only [dirac, Fin.sum_univ_three, star_add, mul_add, add_mul, Quaternion.re_add]
  linear_combination hG 0 + hG 1 + hG 2 + 1 / 2 * hS

/-- The curvature is affine in the jet of the one-form. -/
theorem curvature_add_smul_jet (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ)
    (t : ℝ) (i j : Fin 3) :
    curvature he u x (a + t • b) (da + t • db) i j =
      curvature he u x a da i j + t * (curvature he u x b db i j - curvature he u x 0 0 i j) := by
  simp only [curvature, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  ring

/-- **The curl is formally self-adjoint**: the difference of the two scalar products is the
divergence of the vector product. -/
theorem sum_mul_curvature_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ) :
    ∑ k, b k * (curvature he u x a da (k + 1) (k + 2) - curvature he u x 0 0 (k + 1) (k + 2))
      - ∑ k, a k * (curvature he u x b db (k + 1) (k + 2)
        - curvature he u x 0 0 (k + 1) (k + 2)) =
      ∑ i, ((da i (i + 1) * b (i + 2) - da i (i + 2) * b (i + 1))
        + (a (i + 1) * db i (i + 2) - a (i + 2) * db i (i + 1))
        + frameDivergence he i x * (a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1))) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => structureFunction_swap he i j k x
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
    have := hc i i k
    linarith
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [curvature, frameDivergence, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, h0,
    hc 1 0, hc 2 0, hc 2 1, Pi.zero_apply]
  ring

/-- The scalar product of a spinor with its image under `c(b)` and right multiplication by the
direction is the value of the quadratic map. -/
theorem re_mul_star_imQ_mul (n b : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    (ψ * star (imQ b * (ψ * imQ n))).re =
      -(2 * ∑ k, b k * (quadratic n ψ (Pi.single k 1)).im) := by
  simp [quadratic, spinorInner, clifford, spinorSMul, Fin.sum_univ_three, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK]
  ring

end SeibergWitten
