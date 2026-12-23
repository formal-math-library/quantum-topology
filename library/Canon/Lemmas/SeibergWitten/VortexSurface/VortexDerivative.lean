/-
The first derivatives of the explicit field along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexEquations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The derivatives of the vortex along a curve

The connection of the vortex along the zeros of a section `σ`, and the covariant derivatives of its
spinor, in terms of the radial vortex and the first derivatives of `σ`.

## Main results

* `SeibergWitten.VortexSurface.pathDirac_eq_sum`: the Dirac operator as a sum of derivatives.
* `SeibergWitten.VortexSurface.inner_vortexForm`: the connection along a tangent vector.
* `SeibergWitten.VortexSurface.pathDeriv_vortexSpinor`,
  `SeibergWitten.VortexSurface.spinorDeriv_vortexSpinor`: the derivatives of the spinor.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Right multiplication by the conjugate is adjoint to right multiplication. -/
theorem inner_mul_star_left (a b c : ℍ[ℝ]) : ⟪a * star b, c⟫ = ⟪a, c * b⟫ := by
  simp only [Quaternion.inner_def, star_mul, mul_assoc]

section Algebra

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {σ : ℍ[ℝ]}
  (hσ : imQ v * σ = σ * imQ n) (q : ℍ[ℝ])

include hv hn hσ

/-- The spinors of the second line are orthogonal to those of the first one. -/
theorem inner_alphaPart_left : ⟪alphaPart v n q, σ⟫ = ⟪q, σ⟫ := by
  have h1 : ⟪betaPart v n q, σ⟫ = 0 := re_mul_star_eq_zero hv hσ (imQ_mul_betaPart hv hn)
  conv_rhs => rw [← alphaPart_add_betaPart v n q, inner_add_left, h1, add_zero]

/-- The components of a spinor along a spinor of the first line. -/
theorem inner_smul_add_inner_smul : ⟪q, σ⟫ • σ + ⟪q, σ * imQ n⟫ • (σ * imQ n) =
    ‖σ‖ ^ 2 • (q - betaPart v n q) := by
  have hσ' : imQ v * (σ * imQ n) = σ * imQ n * imQ n := by rw [← mul_assoc, hσ]
  have h1 := (norm_sq_smul_eq hv hσ (imQ_mul_alphaPart (φ := q) hv hn)).1
  rw [← Quaternion.inner_def, inner_mul_star_left, hσ, inner_alphaPart_left hv hn hσ,
    inner_alphaPart_left hv hn hσ'] at h1
  rw [← h1, eq_sub_of_add_eq (alphaPart_add_betaPart v n q)]

/-- The product of a spinor of the first line with another spinor, by components. -/
theorem mul_imQ_mul_star_eq : σ * imQ n * star q =
    ⟪q, σ⟫ • imQ v + (⟪q, σ * imQ n⟫ : ℍ[ℝ]) + σ * imQ n * star (betaPart v n q) := by
  have hσ' : imQ v * (σ * imQ n) = σ * imQ n * imQ n := by rw [← mul_assoc, hσ]
  have hα := imQ_mul_alphaPart (φ := q) hv hn
  have h1 := (norm_sq_eq_add_commutator hv (σ * imQ n * star (alphaPart v n q))).1
  have h2 : imQ v * (σ * imQ n * star (alphaPart v n q)) -
      σ * imQ n * star (alphaPart v n q) * imQ v = 0 := by
    rw [mul_assoc _ _ (imQ v), star_mul_imQ hα, ← mul_assoc, ← mul_assoc, ← mul_assoc, hσ, sub_self]
  have h3 : ⟪σ * imQ n * star (alphaPart v n q), imQ v⟫ = ⟪q, σ⟫ := by
    rw [inner_mul_star_left, hα, inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn,
      mul_neg_one, inner_neg_right, neg_neg, real_inner_comm, inner_alphaPart_left hv hn hσ]
  have h4 : (σ * imQ n * star (alphaPart v n q)).re = ⟪q, σ * imQ n⟫ := by
    rw [← Quaternion.inner_def, real_inner_comm, inner_alphaPart_left hv hn hσ']
  rw [h2, norm_zero, zero_pow two_ne_zero, zero_div, sq_eq_zero_iff, norm_eq_zero, h3, h4,
    sub_sub, sub_eq_zero] at h1
  conv_lhs => rw [← alphaPart_add_betaPart v n q, star_add, mul_add, h1]
  rw [add_comm (_ : ℍ[ℝ]) (_ • _)]

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}

/-- The derivative of the squared norm. -/
theorem pathDeriv_norm_sq {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => ‖σ s z‖ ^ 2) t y h =
      2 * ⟪pathDeriv e σ t y h, σ t y⟫ := by
  rw [pathDeriv_comp (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2) hσ
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt,
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv, real_inner_comm]
  simp

/-- The gradient of the squared length of a section. -/
theorem pathGradient_norm_sq {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y)) :
    pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = (2 : ℝ) • normalVector e σ t y (σ t y) := by
  simp only [pathGradient, normalVector, pathDeriv_norm_sq hσ, Finset.smul_sum, smul_smul]

/-- The derivatives of a multiple. -/
theorem pathDeriv_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ → Y → ℝ}
    {f : ℝ → Y → W}
    (hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => c p.1 p.2) (t, y))
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => c s z • f s z) t y h =
      pathDeriv e c t y h • f t y + c t y • pathDeriv e f t y h :=
  pathDeriv_bilin (.lsmul ℝ ℝ) hc hf h

/-- The derivatives of a product of functions. -/
theorem pathDeriv_mul {c f : ℝ → Y → ℝ}
    (hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => c p.1 p.2) (t, y))
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => c s z * f s z) t y h =
      pathDeriv e c t y h * f t y + c t y * pathDeriv e f t y h :=
  pathDeriv_bilin (.mul ℝ ℝ) hc hf h

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The Dirac operator in terms of the covariant derivatives. -/
theorem pathDirac_eq_sum (P φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : pathDirac he u P φ t y =
    ∑ k, star (unit k) * spinorDeriv he u P φ t y (unit k) - dirac he u y 0 (φ t y) 0 := by
  have h1 := dirac_add he u y 0 (φ t y) 0 0 fun i => frameDeriv e i (φ t) y
  have h2 : dirac he u y 0 0 (fun i => frameDeriv e i (φ t) y) =
      ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y := by
    simp [dirac, SeibergWitten.spinorDeriv, clifford]
  have h0 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  have h3 : ∑ k, ⟪P t y, unit k⟫ • star (unit k) = star (P t y) := by
    ext <;> simp [Fin.sum_univ_four, h0, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h4 : ∑ k, star (unit k) * pathDeriv e φ t y (unit k) = deriv (fun s => φ s y) t -
      ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y := by
    have h5 (k : Fin 3) : star (unit k.succ) = -imQ (Pi.single k 1) := by
      fin_cases k <;> ext <;> simp [h0, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h6 (k : Fin 3) : pathDeriv e φ t y (unit k.succ) = frameDeriv e k (φ t) y := by
      fin_cases k <;> simp [pathDeriv, unit]
    have h7 : pathDeriv e φ t y (unit 0) = deriv (fun s => φ s y) t := by simp [pathDeriv, unit]
    rw [Fin.sum_univ_succ, h7]
    simp only [h5, h6, neg_mul, Finset.sum_neg_distrib]
    simp [unit, sub_eq_add_neg]
  rw [add_zero, zero_add, h2] at h1
  simp only [spinorDeriv, mul_sub, Finset.sum_sub_distrib, h4, pathDirac, h1]
  rw [← h3]
  simp only [Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  abel

/-- The terms of order zero in the connection of the vacuum of a section, times its squared norm. -/
def sectionTerm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : ℍ[ℝ] :=
  ∑ k, σ t y * imQ (direction he u y) * star (betaPart (v t y) (direction he u y)
    (pathDeriv e σ t y (unit k))) * unit k -
      σ t y * imQ (direction he u y) * star (dirac he u y 0 (σ t y) 0)

section Vortex

variable {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hn1 hv1 hσv in
/-- The Dirac operator of a section, turned by a right angle, in terms of normal vectors. -/
theorem mul_imQ_mul_star_pathDirac (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y) =
      imQ (v t y) * normalVector e σ t y (σ t y) +
        normalVector e σ t y (σ t y * imQ (direction he u y)) + sectionTerm he u v σ t y -
          (‖σ t y‖ ^ 2 / 2) • P t y := by
  set n := imQ (direction he u y)
  have h4 : pathDirac he u 0 σ t y =
      ∑ k, star (unit k) * pathDeriv e σ t y (unit k) - dirac he u y 0 (σ t y) 0 := by
    simp [pathDirac_eq_sum, spinorDeriv]
  have h5 : σ t y * n * (n * (star (σ t y) * P t y)) = -(‖σ t y‖ ^ 2 • P t y) := by
    have h6 : σ t y * n * (n * (star (σ t y) * P t y)) =
        σ t y * (n * n) * star (σ t y) * P t y := by noncomm_ring
    rw [h6, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one, neg_mul, neg_mul,
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.coe_mul_eq_smul]
  have h7 (k : Fin 4) : σ t y * n * (star (pathDeriv e σ t y (unit k)) * unit k) =
      imQ (v t y) * (⟪pathDeriv e σ t y (unit k), σ t y⟫ • unit k) +
        ⟪pathDeriv e σ t y (unit k), σ t y * n⟫ • unit k +
          σ t y * n * star (betaPart (v t y) (direction he u y)
            (pathDeriv e σ t y (unit k))) * unit k := by
    rw [← mul_assoc, mul_imQ_mul_star_eq (hv1 t y) (hn1 y) (hσv t y), add_mul, add_mul,
      smul_mul_assoc, mul_smul_comm, Quaternion.coe_mul_eq_smul]
  rw [pathDirac_eq_sub 0 P, h4]
  simp only [Pi.zero_apply, sub_zero, star_sub, star_sum, star_mul, star_star,
    Quaternion.star_smul, mul_sub, Finset.mul_sum, h7, Finset.sum_add_distrib, mul_smul_comm]
  rw [star_imQ, neg_mul, mul_neg, h5, sectionTerm, normalVector, normalVector, Finset.mul_sum]
  simp only [mul_smul_comm]
  module

include hg hρ hn hn1 hv hv1 hσ hσv

/-- The connection of the vortex along a tangent vector. -/
theorem inner_vortexForm (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ⟪vortexForm he u v g ρ P σ t y, h⟫ =
      (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪P t y, h⟫ -
        2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) * (⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫ +
          ⟪sectionTerm he u v σ t y, h⟫) := by
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have h1 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y =
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖) / 2) • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y :=
    pathGradient_eq_smul (pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv t y)
  have h2 : ⟪normalVector e σ t y (σ t y * imQ (direction he u y)), h⟫ =
      ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫ := by
    rw [normalVector, pathDeriv_eq_sum σ t y h, sum_inner, sum_inner]
    simp only [real_inner_smul_left, mul_comm]
  rw [vortexForm, h1, pathGradient_norm_sq hσ1, mul_imQ_mul_star_pathDirac hn1 hv1 hσv, ← h2,
    ← inner_add_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_sub_left]
  congr 1
  rw [two_mul (_ * _), mul_smul_comm, mul_smul_comm]
  module

variable (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
include hB

/-- The derivatives of the spinor of the vortex. -/
theorem pathDeriv_vortexSpinor (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e (vortexSpinor κ g ρ σ B) t y h =
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • (pathDeriv e σ t y h +
        (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫) • σ t y) +
      (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • pathDeriv e B t y h -
      (√(κ / 2) * ρ ^ 2 * ⟪pathDeriv e σ t y h, σ t y⟫ *
        (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
          Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))) •
            B t y := by
  have hG := contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ hσv
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hB1 := hB.mdifferentiableAt (x := (t, y)) (by simp)
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y) :=
    (isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (by simp)
  have hG1 : pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y h =
      ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫ := by
    rw [pathDeriv_profile hg hρ hn hn1 hv hv1 hσ hσv, pathDeriv_norm_sq hσ1]
    ring
  have hF {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => F (g (ρ * ‖σ p.1 p.2‖ : ℝ))) (t, y) :=
    (hF.comp_contMDiff hG).mdifferentiableAt (by simp)
  have hcomp {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (g (ρ * ‖σ t y‖ : ℝ))) :
      pathDeriv e (fun s z => F (g (ρ * ‖σ s z‖ : ℝ))) t y h =
        F' * (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫) := by
    rw [pathDeriv_comp (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) (hG.mdifferentiableAt (by simp))
      hF.differentiableAt, fderiv_eq_smul_deriv, hF.deriv, hG1, smul_eq_mul, mul_comm]
  have hc (x N : ℝ) : √(κ / 2) * (1 - (ρ * N * Real.exp x) ^ 2) * Real.exp (-x) =
      √(κ / 2) * Real.exp (-x) + -(√(κ / 2) * ρ ^ 2) * Real.exp x * N ^ 2 := by
    rw [Real.exp_neg]
    field_simp
    exact rfl
  have h2 : vortexSpinor κ g ρ σ B = fun s z =>
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ s z‖ : ℝ))) • σ s z +
        (√(κ / 2) * Real.exp (-g (ρ * ‖σ s z‖ : ℝ)) + -(√(κ / 2) * ρ ^ 2) *
          Real.exp (g (ρ * ‖σ s z‖ : ℝ)) * ‖σ s z‖ ^ 2) • B s z := by
    funext s z
    rw [← hc]
    rfl
  have hc1 := hF (F := fun x => ρ ^ 2 * √(2 * κ) * Real.exp x) (by fun_prop)
  have hc2 := hF (F := fun x => -(√(κ / 2) * ρ ^ 2) * Real.exp x) (by fun_prop)
  have hc3 := hF (F := fun x => √(κ / 2) * Real.exp (-x)) (by fun_prop)
  have hc4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y =>
      √(κ / 2) * Real.exp (-g (ρ * ‖σ p.1 p.2‖ : ℝ)) + -(√(κ / 2) * ρ ^ 2) *
        Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ)) * ‖σ p.1 p.2‖ ^ 2) (t, y) := hc3.add (hc2.mul hN)
  have h3 := pathDeriv_mul (e := e) (f := fun s z => ‖σ s z‖ ^ 2)
    (c := fun s z => -(√(κ / 2) * ρ ^ 2) * Real.exp (g (ρ * ‖σ s z‖ : ℝ))) hc2 hN h
  rw [h2, pathDeriv_add (hc1.smul hσ1) (hc4.smul hB1), pathDeriv_smul hc1 hσ1,
    pathDeriv_smul hc4 hB1, pathDeriv_add hc3 (hc2.mul hN), h3,
    pathDeriv_norm_sq hσ1, hcomp ((Real.hasDerivAt_exp _).const_mul _),
    hcomp ((Real.hasDerivAt_exp _).const_mul _), hcomp (((hasDerivAt_neg _).exp).const_mul _), hc]
  module

/-- The covariant derivative of the spinor of the vortex. -/
theorem spinorDeriv_vortexSpinor (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    spinorDeriv he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y h =
      (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) •
        ((1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • pathDeriv e σ t y h -
          ((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) •
            betaPart (v t y) (direction he u y) (pathDeriv e σ t y h) +
          (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪sectionTerm he u v σ t y, h⟫ -
            1 / 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪P t y, h⟫) •
              (σ t y * imQ (direction he u y))) +
      (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • (pathDeriv e B t y h -
            (1 / 2 * ⟪vortexForm he u v g ρ P σ t y, h⟫) • (B t y * imQ (direction he u y))) -
      (√(κ / 2) * ρ ^ 2 * ⟪pathDeriv e σ t y h, σ t y⟫ *
        (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
          Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))) •
            B t y := by
  have h1 := inner_smul_add_inner_smul (hv1 t y) (hn1 y) (hσv t y) (pathDeriv e σ t y h)
  have h2 := inner_vortexForm hg hρ hn hn1 hv hv1 hσ hσv P t y h
  rw [spinorDeriv, pathDeriv_vortexSpinor hg hρ hn hn1 hv hv1 hσ hσv hB, vortexSpinor, add_mul,
    smul_mul_assoc, smul_mul_assoc, h2, mul_smul _ ⟪pathDeriv e σ t y h, σ t y⟫ (σ t y),
    eq_sub_of_add_eq h1]
  module

end Vortex

end SeibergWitten.VortexSurface

