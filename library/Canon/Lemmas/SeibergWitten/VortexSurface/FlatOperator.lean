/-
The linearised Seiberg-Witten equations at a flat vortex in terms of pairs of the plane.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialVortex

/-!
# The linearised equations at a flat vortex

In terms of pairs of the plane the linearised Seiberg-Witten equations at a flat vortex are the
linearised vortex equation and its formal adjoint in the normal planes, and derivatives along the
vortex.

## Main result

* `SeibergWitten.VortexSurface.IsFlatFrame.flatHessian_eq`: the equations in terms of pairs.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

theorem pathSymbol_one (c : ℍ[ℝ]) (V : SpinorPair) :
    pathSymbol 1 c V = WithLp.toLp 2 (c * V.fst, star c * V.snd) := by
  rw [pathSymbol]
  congr 3
  · ext <;> simp
  · ext <;> simp

/-- Equal products of symbols. -/
theorem pathSymbol_eq {c p q p' q' : ℍ[ℝ]} (h : c * p = p')
    (h' : star c * q = q') : pathSymbol 1 c (WithLp.toLp 2 (p, q)) = WithLp.toLp 2 (p', q') := by
  rw [pathSymbol_one]
  exact pair_ext h h'

theorem flatSpinor_eq (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (z : ℂ) :
    flatSpinor κ g ρ n w z = (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖z‖ : ℝ))) •
      (w * lineValue n z) := by
  rw [flatSpinor, lineValue_eq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one]

/-- Equal terms of order zero. -/
theorem fieldTerm_eq {a φ p q p' q' : ℍ[ℝ]}
    (h : -(q * (imQ n * star φ)) = p')
    (h' : p * (φ * imQ n) - (1 / 2 : ℝ) • (star a * (q * imQ n)) = q') :
    fieldTerm 1 n a φ (WithLp.toLp 2 (p, q)) = WithLp.toLp 2 (p', q') := by
  have h1 : a.im - ((1 * a.re : ℝ) : ℍ[ℝ]) = -star a := by ext <;> simp
  have h2 : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [fieldTerm, massTerm_apply, h1]
  refine pair_ext ?_ ?_
  · simpa [h2] using h
  · rw [← h']
    simp [sub_eq_add_neg, mul_assoc]

/-- Derivatives of a family in lengths `ρ⁻¹`. -/
theorem fderiv_family {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : Differentiable ℝ fun p : ℂ × ℂ => x p.1 p.2) (ρ : ℝ) (b z : ℂ) :
    DifferentiableAt ℝ (fun a => x a (ρ * z)) b ∧ DifferentiableAt ℝ (x b) (ρ * z) ∧
      DifferentiableAt ℝ (fun z => x b (ρ * z)) z ∧
        ∀ u, fderiv ℝ (fun z => x b (ρ * z)) z u = ρ • fderiv ℝ (x b) (ρ * z) u := by
  have h2 : DifferentiableAt ℝ (x b) (ρ * z) :=
    (hx (b, ρ * z)).comp (ρ * z : ℂ) ((differentiableAt_const b).prodMk differentiableAt_id)
  have h3 := h2.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (ρ : ℂ))
  have h4 : DifferentiableAt ℝ (fun a => x a (ρ * z)) b :=
    (hx (b, ρ * z)).comp b (f := fun a => (a, (ρ * z : ℂ)))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  refine ⟨h4, h2, h3.differentiableAt, fun u => ?_⟩
  refine (congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) => T u) h3.fderiv).trans ?_
  show fderiv ℝ (x b) (ρ * z) (ρ * u) = _
  rw [show (ρ * u : ℂ) = ρ • u from real_smul.symm, map_smul]

namespace IsFlatFrame

variable (h : IsFlatFrame v n τ ν w) (x y : EuclideanSpace ℂ (Fin 2))
include h

theorem pathSymbol_base : pathSymbol 1 τ (flatPair v n τ ν w x y) = flatCopair v n τ ν w y x := by
  obtain ⟨-, h2, -⟩ := h.rules
  exact pathSymbol_eq (h2 _) rfl

theorem pathSymbol_base_I : pathSymbol 1 (imQ v * τ) (flatPair v n τ ν w x y) =
    flatCopair v n τ ν w (-(I • y)) (I • x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  refine pathSymbol_eq ?_ ?_
  · simp [mul_assoc, h2, mul_sub, h4, h6, lineValue_neg]
  · simp [mul_assoc, h8, mul_sub, mul_add, h4, h5, h7, lineValue_neg]

theorem pathSymbol_normal : pathSymbol 1 ν (flatPair v n τ ν w x y) =
    flatCopair v n τ ν w x (-y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  rw [show pathSymbol 1 ν = pathSymbol 1 (ν * star τ * τ) from congrArg _ h.normal_eq]
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  refine pathSymbol_eq ?_ ?_
  · simp [mul_assoc, h2, mul_sub, h3, lineValue_neg]
    abel
  · simp [mul_assoc, h1, mul_sub, h3, lineValue_neg]
    abel

theorem pathSymbol_normal_I : pathSymbol 1 (imQ v * ν) (flatPair v n τ ν w x y) =
    flatCopair v n τ ν w !₂[-(I * x 0), I * x 1] !₂[-(I * y 0), I * y 1] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  rw [show pathSymbol 1 (imQ v * ν) = pathSymbol 1 (imQ v * (ν * star τ * τ)) from
    congrArg (fun q => pathSymbol 1 (imQ v * q)) h.normal_eq]
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  refine pathSymbol_eq ?_ ?_
  · simp [mul_assoc, h2, mul_sub, h3, h4, h6, lineValue_neg]
    abel
  · simp [mul_assoc, h1, h8, mul_sub, h3, h4, h5, h7, lineValue_neg]
    abel

/-- The term of order zero. -/
theorem fieldTerm_flatPair {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    fieldTerm 1 n (flatForm g ρ v ν z) (flatSpinor κ g ρ n w z) (flatPair v n τ ν w x y) =
      flatCopair v n τ ν w
        (ρ • !₂[I * √(2 * κ) * conj (profileSection g (ρ * z)) * x 1,
          -(I * realConnection g (ρ * z) * x 1) - I * √(2 * κ) * profileSection g (ρ * z) * x 0])
        (ρ • !₂[I * √(2 * κ) * conj (profileSection g (ρ * z)) * y 1,
          I * conj (realConnection g (ρ * z)) * y 1 -
            I * √(2 * κ) * profileSection g (ρ * z) * y 0]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have hz : ‖(ρ * z : ℂ)‖ = ρ * ‖z‖ := by simp [abs_of_pos hρ]
  have he : g (ρ * z) = g (ρ * ‖z‖ : ℝ) := hg.eq_of_norm_eq _ _ (by simp)
  have h16 : imQ n = lineValue n (-I) := by simp [lineValue]
  have h17 : imQ v = lineValue v (-I) := by simp [lineValue]
  have h18 (a b : ℂ) (q : ℍ[ℝ]) :
      lineValue n a * (lineValue n b * q) = lineValue n (a * b) * q := by
    rw [← mul_assoc, h13]
  have h20 (v : Fin 3 → ℝ) (c : ℝ) (a : ℂ) : lineValue v (c * a) = c • lineValue v a := by
    rw [← lineValue_smul, real_smul]
  have hf : flatForm g ρ v ν z = (2 * ρ ^ 2 * slope g (ρ * ‖z‖)) •
      (lineValue v (-I * conj z) * (ν * star τ * τ)) := by
    rw [flatForm, ← h.normal_eq, ← h12, ← h17, lineValue_eq]
    simp [add_mul, mul_assoc]
  rw [hf, flatSpinor_eq, hg.realConnection_eq, hz, profileSection, he]
  generalize slope g (ρ * ‖z‖) = s
  generalize Real.exp (g (ρ * ‖z‖ : ℝ)) = f
  generalize √(2 * κ) = k
  set A := ρ • !₂[I * k * conj (ρ * z * f : ℂ) * x 1,
    -(I * -(I * (s * (ρ * z))) * x 1) - I * k * (ρ * z * f) * x 0] with hA
  set B := ρ • !₂[I * k * conj (ρ * z * f : ℂ) * y 1,
    I * conj (-(I * (s * (ρ * z)))) * y 1 - I * k * (ρ * z * f) * y 0] with hB
  have hA0 : A 0 = (ρ ^ 2 * k * f : ℝ) * (I * conj z * x 1) := by simp [hA]; ring
  have hB0 : B 0 = (ρ ^ 2 * k * f : ℝ) * (I * conj z * y 1) := by simp [hB]; ring
  have hA1 : A 1 = -((ρ ^ 2 * s : ℝ) * (z * x 1)) + -((ρ ^ 2 * k * f : ℝ) * (I * z * x 0)) := by
    simp [hA]
    linear_combination (ρ ^ 2 * s * z * x 1 : ℂ) * I_mul_I
  have hB1 :
      B 1 = -((ρ ^ 2 * s : ℝ) * (conj z * y 1)) + -((ρ ^ 2 * k * f : ℝ) * (I * z * y 0)) := by
    simp [hB]
    linear_combination (ρ ^ 2 * s * conj z * y 1 : ℂ) * I_mul_I
  clear_value A B
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  refine fieldTerm_eq ?_ ?_
  · simp only [Quaternion.star_smul, star_mul, star_lineValue, h16, mul_smul_comm, sub_mul,
      mul_assoc, h18, h11, hA0, hB0, h20]
    rw [show x 1 * (-I * conj z) = -(I * (conj z * x 1)) by ring,
      show y 1 * (-I * conj z) = -(I * (conj z * y 1)) by ring, lineValue_neg, lineValue_neg,
      mul_neg]
    module
  · have h21 :
        star (lineValue v (-I * conj z) * (j * τ)) = -(star τ * (j * lineValue v (I * z))) := by
      simp [star_lineValue, h1, mul_assoc]
    rw [Quaternion.star_smul, h21, h16, hA1, hB1]
    simp only [mul_assoc, sub_mul, mul_sub, h10, h9, h13, h3, neg_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, lineValue_add, lineValue_neg, h20, mul_add]
    rw [show y 0 * (z * I) = I * (z * y 0) by ring, show x 0 * (z * I) = I * (z * x 0) by ring,
      show I * (z * (x 1 * I)) = -(z * x 1) by linear_combination (z * x 1) * I_mul_I,
      show conj (I * z) * (y 1 * I) = conj z * y 1 by
        rw [map_mul, conj_I]
        linear_combination -(conj z * y 1) * I_mul_I]
    simp only [lineValue_neg, mul_neg]
    module

/-- **The linearised equations** at a flat vortex in terms of pairs of the plane. -/
theorem flatHessian_eq {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ)
    {V : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : Differentiable ℝ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : Differentiable ℝ fun p : ℂ × ℂ => y p.1 p.2)
    (hV : ∀ b z, V b z = flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) (b z : ℂ) :
    flatHessian 1 v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) V b z =
      flatCopair v n τ ν w
        (fderiv ℝ (fun a => y a (ρ * z)) b 1 - I • fderiv ℝ (fun a => y a (ρ * z)) b I +
          (ρ : ℂ) • linearised κ (realConnection g) (profileSection g) (x b) (ρ * z))
        (fderiv ℝ (fun a => x a (ρ * z)) b 1 + I • fderiv ℝ (fun a => x a (ρ * z)) b I +
          (ρ : ℂ) • adjointLinearised κ (realConnection g) (profileSection g) (y b) (ρ * z)) := by
  obtain ⟨h2, h3, h4, h5⟩ := fderiv_family hx ρ b z
  obtain ⟨h6, h7, h8, h9⟩ := fderiv_family hy ρ b z
  have h10 : (fun a => V a z) = fun a => flatPair v n τ ν w (x a (ρ * z)) (y a (ρ * z)) :=
    funext fun a => hV a z
  have h11 : V b = fun z => flatPair v n τ ν w (x b (ρ * z)) (y b (ρ * z)) := funext fun z => hV b z
  rw [flatHessian, h10, h11, fderiv_flatPair h2 h6, fderiv_flatPair h2 h6, fderiv_flatPair h4 h8,
    fderiv_flatPair h4 h8, h.pathSymbol_base, h.pathSymbol_base_I, h.pathSymbol_normal,
    h.pathSymbol_normal_I, h.fieldTerm_flatPair _ _ hg hρ, ← flatCopair_add, ← flatCopair_add,
    ← flatCopair_add, ← flatCopair_add, h5, h5, h9, h9]
  congr 1
  · ext i
    fin_cases i
    · simp [linearised, wirtinger, fderiv_coordinate h3]
      ring
    · simp [linearised, dbar, wirtingerBar, fderiv_coordinate h3]
      ring
  · ext i
    fin_cases i
    · simp [adjointLinearised, wirtingerBar, fderiv_coordinate h7]
      ring
    · simp [adjointLinearised, del, wirtinger, fderiv_coordinate h7]
      ring

end IsFlatFrame

end SeibergWitten.VortexSurface
