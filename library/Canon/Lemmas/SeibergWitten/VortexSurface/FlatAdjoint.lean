/-
The formal adjoint of the linearised Seiberg-Witten equations at a flat vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatOperator

/-!
# The adjoint equations and the modes of a flat vortex

In terms of pairs of the plane the modes of a flat vortex are multiples of the variation of the
vortex under translations. The formal adjoint of the linearised equations consists of the linearised
vortex equation and its formal adjoint in the normal planes, and of derivatives along the vortex.

## Main definition

* `SeibergWitten.VortexSurface.IsFlatFrame.halfIsometry`: pairs as variations and as values of the
  linearised equations.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.flatMode_eq`,
  `SeibergWitten.VortexSurface.IsFlatFrame.flatComode_eq`: the modes of both types.
* `SeibergWitten.VortexSurface.IsFlatFrame.adjointHessian_eq`: the formal adjoint.
* `SeibergWitten.VortexSurface.IsFlatFrame.snd_flatHessian_eq`: both operators in a normal plane.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

/-- The symbols of the equations and of the formal adjoint are inverse to each other. -/
theorem pathSymbol_neg_one {c : ℍ[ℝ]} (hc : ‖c‖ = 1) {V W : SpinorPair}
    (hV : pathSymbol 1 c V = W) : pathSymbol (-1) c W = -V := by
  have h1 : star c * c = 1 ∧ c * star c = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hc]
    simp
  have h2 : (c.im + ((-1 * c.re : ℝ) : ℍ[ℝ])) = -star c := by ext <;> simp
  have h3 : (((-1 * c.re : ℝ) : ℍ[ℝ]) - c.im) = -c := by ext <;> simp
  rw [← hV, pathSymbol_one, pathSymbol, h2, h3]
  refine pair_ext ?_ ?_
  · show -star c * (c * V.fst) = -V.fst
    rw [← mul_assoc, neg_mul, h1.1, neg_one_mul]
  · show -c * (star c * V.snd) = -V.snd
    rw [← mul_assoc, neg_mul, h1.2, neg_one_mul]

/-- Equal terms of order zero in the formal adjoint. -/
theorem fieldTerm_neg_one_eq {a φ p q p' q' : ℍ[ℝ]}
    (h : -(q * (imQ n * star φ)) = p')
    (h' : p * (φ * imQ n) + (1 / 2 : ℝ) • (a * (q * imQ n)) = q') :
    fieldTerm (-1) n a φ (WithLp.toLp 2 (p, q)) = WithLp.toLp 2 (p', q') := by
  have h1 : a.im - ((-1 * a.re : ℝ) : ℍ[ℝ]) = a := by ext <;> simp
  have h2 : star (imQ n) = -imQ n := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [fieldTerm, massTerm_apply, h1]
  refine pair_ext ?_ ?_
  · simpa [h2] using h
  · rw [← h']
    simp [mul_assoc]

namespace IsFlatFrame

variable (h : IsFlatFrame v n τ ν w) (x y : EuclideanSpace ℂ (Fin 2))
include h

/-- The conjugate of the normal vector. -/
theorem star_normal : star ν = -(star τ * (ν * star τ)) := by
  have h1 := congrArg star h.normal_eq
  rw [star_mul, h.star_unit, mul_neg] at h1
  exact h1

/-- The translations in terms of pairs. -/
theorem flatMode_eq {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ) (a z : ℂ) :
    flatMode κ g ρ v n ν w a z = flatPair v n τ ν w ((ρ * conj a) •
      translationMode κ (realConnection g) (profileSection g) (ρ * z)) 0 := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have hz : ‖(ρ * z : ℂ)‖ = ρ * ‖z‖ := by simp [abs_of_pos hρ]
  have h17 : imQ v = lineValue v (-I) := by simp [lineValue]
  have h20 (v : Fin 3 → ℝ) (c : ℝ) (a : ℂ) : lineValue v (c * a) = c • lineValue v a := by
    rw [← lineValue_smul, real_smul]
  have h1 : star (a.re • ν - a.im • (imQ v * ν)) * imQ v =
      -(star τ * (ν * star τ * lineValue v (-(I * conj a)))) := by
    have h2 : a.re • ν - a.im • (imQ v * ν) = lineValue v a * ν := by
      simp [lineValue_eq, sub_mul]
    rw [h2, star_mul, h.star_normal, star_lineValue, h17, mul_assoc, h12, neg_mul, mul_assoc,
      mul_neg, mul_comm (conj a)]
  have h2 : a.re • w + a.im • (w * imQ n) = w * lineValue n (conj a) := by
    simp [lineValue_eq, mul_add]
  rw [flatMode, h1, h2, hg.translationMode_eq, hz, modeValue, flatPair]
  generalize √(κ / 2) * (1 - (ρ * ‖z‖ * Real.exp (g (ρ * ‖z‖ : ℝ))) ^ 2) = c
  generalize Real.exp (g (ρ * ‖z‖ : ℝ)) * (1 + (ρ * ‖z‖) ^ 2 * slope g (ρ * ‖z‖)) = d
  refine pair_ext ?_ ?_
  · show ρ • (-c • _) = star τ * (lineValue v 0 - ν * star τ * lineValue v (ρ * conj a * (I * c)))
    rw [show (ρ * conj a * (I * c) : ℂ) = (ρ * c : ℝ) * (I * conj a) by push_cast; ring, h20,
      lineValue_neg, show lineValue v 0 = 0 by simp [lineValue]]
    simp only [mul_smul_comm, zero_sub, mul_neg]
    module
  · show ρ • (d • _) = w * lineValue n (ρ * conj a * d) - ν * star τ * (w * lineValue n 0)
    rw [show (ρ * conj a * d : ℂ) = (ρ * d : ℝ) * conj a by push_cast; ring, h20,
      show lineValue n 0 = 0 by simp [lineValue]]
    simp only [mul_smul_comm, mul_zero, sub_zero]
    module

/-- The modes of the second type in terms of pairs. -/
theorem flatComode_eq {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ) (a z : ℂ) :
    flatComode κ g ρ v n τ ν w a z = flatCopair v n τ ν w 0 ((ρ * conj a) •
      translationMode κ (realConnection g) (profileSection g) (ρ * z)) := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have hz : ‖(ρ * z : ℂ)‖ = ρ * ‖z‖ := by simp [abs_of_pos hρ]
  have h20 (v : Fin 3 → ℝ) (c : ℝ) (a : ℂ) : lineValue v (c * a) = c • lineValue v a := by
    rw [← lineValue_smul, real_smul]
  have h1 : a.re • (imQ v * (ν * star τ)) + a.im • (ν * star τ) =
      ν * star τ * lineValue v (I * conj a) := by
    rw [h.imQ_mul_unit]
    simp [lineValue_eq, mul_sub]
    abel
  have h2 : a.re • (star τ * w) + a.im • (star τ * w * imQ n) =
      star τ * (w * lineValue n (conj a)) := by
    simp [lineValue_eq, mul_add, mul_assoc]
  rw [flatComode, h1, h2, hg.translationMode_eq, hz, modeValue, flatCopair]
  generalize √(κ / 2) * (1 - (ρ * ‖z‖ * Real.exp (g (ρ * ‖z‖ : ℝ))) ^ 2) = c
  generalize Real.exp (g (ρ * ‖z‖ : ℝ)) * (1 + (ρ * ‖z‖) ^ 2 * slope g (ρ * ‖z‖)) = d
  refine pair_ext ?_ ?_
  · show ρ • (-c • _) = lineValue v 0 - ν * star τ * lineValue v (ρ * conj a * (I * c))
    rw [show (ρ * conj a * (I * c) : ℂ) = (ρ * c : ℝ) * (I * conj a) by push_cast; ring, h20,
      show lineValue v 0 = 0 by simp [lineValue]]
    simp only [mul_smul_comm, zero_sub]
    module
  · show ρ • (d • _) = star τ * (w * lineValue n (ρ * conj a * d) -
      ν * star τ * (w * lineValue n 0))
    rw [show (ρ * conj a * d : ℂ) = (ρ * d : ℝ) * conj a by push_cast; ring, h20,
      show lineValue n 0 = 0 by simp [lineValue]]
    simp only [mul_smul_comm, mul_zero, sub_zero]
    module

theorem norm_imQ_mul : ‖imQ v * τ‖ = 1 ∧ ‖imQ v * ν‖ = 1 := by
  rw [norm_mul, norm_mul, LargeField.norm_imQ h.direction, h.norm_base, h.norm_normal]
  simp

theorem adjointSymbol_base :
    pathSymbol (-1) τ (flatCopair v n τ ν w x y) = flatPair v n τ ν w (-y) (-x) := by
  rw [pathSymbol_neg_one h.norm_base (h.pathSymbol_base y x), flatPair_neg]

theorem adjointSymbol_base_I : pathSymbol (-1) (imQ v * τ) (flatCopair v n τ ν w x y) =
    flatPair v n τ ν w (I • y) (-(I • x)) := by
  have h1 := h.pathSymbol_base_I (-(I • y)) (I • x)
  rw [smul_smul, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_one_smul, neg_neg, neg_neg] at h1
  rw [pathSymbol_neg_one h.norm_imQ_mul.1 h1, ← flatPair_neg, neg_neg]

theorem adjointSymbol_normal :
    pathSymbol (-1) ν (flatCopair v n τ ν w x y) = flatPair v n τ ν w (-x) y := by
  have h1 := h.pathSymbol_normal x (-y)
  rw [neg_neg] at h1
  rw [pathSymbol_neg_one h.norm_normal h1, ← flatPair_neg, neg_neg]

theorem adjointSymbol_normal_I : pathSymbol (-1) (imQ v * ν) (flatCopair v n τ ν w x y) =
    flatPair v n τ ν w !₂[-(I * x 0), I * x 1] !₂[-(I * y 0), I * y 1] := by
  have h1 := h.pathSymbol_normal_I (-!₂[-(I * x 0), I * x 1]) (-!₂[-(I * y 0), I * y 1])
  have h2 (x : EuclideanSpace ℂ (Fin 2)) : !₂[-(I * (-!₂[-(I * x 0), I * x 1]) 0),
      I * (-!₂[-(I * x 0), I * x 1]) 1] = x := by
    ext i
    fin_cases i
    · simp [← mul_assoc]
    · simp [← mul_assoc]
  rw [h2, h2] at h1
  rw [pathSymbol_neg_one h.norm_imQ_mul.2 h1, ← flatPair_neg, neg_neg, neg_neg]

/-- The term of order zero in the formal adjoint. -/
theorem fieldTerm_flatCopair {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    fieldTerm (-1) n (flatForm g ρ v ν z) (flatSpinor κ g ρ n w z) (flatCopair v n τ ν w x y) =
      flatPair v n τ ν w
        (ρ • !₂[I * √(2 * κ) * conj (profileSection g (ρ * z)) * x 1,
          I * conj (realConnection g (ρ * z)) * x 1 -
            I * √(2 * κ) * profileSection g (ρ * z) * x 0])
        (ρ • !₂[I * √(2 * κ) * conj (profileSection g (ρ * z)) * y 1,
          -(I * realConnection g (ρ * z) * y 1) -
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
    I * conj (-(I * (s * (ρ * z)))) * x 1 - I * k * (ρ * z * f) * x 0] with hA
  set B := ρ • !₂[I * k * conj (ρ * z * f : ℂ) * y 1,
    -(I * -(I * (s * (ρ * z))) * y 1) - I * k * (ρ * z * f) * y 0] with hB
  have hA0 : A 0 = (ρ ^ 2 * k * f : ℝ) * (I * conj z * x 1) := by simp [hA]; ring
  have hB0 : B 0 = (ρ ^ 2 * k * f : ℝ) * (I * conj z * y 1) := by simp [hB]; ring
  have hA1 :
      A 1 = -((ρ ^ 2 * s : ℝ) * (conj z * x 1)) + -((ρ ^ 2 * k * f : ℝ) * (I * z * x 0)) := by
    simp [hA]
    linear_combination (ρ ^ 2 * s * conj z * x 1 : ℂ) * I_mul_I
  have hB1 : B 1 = -((ρ ^ 2 * s : ℝ) * (z * y 1)) + -((ρ ^ 2 * k * f : ℝ) * (I * z * y 0)) := by
    simp [hB]
    linear_combination (ρ ^ 2 * s * z * y 1 : ℂ) * I_mul_I
  clear_value A B
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  refine fieldTerm_neg_one_eq ?_ ?_
  · simp only [Quaternion.star_smul, star_mul, star_lineValue, h16, mul_smul_comm, sub_mul, mul_sub,
      mul_assoc, h18, h11, hA0, hB0, h20]
    rw [show x 1 * (-I * conj z) = -(I * (conj z * x 1)) by ring,
      show y 1 * (-I * conj z) = -(I * (conj z * y 1)) by ring, lineValue_neg, lineValue_neg,
      mul_neg]
    simp only [mul_neg]
    module
  · rw [h16, hA1, hB1]
    simp only [mul_assoc, sub_mul, mul_sub, h2, h10, h9, h13, h3, neg_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, lineValue_add, lineValue_neg, h20, mul_add]
    rw [show y 0 * (z * I) = I * (z * y 0) by ring, show x 0 * (z * I) = I * (z * x 0) by ring,
      show conj (I * conj z) * (y 1 * I) = z * y 1 by
        rw [map_mul, conj_I, conj_conj]
        linear_combination -(z * y 1) * I_mul_I,
      show conj (conj (I * conj z)) * (x 1 * I) = -(conj z * x 1) by
        rw [conj_conj]
        linear_combination (conj z * x 1) * I_mul_I]
    simp only [lineValue_neg, mul_neg]
    module

/-- **The formal adjoint** at a flat vortex in terms of pairs of the plane. -/
theorem adjointHessian_eq {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {ρ : ℝ} (hρ : 0 < ρ)
    {V : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : Differentiable ℝ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : Differentiable ℝ fun p : ℂ × ℂ => y p.1 p.2)
    (hV : ∀ b z, V b z = flatCopair v n τ ν w (x b (ρ * z)) (y b (ρ * z))) (b z : ℂ) :
    flatHessian (-1) v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w) V b z =
      flatPair v n τ ν w
        (-fderiv ℝ (fun a => y a (ρ * z)) b 1 + I • fderiv ℝ (fun a => y a (ρ * z)) b I +
          (ρ : ℂ) • adjointLinearised κ (realConnection g) (profileSection g) (x b) (ρ * z))
        (-fderiv ℝ (fun a => x a (ρ * z)) b 1 - I • fderiv ℝ (fun a => x a (ρ * z)) b I +
          (ρ : ℂ) • linearised κ (realConnection g) (profileSection g) (y b) (ρ * z)) := by
  obtain ⟨h2, h3, h4, h5⟩ := fderiv_family hx ρ b z
  obtain ⟨h6, h7, h8, h9⟩ := fderiv_family hy ρ b z
  have h10 : (fun a => V a z) = fun a => flatCopair v n τ ν w (x a (ρ * z)) (y a (ρ * z)) :=
    funext fun a => hV a z
  have h11 : V b = fun z => flatCopair v n τ ν w (x b (ρ * z)) (y b (ρ * z)) :=
    funext fun z => hV b z
  rw [flatHessian, h10, h11, fderiv_flatCopair h2 h6, fderiv_flatCopair h2 h6,
    fderiv_flatCopair h4 h8, fderiv_flatCopair h4 h8, h.adjointSymbol_base, h.adjointSymbol_base_I,
    h.adjointSymbol_normal, h.adjointSymbol_normal_I, h.fieldTerm_flatCopair _ _ hg hρ,
    ← flatPair_add, ← flatPair_add, ← flatPair_add, ← flatPair_add, h5, h5, h9, h9]
  congr 1
  · ext i
    fin_cases i
    · simp [adjointLinearised, wirtingerBar, fderiv_coordinate h3]
      ring
    · simp [adjointLinearised, del, wirtinger, fderiv_coordinate h3]
      ring
  · ext i
    fin_cases i
    · simp [linearised, wirtinger, fderiv_coordinate h7]
      ring
    · simp [linearised, dbar, wirtingerBar, fderiv_coordinate h7]
      ring

/-- Pairs of the plane as variations for `s = 1`, and as values of the linearised equations for
`s = -1`. The first component is the slow part. -/
def halfIsometry (s : ℝ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair :=
  if 0 < s then h.pairIsometry else (LinearIsometryEquiv.withLpProdComm 2 ℝ
    (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).trans h.copairIsometry

theorem halfIsometry_apply
    (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    h.halfIsometry 1 a = flatPair v n τ ν w a.fst a.snd ∧
      h.halfIsometry (-1) a = flatCopair v n τ ν w a.snd a.fst := by
  rw [halfIsometry, halfIsometry, if_pos one_pos, if_neg (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- **Both operators in a normal plane**: the fast part of the value of a function that is constant
along the vortex. -/
theorem snd_flatHessian_eq {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ρ : ℝ} (hρ : 0 < ρ) {U : ℂ → SpinorPair} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hU : ∀ z, U z = h.halfIsometry s (WithLp.toLp 2 (x (ρ * z), y (ρ * z)))) (b z : ℂ) :
    ((h.halfIsometry (-s)).symm (flatHessian s v n τ ν (flatForm g ρ v ν) (flatSpinor κ g ρ n w)
      (fun _ => U) b z)).snd =
        (ρ : ℂ) • linearised κ (realConnection g) (profileSection g) x (ρ * z) := by
  have h1 := hx.comp (differentiable_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ))
  have h2 := hy.comp (differentiable_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ))
  rcases hs with rfl | rfl
  · rw [h.flatHessian_eq hg hρ (x := fun _ => x) (y := fun _ => y) h1 h2
      fun _ z => (hU z).trans (h.halfIsometry_apply _).1]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, sub_zero, add_zero, zero_add]
    exact congrArg WithLp.snd ((h.halfIsometry (-1)).symm_apply_eq.2
      (h.halfIsometry_apply (WithLp.toLp 2 (_, _))).2.symm)
  · rw [h.adjointHessian_eq hg hρ (x := fun _ => y) (y := fun _ => x) h2 h1
      fun _ z => (hU z).trans (h.halfIsometry_apply _).2, neg_neg]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, neg_zero, sub_zero, add_zero,
      zero_add]
    exact congrArg WithLp.snd ((h.halfIsometry 1).symm_apply_eq.2
      (h.halfIsometry_apply (WithLp.toLp 2 (_, _))).1.symm)

end IsFlatFrame

end SeibergWitten.VortexSurface
