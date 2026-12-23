/-
Pointwise bounds for monopoles close to the constant solution on a flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelLinear

/-!
# Monopoles near the constant solution, at a point

Let the configuration `(2 √r + φ, b)` solve the flat equations and let `u = (φ, b)` be in the slice
of the constant solution.  Then the linearised equations of `u` are quadratic in `u`, so their
square is at most `|u|⁴`; and a cut-off changes them by its derivative times `u`.

## Main definitions

* `SeibergWitten.Cylinder.energyDensity`: `|w|² + |∇w|²`.

## Main results

* `SeibergWitten.Cylinder.pairingValue_linearised_le_sq`: the quadratic bound.
* `SeibergWitten.Cylinder.pairingValue_linearised_smul_le`: the bound after a cut-off.
-/

open scoped Manifold ContDiff Quaternion
open Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The square of a field and of its derivatives along the coordinates. -/
def energyDensity (w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  pairing (w x) (w x) +
    ∑ k, pairing (fderiv ℝ w x (Pi.single k 1)) (fderiv ℝ w x (Pi.single k 1))

/-- The square of a variation is not negative. -/
theorem pairing_self_nonneg (u : ℍ[ℝ] × (Fin 3 → ℝ)) : 0 ≤ pairing u u := by
  simp only [pairing, ← pow_two]
  positivity

/-- The square of the supremum norm is at most the square of a variation. -/
theorem norm_sq_le_pairing (u : ℍ[ℝ] × (Fin 3 → ℝ)) : ‖u‖ ^ 2 ≤ pairing u u := by
  have h1 : ‖u.1‖ ^ 2 =
      u.1.re * u.1.re + u.1.imI * u.1.imI + u.1.imJ * u.1.imJ + u.1.imK * u.1.imK := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    simp
  have h2 : 0 ≤ ∑ k, u.2 k * u.2 k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rw [Prod.norm_def, pairing]
  rcases max_choice ‖u.1‖ ‖u.2‖ with h | h <;> rw [h]
  · linarith
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖u.2 k‖)
      Finset.univ_nonempty
    have h3 : ‖u.2‖ ≤ ‖u.2 j‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => hj k (Finset.mem_univ k)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [Real.norm_eq_abs, sq_abs] at h4
    nlinarith [Finset.single_le_sum (f := fun k => u.2 k * u.2 k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j), sq_nonneg u.1.re, sq_nonneg u.1.imI,
      sq_nonneg u.1.imJ, sq_nonneg u.1.imK]

/-- The square of a variation is at most seven times the square of the supremum norm. -/
theorem pairing_self_le (u : ℍ[ℝ] × (Fin 3 → ℝ)) : pairing u u ≤ 7 * ‖u‖ ^ 2 := by
  have h1 : ‖u.1‖ ^ 2 =
      u.1.re * u.1.re + u.1.imI * u.1.imI + u.1.imJ * u.1.imJ + u.1.imK * u.1.imK := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    simp
  have h2 : ∀ k, u.2 k * u.2 k ≤ ‖u‖ ^ 2 := fun k => by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u.2 k).trans (norm_snd_le u)) 2
    rw [Real.norm_eq_abs, sq_abs] at h
    linarith [sq (u.2 k)]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le u) 2
  simp only [pairing, Fin.sum_univ_three]
  linarith [h2 0, h2 1, h2 2, sq_nonneg ‖u‖]

/-- The energy density is not negative. -/
theorem energyDensity_nonneg (w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    0 ≤ energyDensity w x :=
  add_nonneg (pairing_self_nonneg _) (Finset.sum_nonneg fun _ _ => pairing_self_nonneg _)

variable {r : ℝ} {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The square of the quadratic part of the equations. -/
private theorem quadratic_le_sq (φ : ℍ[ℝ]) (b : Fin 3 → ℝ) :
    -(b 0 * φ.re + b 1 * φ.imK - b 2 * φ.imJ) / 2 *
      (-(b 0 * φ.re + b 1 * φ.imK - b 2 * φ.imJ) / 2) +
    -(b 0 * φ.imI + b 1 * φ.imJ + b 2 * φ.imK) / 2 *
      (-(b 0 * φ.imI + b 1 * φ.imJ + b 2 * φ.imK) / 2) +
    (b 0 * φ.imJ - b 1 * φ.imI + b 2 * φ.re) / 2 * ((b 0 * φ.imJ - b 1 * φ.imI + b 2 * φ.re) / 2) +
    (b 0 * φ.imK - b 1 * φ.re - b 2 * φ.imI) / 2 * ((b 0 * φ.imK - b 1 * φ.re - b 2 * φ.imI) / 2) +
    (0 * 0 +
      (φ.re ^ 2 + φ.imI ^ 2 - φ.imJ ^ 2 - φ.imK ^ 2) / 4 *
        ((φ.re ^ 2 + φ.imI ^ 2 - φ.imJ ^ 2 - φ.imK ^ 2) / 4) +
      (φ.imI * φ.imJ + φ.re * φ.imK) / 2 * ((φ.imI * φ.imJ + φ.re * φ.imK) / 2) +
      (φ.imI * φ.imK - φ.re * φ.imJ) / 2 * ((φ.imI * φ.imK - φ.re * φ.imJ) / 2)) ≤
    (φ.re * φ.re + φ.imI * φ.imI + φ.imJ * φ.imJ + φ.imK * φ.imK +
      (b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P, P = φ.re * φ.re + φ.imI * φ.imI + φ.imJ * φ.imJ + φ.imK * φ.imK := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b 0 * b 0 + b 1 * b 1 + b 2 * b 2 := ⟨_, rfl⟩
  calc _ = B * P / 4 + P ^ 2 / 16 := by rw [hP, hB]; ring
    _ ≤ (P + B) ^ 2 := by
        have h1 : 0 ≤ P := by rw [hP]; simp only [← pow_two]; positivity
        have h2 : 0 ≤ B := by rw [hB]; simp only [← pow_two]; positivity
        nlinarith [mul_nonneg h1 h2]
    _ = _ := by rw [hP, hB]

/-- **The quadratic bound**: on a monopole the linearised equations are at most the square of the
variation and the square of the slice term. -/
theorem pairingValue_linearised_le_sq_add (hr : 0 ≤ r) (x : Fin 3 → ℝ)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (u : ℍ[ℝ] × (Fin 3 → ℝ)) (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))
    (hsw : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((((2 * Real.sqrt r : ℝ) : ℍ[ℝ]) + u.1, u.2), fun i => ((du i).1, (du i).2)) = 0) :
    pairingValue (linearised (Real.sqrt r) u du) (linearised (Real.sqrt r) u du) ≤
      pairing u u ^ 2 + (linearised (Real.sqrt r) u du).2.re ^ 2 := by
  set s := Real.sqrt r
  have hs : s ^ 2 = r := Real.sq_sqrt hr
  obtain ⟨⟨e0, e1, e2, e3⟩, f0, f1, f2⟩ := (seibergWittenAt_flat_eq_zero_iff x hη _ u.2
    (fun i => (du i).1) fun i => (du i).2).1 hsw
  obtain ⟨φ, b⟩ := u
  simp only [covDeriv, linearised, pairingValue, pairing, Fin.sum_univ_three,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe] at *
  set d := fun i => (du i).1
  have g0 : -(d 0).imI - (d 1).imJ - (d 2).imK + s * b 0 =
      -(b 0 * φ.re + b 1 * φ.imK - b 2 * φ.imJ) / 2 := by linarith
  have g1 : (d 0).re + (d 1).imK - (d 2).imJ =
      -(b 0 * φ.imI + b 1 * φ.imJ + b 2 * φ.imK) / 2 := by linarith
  have g2 : -(d 0).imK + (d 1).re + (d 2).imI - s * b 2 =
      (b 0 * φ.imJ - b 1 * φ.imI + b 2 * φ.re) / 2 := by linarith
  have g3 : (d 0).imJ - (d 1).imI + (d 2).re + s * b 1 =
      (b 0 * φ.imK - b 1 * φ.re - b 2 * φ.imI) / 2 := by linarith
  have k0 : (du 1).2 2 - (du 2).2 1 - s * φ.re =
      (φ.re ^ 2 + φ.imI ^ 2 - φ.imJ ^ 2 - φ.imK ^ 2) / 4 := by
    rw [f0]; linear_combination hs
  have k1 : (du 2).2 0 - (du 0).2 2 - s * φ.imK =
      (φ.imI * φ.imJ + φ.re * φ.imK) / 2 := by
    rw [f1]; ring
  have k2 : (du 0).2 1 - (du 1).2 0 + s * φ.imJ =
      (φ.imI * φ.imK - φ.re * φ.imJ) / 2 := by
    rw [f2]; ring
  rw [g0, g1, g2, g3, k0, k1, k2]
  linarith [quadratic_le_sq φ b]

/-- On a monopole in the slice of the constant solution the linearised equations are at most the
square of the variation. -/
theorem pairingValue_linearised_le_sq (hr : 0 ≤ r) (x : Fin 3 → ℝ)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (u : ℍ[ℝ] × (Fin 3 → ℝ)) (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))
    (hsw : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((((2 * Real.sqrt r : ℝ) : ℍ[ℝ]) + u.1, u.2), fun i => ((du i).1, (du i).2)) = 0)
    (hslice : (linearised (Real.sqrt r) u du).2.re = 0) :
    pairingValue (linearised (Real.sqrt r) u du) (linearised (Real.sqrt r) u du) ≤
      pairing u u ^ 2 := by
  simpa [hslice] using pairingValue_linearised_le_sq_add hr x hη u du hsw

/-- The linearised equations of a product with a cut-off with value `c` and derivatives `dc`. -/
theorem linearised_smul_add (h c : ℝ) (dc : Fin 3 → ℝ) (u : ℍ[ℝ] × (Fin 3 → ℝ))
    (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :
    linearised h (c • u) (fun j => c • du j + dc j • u) =
      c • linearised h u du + ∑ j, dc j • symbolAt j u := by
  refine Prod.ext ?_ ?_ <;>
    simp only [Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;>
    ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [symbolAt, linearised] <;> ring

/-- The square of a sum of values is at most twice the sum of the squares. -/
theorem pairingValue_add_le (v v' : ℍ[ℝ] × ℍ[ℝ]) :
    pairingValue (v + v') (v + v') ≤ 2 * pairingValue v v + 2 * pairingValue v' v' := by
  simp only [pairingValue, Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add]
  nlinarith [sq_nonneg (v.1.re - v'.1.re), sq_nonneg (v.1.imI - v'.1.imI),
    sq_nonneg (v.1.imJ - v'.1.imJ), sq_nonneg (v.1.imK - v'.1.imK), sq_nonneg (v.2.re - v'.2.re),
    sq_nonneg (v.2.imI - v'.2.imI), sq_nonneg (v.2.imJ - v'.2.imJ),
    sq_nonneg (v.2.imK - v'.2.imK)]

/-- The square of a value is not negative. -/
theorem pairingValue_self_nonneg (v : ℍ[ℝ] × ℍ[ℝ]) : 0 ≤ pairingValue v v := by
  simp only [pairingValue, ← pow_two]
  positivity

/-- The square of a multiple of a value. -/
theorem pairingValue_smul (c : ℝ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    pairingValue (c • v) (c • v) = c ^ 2 * pairingValue v v := by
  simp [pairingValue]
  ring

/-- The symbol at a coordinate covector is an isometry. -/
theorem pairingValue_symbolAt (j : Fin 3) (u : ℍ[ℝ] × (Fin 3 → ℝ)) :
    pairingValue (symbolAt j u) (symbolAt j u) = pairing u u := by
  fin_cases j <;> simp [pairingValue, symbolAt, linearised, pairing, Fin.sum_univ_three] <;> ring

/-- **The bound after a cut-off.** -/
theorem pairingValue_linearised_smul_le (h c : ℝ) (dc : Fin 3 → ℝ) (u : ℍ[ℝ] × (Fin 3 → ℝ))
    (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :
    pairingValue (linearised h (c • u) fun j => c • du j + dc j • u)
        (linearised h (c • u) fun j => c • du j + dc j • u) ≤
      2 * c ^ 2 * pairingValue (linearised h u du) (linearised h u du) +
        8 * (∑ j, dc j ^ 2) * pairing u u := by
  rw [linearised_smul_add, Fin.sum_univ_three]
  have h1 := pairingValue_add_le (c • linearised h u du)
    (dc 0 • symbolAt 0 u + dc 1 • symbolAt 1 u + dc 2 • symbolAt 2 u)
  have h2 := pairingValue_add_le (dc 0 • symbolAt 0 u + dc 1 • symbolAt 1 u) (dc 2 • symbolAt 2 u)
  have h3 := pairingValue_add_le (dc 0 • symbolAt 0 u) (dc 1 • symbolAt 1 u)
  simp only [pairingValue_smul, pairingValue_symbolAt] at h1 h2 h3
  simp only [Fin.sum_univ_three]
  nlinarith [mul_nonneg (sq_nonneg (dc 2)) (pairing_self_nonneg u)]

end SeibergWitten.Cylinder
