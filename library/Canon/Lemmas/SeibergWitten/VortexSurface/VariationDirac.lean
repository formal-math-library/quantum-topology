/-
The linearised Dirac equation on the variation of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianParts
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationAlgebra

/-!
# The Dirac equation on the variation of a vortex

The linearised Dirac equation takes the variation of a vortex along the normal field `η` to the
Dirac operator of `η`, up to terms that are small near the centre.

## Main results

* `SeibergWitten.VortexSurface.pathDirac_vortexForm`: the Dirac operator of the vortex.
* `SeibergWitten.VortexSurface.pathHessian_modeVariation_snd`: the equation.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
  {P B σ η : ℝ → Y → ℍ[ℝ]} (hg : IsProfile κ g) (hκ : 0 < κ) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
  (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y)))
  (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
  (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))

include hg hρ hn hn1 hv hv1 hσ hσv in
/-- The Dirac operator of the vortex off the centre. -/
theorem pathDirac_vortexForm (φ : ℝ → Y → ℍ[ℝ]) {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) :
    pathDirac he u (vortexForm he u v g ρ P σ) φ t y = pathDirac he u P φ t y +
      (ρ ^ 2 * slope g (ρ * ‖σ t y‖)) • ((star (normalVector e σ t y (σ t y)) * imQ (v t y) -
        pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y)) * φ t y *
          imQ (direction he u y)) := by
  have h1 := norm_ne_zero_iff.2 h0
  rw [pathDirac_eq_sub P, vortexForm_eq hg hρ hn hn1 hv hv1 hσ hσv, add_sub_cancel_left,
    vacuumForm_sub P h0 (hn1 y), Quaternion.star_smul, Quaternion.star_smul, star_star,
    pathGradient_norm_sq (hσ.mdifferentiableAt (by simp)), Quaternion.star_smul]
  simp only [smul_mul_assoc, sub_mul, two_mul, add_mul]
  match_scalars <;> field_simp
  ring

include hg hκ hρ hn hn1 hv hv1 hσ hσv hB hBv hη hηv

/-- **The Dirac equation, linearised at a vortex**, on the variation of the vortex. -/
theorem pathHessian_modeVariation_snd {t : ℝ} {y : Y} (h0 : σ t y ≠ 0)
    (hX : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => modeVariation he u v κ g ρ P σ B p.1 p.2 (η p.1 p.2)) (t, y)) {p q L : ℝ}
    {G D T A C : ℍ[ℝ]} (hL : L = ρ ^ 2 * slope g (ρ * ‖σ t y‖))
    (hp : ⟪η t y, σ t y⟫ = p * ‖σ t y‖ ^ 2)
    (hq : ⟪η t y, σ t y * imQ (direction he u y)⟫ = q * ‖σ t y‖ ^ 2)
    (hG : G = star (normalVector e σ t y (σ t y))) (hD : D = pathDirac he u P σ t y)
    (hT : T = G * imQ (v t y) - D * imQ (direction he u y) * star (σ t y))
    (hA : A = star (pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y))
    (hC : C = star (pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y)) :
    (pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      (fun s z => modeVariation he u v κ g ρ P σ B s z (η s z)) t y).snd =
    ρ • (moveFactor g (ρ * ‖σ t y‖) • (pathDirac he u P η t y - (p • G + q • T) * B t y) +
      p • ((moveFactor g (ρ * ‖σ t y‖) * ‖σ t y‖ ^ 2 * L - κ * ρ ^ 2 * massFactor g (ρ * ‖σ t y‖) *
          Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * ‖σ t y‖ ^ 2) • (D - G * B t y) -
        (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖)) * ‖σ t y‖ ^ 2) •
          pathDirac he u P B t y +
        (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + ‖σ t y‖ ^ 2 * L * (turnFactor g (ρ * ‖σ t y‖) +
          2 * moveFactor g (ρ * ‖σ t y‖)) + κ * massFactor g (ρ * ‖σ t y‖) ^ 2 *
            Real.exp (-g (ρ * ‖σ t y‖ : ℝ)))) •
          (D * imQ (direction he u y) * star (σ t y) * B t y * imQ (direction he u y))) +
      q • ((moveFactor g (ρ * ‖σ t y‖) * ‖σ t y‖ ^ 2 * L) •
          ((D - G * B t y) * imQ (direction he u y)) +
        (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * ‖σ t y‖ ^ 2) •
          (pathDirac he u P B t y * imQ (direction he u y)) +
        (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * (1 + ‖σ t y‖ ^ 2 * L)) •
          (D * imQ (direction he u y) * star (σ t y) * B t y)) -
      (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖))) •
        ((A - (p • G + q • T)) * B t y) +
      (1 / 2 * turnFactor g (ρ * ‖σ t y‖)) •
        ((C + (p • T - q • G)) * B t y * imQ (direction he u y))) := by
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ (norm_pos_iff.2 h0)
  have hN := norm_ne_zero_iff.2 h0
  have hη1 := hη.mdifferentiableAt (x := (t, y)) (by simp)
  have hB1 := hB.mdifferentiableAt (x := (t, y)) (by simp)
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hP1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := σ) (innerSL ℝ) hη hσ).mdifferentiableAt (by simp)
  have hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => σ p.1 p.2 * imQ (direction he u p.2) :=
    isSmoothFunctionFamily_bilin (f := σ) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hσ
      (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))
  have hBn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => B p.1 p.2 * imQ (direction he u p.2) :=
    isSmoothFunctionFamily_bilin (f := B) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hB
      (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))
  have hQ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2 * imQ (direction he u p.2)⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := fun s z => σ s z * imQ (direction he u z))
      (innerSL ℝ) hη hσn).mdifferentiableAt (by simp)
  have d1 := hasDerivAt_moveFactor hg hr
  have d2 := hasDerivAt_turnFactor hg hr
  have d3 : HasDerivAt (fun r => -(ρ / 2) * (turnFactor g r + 2 * moveFactor g r)) _
      (ρ * ‖σ t y‖) := (d2.add (d1.const_mul 2)).const_mul (-(ρ / 2))
  obtain ⟨f1, f2⟩ := pathGradient_radial (e := e) hσ1 h0 (d1.const_mul ρ)
  obtain ⟨f3, f4⟩ := pathGradient_radial (e := e) hσ1 h0 d3
  obtain ⟨f5, f6⟩ := pathGradient_radial (e := e) hσ1 h0 (d2.const_mul (ρ / 2))
  have h1 : (fun s z => (modeVariation he u v κ g ρ P σ B s z (η s z)).snd) = fun s z =>
      (ρ * moveFactor g (ρ * ‖σ s z‖)) • η s z +
        ((-(ρ / 2) * (turnFactor g (ρ * ‖σ s z‖) + 2 * moveFactor g (ρ * ‖σ s z‖)) *
            ⟪η s z, σ s z⟫) • B s z +
          (ρ / 2 * turnFactor g (ρ * ‖σ s z‖) * ⟪η s z, σ s z * imQ (direction he u z)⟫) •
            (B s z * imQ (direction he u z))) := by
    funext s z
    rw [modeVariation, WithLp.toLp_snd]
    module
  have m1 := f3.mul hP1
  have m2 := f5.mul hQ1
  have m3 := hBn.mdifferentiableAt (x := (t, y)) (by simp)
  rw [pathHessian_snd_eq hX, pathDirac_vortexForm hg hρ hn hn1 hv hv1 hσ hσv _ h0, h1,
    pathDirac_add (f1.smul hη1) ((m1.smul hB1).add (m2.smul m3)),
    pathDirac_add (m1.smul hB1) (m2.smul m3), pathDirac_smul f1 hη1, pathDirac_smul m1 hB1,
    pathDirac_smul m2 m3, pathDirac_mul_direction hn hn1 hB]
  have key := variation_spinor (S := σ t y) (b := B t y) (A := A) (C := C)
    (d := pathDirac he u P B t y) (p := p) (q := q) (r := ρ ^ 2) (N := ‖σ t y‖ ^ 2) (L := L)
    (E := Real.exp (g (ρ * ‖σ t y‖ : ℝ))) (E' := Real.exp (-g (ρ * ‖σ t y‖ : ℝ)))
    (R := massFactor g (ρ * ‖σ t y‖)) (F := moveFactor g (ρ * ‖σ t y‖))
    (f := turnFactor g (ρ * ‖σ t y‖)) (κ := κ) (hn1 y) (hσv t y) (hBv t y) rfl hT rfl
    (mul_div_cancel₀ _ (pow_ne_zero 2 hN))
  have hw := eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) (hηv t y) h0 hp hq
  have h2 : (modeVariation he u v κ g ρ P σ B t y (η t y)).fst * vortexSpinor κ g ρ σ B t y *
      imQ (direction he u y) = -(ρ • (massFactor g (ρ * ‖σ t y‖) • ((p • T - q • G) *
        ((κ * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • σ t y +
          (κ / 2 * massFactor g (ρ * ‖σ t y‖) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • B t y) *
            imQ (direction he u y)))) := by
    have e2 : √(κ / 2) * √(κ / 2) = κ / 2 := Real.mul_self_sqrt (by positivity)
    have e3 : √(κ / 2) * √(2 * κ) = κ := by
      rw [← Real.sqrt_mul (by positivity), show κ / 2 * (2 * κ) = κ ^ 2 by ring, Real.sqrt_sq hκ.le]
    rw [modeVariation, WithLp.toLp_fst, vortexSpinor, ← massFactor,
      star_modeVector (T := T) hn hn1 hv hv1 hσ hσv (hηv t y) h0 hp hq hG (by rw [hT, hD])]
    generalize massFactor g (ρ * ‖σ t y‖) = R
    generalize Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) = E'
    generalize Real.exp (g (ρ * ‖σ t y‖ : ℝ)) = E
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars
    · linear_combination (-(ρ ^ 3 * R * E)) * e3
    · linear_combination (-(ρ * R ^ 2 * E')) * e2
  have g1 := pathGradient_mul (e := e) (g := fun s z => ⟪η s z, σ s z⟫)
    (f := fun s z => -(ρ / 2) * (turnFactor g (ρ * ‖σ s z‖) + 2 * moveFactor g (ρ * ‖σ s z‖)))
    f3 hP1
  have g2 := pathGradient_mul (e := e) (f := fun s z => ρ / 2 * turnFactor g (ρ * ‖σ s z‖))
    (g := fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) f5 hQ1
  rw [h2, g1, g2, f2, f4, f6]
  have hGN : star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) = (2 : ℝ) • G := by
    rw [pathGradient_norm_sq (hσ.mdifferentiableAt (by simp)), Quaternion.star_smul, hG]
  have h3 := congrFun (congrFun h1 t) y
  simp only [star_add, Quaternion.star_smul, hGN, ← hA, ← hC, ← hD, h3, ← hG, ← hT, hp, hq, ← hL]
  clear h1 h2 h3 g1 g2 f1 f2 f3 f4 f5 f6 m1 m2 m3 d1 d2 d3 hP1 hQ1 hσn hBn hη1 hB1 hX hA hC
  have hL' : slope g (ρ * ‖σ t y‖) = L / ρ ^ 2 := by rw [hL]; field_simp
  rw [hL', hw]
  rw [← hw] at key ⊢
  generalize moveFactor g (ρ * ‖σ t y‖) = F at key ⊢
  generalize turnFactor g (ρ * ‖σ t y‖) = f at key ⊢
  generalize massFactor g (ρ * ‖σ t y‖) = R at key ⊢
  generalize Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) = E' at key ⊢
  generalize Real.exp (g (ρ * ‖σ t y‖ : ℝ)) = E at key ⊢
  have e3 (x : ℍ[ℝ]) : x * imQ (direction he u y) * imQ (direction he u y) = -x := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, e3] at key ⊢
  clear hL hL' hw hp hq hG hD hT hGN e3
  have hρ0 := hρ.ne'
  linear_combination (norm := skip) ρ • key
  match_scalars <;> field_simp <;> ring

end SeibergWitten.VortexSurface
