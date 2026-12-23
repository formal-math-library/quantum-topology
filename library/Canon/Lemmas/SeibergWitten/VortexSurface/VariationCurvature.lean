/-
The linearised equation for the curvature on the variation of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianParts
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeVariation

/-!
# The curvature and the variation of a vortex

The first component of the linearised Seiberg-Witten equations takes the variation of a vortex along
the normal field `η` to the mode of the Dirac operator of `η`, up to terms that are small near the
centre and multiples of the vectors `1` and `v`.

## Main results

* `SeibergWitten.VortexSurface.pathCurvature_modeVariation`: the curvature.
* `SeibergWitten.VortexSurface.pathHessian_modeVariation_im`: the equation for the curvature.
* `SeibergWitten.VortexSurface.pathHessian_modeVariation_re`: the gauge condition.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
  {P B σ η : ℝ → Y → ℍ[ℝ]}

/-- The sum in the modes of the second type, off the centre. -/
private theorem smul_sum_unit_mul (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (t : ℝ) (y : Y) (x : ℍ[ℝ]) :
    ‖σ t y‖ ^ 2 • ∑ k, unit k * x * imQ (direction he u y) * star (pathDeriv e σ t y (unit k)) =
      normalVector e σ t y (σ t y) * x * imQ (direction he u y) * star (σ t y) +
        normalVector e σ t y (σ t y * imQ (direction he u y)) * x * star (σ t y) +
      ‖σ t y‖ ^ 2 • ∑ k, unit k * x * imQ (direction he u y) *
        star (betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))) := by
  have hnn := imQ_mul_self_of_dotProduct_self (hn1 y)
  have h1 (k : Fin 4) : ‖σ t y‖ ^ 2 • star (pathDeriv e σ t y (unit k)) =
      ⟪pathDeriv e σ t y (unit k), σ t y⟫ • star (σ t y) -
        ⟪pathDeriv e σ t y (unit k), σ t y * imQ (direction he u y)⟫ •
          (imQ (direction he u y) * star (σ t y)) +
      ‖σ t y‖ ^ 2 • star (betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))) := by
    have h2 := congrArg star (inner_smul_add_inner_smul (hv1 t y) (hn1 y) (hσv t y)
      (pathDeriv e σ t y (unit k)))
    simp only [star_add, star_sub, Quaternion.star_smul, star_mul, star_imQ, smul_sub, neg_mul,
      smul_neg] at h2
    rw [← sub_eq_add_neg] at h2
    rw [h2, sub_add_cancel]
  have h3 (x : ℍ[ℝ]) : x * imQ (direction he u y) * (imQ (direction he u y) * star (σ t y)) =
      -(x * star (σ t y)) := by
    rw [← mul_assoc, mul_assoc x, hnn, mul_neg_one, neg_mul]
  simp only [Finset.smul_sum, ← mul_smul_comm, h1, mul_add, mul_sub, Finset.sum_add_distrib,
    normalVector, Finset.sum_mul]
  simp only [mul_smul_comm, h3, smul_mul_assoc, smul_neg, sub_neg_eq_add, Finset.sum_add_distrib]

variable (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
  (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
  (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))

include hg hρ hn hn1 hv hv1 hσ hσv

/-- The connection of the variation of a vortex, off the centre. -/
private theorem vortexForm_sub_modeVariation {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) {w : ℍ[ℝ]}
    (hw : imQ (v t y) * w = w * imQ (direction he u y)) : vortexForm he u v g ρ P σ t y -
      2 * star (modeVariation he u v κ g ρ P σ B t y w).fst =
        P t y + (-((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) +
          ρ * √(κ / 2) * massFactor g (ρ * ‖σ t y‖) * ⟪w, σ t y⟫) •
            (vacuumForm he u v σ t y - P t y) +
        (ρ * √(κ / 2) * massFactor g (ρ * ‖σ t y‖) * (-ρ ^ 2 * ((ρ * ‖σ t y‖) ^ 2)⁻¹) *
          ⟪w, σ t y * imQ (direction he u y)⟫) • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
  have hq0 := norm_ne_zero_iff.2 h0
  have h1 := congrArg star (star_modeVector (P := P) (T := star (normalVector e σ t y (σ t y)) *
      imQ (v t y) - pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))
    hn hn1 hv hv1 hσ hσv hw h0 (div_mul_cancel₀ _ (pow_ne_zero 2 hq0)).symm
      (div_mul_cancel₀ _ (pow_ne_zero 2 hq0)).symm rfl rfl)
  rw [star_star] at h1
  rw [modeVariation, WithLp.toLp_fst, Quaternion.star_smul, star_star, h1,
    vortexForm_eq hg hρ hn hn1 hv hv1 hσ hσv]
  beta_reduce
  rw [vacuumForm_sub P h0 (hn1 y), pathGradient_norm_sq (hσ.mdifferentiableAt (by simp))]
  simp only [two_mul, star_sub, star_add, Quaternion.star_smul, star_mul, star_star, star_imQ,
    mul_smul_comm]
  match_scalars <;> field_simp <;> ring

include hP hη hηv

/-- **The curvature, linearised at a vortex**, on the variation of the vortex. -/
theorem pathCurvature_modeVariation {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) {p : ℝ}
    {G T A C : ℍ[ℝ]} (hp : ⟪η t y, σ t y⟫ = p * ‖σ t y‖ ^ 2)
    (hG : G = star (normalVector e σ t y (σ t y)))
    (hT : T = G * imQ (v t y) -
      pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))
    (hA : A = star (pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y))
    (hC : C = star (pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y)) :
    (1 / 2 : ℝ) • (pathCurvature he u (fun s z => vortexForm he u v g ρ P σ s z -
        2 * star (modeVariation he u v κ g ρ P σ B s z (η s z)).fst) t y -
      pathCurvature he u (vortexForm he u v g ρ P σ) t y) =
    (ρ * √(κ / 2)) • ((1 / 2 * massFactor g (ρ * ‖σ t y‖) * (p * ‖σ t y‖ ^ 2)) •
        (pathCurvature he u (vacuumForm he u v σ) t y - pathCurvature he u P t y) +
      (‖σ t y‖ ^ 2)⁻¹ • (massFactor g (ρ * ‖σ t y‖) • ((star C * G).im - (star A * T).im) +
        (2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * moveFactor g (ρ * ‖σ t y‖) *
          ‖σ t y‖ ^ 2 * p) • (star G * T).im)) := by
  have hs : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ hs
  have hNs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp_contMDiff hσ
  have hN1 := hNs.mdifferentiableAt (x := (t, y)) (by simp)
  have hσn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => σ p.1 p.2 * imQ (direction he u p.2) :=
    isSmoothFunctionFamily_bilin (f := σ) (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ]) hσ
      (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))
  have hP' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := σ) (innerSL ℝ) hη hσ).mdifferentiableAt (by simp)
  have hQ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪η p.1 p.2, σ p.1 p.2 * imQ (direction he u p.2)⟫) (t, y) :=
    (isSmoothFunctionFamily_bilin (f := η) (g := fun s z => σ s z * imQ (direction he u z))
      (innerSL ℝ) hη hσn).mdifferentiableAt (by simp)
  obtain ⟨V, hV, hV'⟩ := exists_contMDiff_eq_vacuumForm (he := he) (p := (t, y)) hn hv hσ h0
  have hV := ((hV (t, y)).congr_of_eventuallyEq hV').mdifferentiableAt (by simp)
  have hP1 := hP.mdifferentiableAt (x := (t, y)) (by simp)
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have d1 := (hasDerivAt_massFactor hg hr).const_mul (ρ * √(κ / 2))
  have d2 : HasDerivAt (fun r => ρ * √(κ / 2) * massFactor g r * (-ρ ^ 2 * (r ^ 2)⁻¹)) _
      (ρ * ‖σ t y‖) :=
    d1.mul (((hasDerivAt_pow 2 (ρ * ‖σ t y‖)).inv (by positivity)).const_mul (-ρ ^ 2))
  obtain ⟨r1, r2⟩ := pathGradient_radial (e := e) hσ1 h0 d1
  obtain ⟨r3, r4⟩ := pathGradient_radial (e := e) hσ1 h0 d2
  obtain ⟨r5, r6⟩ := pathGradient_radial (e := e) hσ1 h0 (hasDerivAt_sq_mul_slope hg hr)
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), vortexForm he u v g ρ P σ q.1 q.2 -
      2 * star (modeVariation he u v κ g ρ P σ B q.1 q.2 (η q.1 q.2)).fst =
        P q.1 q.2 + (-((ρ * ‖σ q.1 q.2‖) ^ 2 * slope g (ρ * ‖σ q.1 q.2‖)) +
          ρ * √(κ / 2) * massFactor g (ρ * ‖σ q.1 q.2‖) * ⟪η q.1 q.2, σ q.1 q.2⟫) •
            (vacuumForm he u v σ q.1 q.2 - P q.1 q.2) +
        (ρ * √(κ / 2) * massFactor g (ρ * ‖σ q.1 q.2‖) * (-ρ ^ 2 * ((ρ * ‖σ q.1 q.2‖) ^ 2)⁻¹) *
          ⟪η q.1 q.2, σ q.1 q.2 * imQ (direction he u q.2)⟫) •
            pathGradient e (fun s z => ‖σ s z‖ ^ 2) q.1 q.2 := by
    filter_upwards [hσ.continuous.continuousAt.eventually_ne h0] with q hq
    exact vortexForm_sub_modeVariation hg hρ hn hn1 hv hv1 hσ hσv hq (hηv _ _)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × Y =>
      -((ρ * ‖σ q.1 q.2‖) ^ 2 * slope g (ρ * ‖σ q.1 q.2‖)) +
        ρ * √(κ / 2) * massFactor g (ρ * ‖σ q.1 q.2‖) * ⟪η q.1 q.2, σ q.1 q.2⟫) (t, y) :=
    r5.add (r1.mul hP')
  have h3 := pathCurvature_congr (he := he) (u := u) (t := t) (y := y)
    (P := fun s z => vortexForm he u v g ρ P σ s z -
      2 * star (modeVariation he u v κ g ρ P σ B s z (η s z)).fst)
    (Q := fun s z => P s z + (-((ρ * ‖σ s z‖) ^ 2 * slope g (ρ * ‖σ s z‖)) +
          ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖) * ⟪η s z, σ s z⟫) •
            (vacuumForm he u v σ s z - P s z) +
        (ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖) * (-ρ ^ 2 * ((ρ * ‖σ s z‖) ^ 2)⁻¹) *
          ⟪η s z, σ s z * imQ (direction he u z)⟫) •
            pathGradient e (fun s z => ‖σ s z‖ ^ 2) s z) h1
  have h4 := pathCurvature_add_smul_pathGradient (he := he) (u := u) (c := fun s z => ‖σ s z‖ ^ 2)
    (P := fun s z => P s z + (-((ρ * ‖σ s z‖) ^ 2 * slope g (ρ * ‖σ s z‖)) +
          ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖) * ⟪η s z, σ s z⟫) •
            (vacuumForm he u v σ s z - P s z)) (f := fun s z => ρ * √(κ / 2) *
              massFactor g (ρ * ‖σ s z‖) * (-ρ ^ 2 * ((ρ * ‖σ s z‖) ^ 2)⁻¹) *
          ⟪η s z, σ s z * imQ (direction he u z)⟫) (hP1.add (h2.smul (hV.sub hP1))) (r3.mul hQ') hNs
  have g1 := pathGradient_add (e := e)
    (f := fun s z => -((ρ * ‖σ s z‖) ^ 2 * slope g (ρ * ‖σ s z‖)))
    (g := fun s z => ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖) * ⟪η s z, σ s z⟫) r5 (r1.mul hP')
  have g2 := pathGradient_mul (e := e) (f := fun s z => ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖))
    (g := fun s z => ⟪η s z, σ s z⟫) r1 hP'
  have g3 := pathGradient_mul (e := e) (f := fun s z => ρ * √(κ / 2) * massFactor g (ρ * ‖σ s z‖) *
      (-ρ ^ 2 * ((ρ * ‖σ s z‖) ^ 2)⁻¹))
    (g := fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) r3 hQ'
  rw [h3, h4, pathCurvature_add_smul hP1 hV h2, vortexForm_eq hg hρ hn hn1 hv hv1 hσ hσv,
    pathCurvature_add_smul hP1 hV r5, g1, g2, g3, r2, r4, vacuumForm_sub P h0 (hn1 y)]
  have hGN : pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = (2 : ℝ) • star G := by
    rw [pathGradient_norm_sq (hσ.mdifferentiableAt (by simp)), hG, star_star]
  have hA' : pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y = star A := by rw [hA, star_star]
  have hC' : pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y = star C := by
    rw [hC, star_star]
  have hT' : star ((2 : ℝ) • star G) * imQ (v t y) -
      2 * (pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y)) = (2 : ℝ) • T := by
    rw [hT, Quaternion.star_smul, star_star, two_mul, smul_mul_assoc]
    module
  rw [hGN, hT', hA', hC', hp]
  have i1 (x : ℍ[ℝ]) : (star x * x).im = 0 := by
    rw [Quaternion.star_mul_self]
    exact Quaternion.im_coe _
  have hs0 := hs.ne'
  have hρ0 := hρ.ne'
  simp only [Quaternion.star_smul, star_star, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Quaternion.im_add, Quaternion.im_smul, i1]
  match_scalars <;> field_simp <;> ring

variable (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => modeVector he u v P σ p.1 p.2 (η p.1 p.2))

include hB hX

/-- **The equation for the curvature, linearised at a vortex**, on the variation of the vortex. -/
theorem pathHessian_modeVariation_im
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) {p q : ℝ}
    {G T A C : ℍ[ℝ]} (hp : ⟪η t y, σ t y⟫ = p * ‖σ t y‖ ^ 2)
    (hq : ⟪η t y, σ t y * imQ (direction he u y)⟫ = q * ‖σ t y‖ ^ 2)
    (hG : G = star (normalVector e σ t y (σ t y)))
    (hT : T = G * imQ (v t y) -
      pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y))
    (hA : A = star (pathGradient e (fun s z => ⟪η s z, σ s z⟫) t y))
    (hC : C = star (pathGradient e (fun s z => ⟪η s z, σ s z * imQ (direction he u z)⟫) t y))
    (w : ℝ → Y → ℍ[ℝ]) :
    (pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      (fun s z => modeVariation he u v κ g ρ P σ B s z (η s z)) t y).fst.im =
    (comode he u κ g ρ σ w t y).fst + (ρ * √(κ / 2)) • ((‖σ t y‖ ^ 2)⁻¹ •
      (massFactor g (ρ * ‖σ t y‖) • ((star C * G).im - (star A * T).im) +
        (2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * moveFactor g (ρ * ‖σ t y‖) *
          ‖σ t y‖ ^ 2 * p) • (star G * T).im - ‖σ t y‖ ^ 2 • ((moveFactor g (ρ * ‖σ t y‖) •
            (p • σ t y + q • (σ t y * imQ (direction he u y))) -
          (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖)) *
            (p * ‖σ t y‖ ^ 2)) • B t y +
          (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * (q * ‖σ t y‖ ^ 2)) •
            (B t y * imQ (direction he u y))) * imQ (direction he u y) *
          ((2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • star (σ t y) +
            (massFactor g (ρ * ‖σ t y‖) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • star (B t y))).im -
        (1 / 2 * massFactor g (ρ * ‖σ t y‖)) • (star G * w t y * imQ (direction he u y) *
          star (σ t y) + star T * w t y * star (σ t y)).im) +
      ((1 / 2 * massFactor g (ρ * ‖σ t y‖) * (p * ‖σ t y‖ ^ 2)) •
        (pathCurvature he u (vacuumForm he u v σ) t y - pathCurvature he u P t y) +
      (1 / 2 * massFactor g (ρ * ‖σ t y‖)) •
        ((lineForm he v t y - (1 / 2 : ℝ) • P t y) * w t y * star (σ t y) -
          ∑ k, unit k * w t y * imQ (direction he u y) *
            star (betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k)))).im)) := by
  have hN : ‖σ t y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  obtain ⟨h1, h2⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ hn hn1 hv hv1 hσ hP hB hσv
  rw [pathHessian_fst_im hu hu0 h1 h2 (contMDiff_modeVariation hg hρ hn hn1 hv hv1 hσ hσv hB hη hX),
    pathCurvature_modeVariation hg hρ hn hn1 hv hv1 hσ hσv hP hη hηv h0 hp hG hT hA hC,
    modeVariation_snd_mul, hp, hq]
  have hw := eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) (hηv t y) h0 hp hq
  have h3 := smul_sum_unit_mul (e := e) hn1 hv1 hσv t y (w t y)
  have h4 : normalVector e σ t y (σ t y) = star G := by rw [hG, star_star]
  have h5 : normalVector e σ t y (σ t y * imQ (direction he u y)) =
      star T - ‖σ t y‖ ^ 2 • (lineForm he v t y - (1 / 2 : ℝ) • P t y) := by
    rw [normalVector_mul_imQ hn hn1 hv hσ hσv hv1 P, hT, h4]
    simp only [star_sub, star_mul, star_star, star_imQ, neg_mul, mul_neg, mul_assoc]
    abel
  have h6 : (comode he u κ g ρ σ w t y).fst =
      (ρ * √(κ / 2)) • (1 / 2 * massFactor g (ρ * ‖σ t y‖)) •
        (∑ k, unit k * w t y * imQ (direction he u y) * star (pathDeriv e σ t y (unit k))).im := by
    rw [comode, modeValue, WithLp.smul_fst, WithLp.toLp_fst, massFactor]
    module
  rw [← eq_inv_smul_iff₀ hN, h4, h5] at h3
  rw [h6, h3, ← hw]
  simp only [sub_mul, smul_mul_assoc, Quaternion.im_add, Quaternion.im_sub, Quaternion.im_smul]
  match_scalars <;> field_simp <;> ring

omit hP in
/-- **The gauge condition, linearised at a vortex**, on the variation of the vortex. -/
theorem pathHessian_modeVariation_re {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) {p q : ℝ}
    {G T : ℍ[ℝ]} (hp : ⟪η t y, σ t y⟫ = p * ‖σ t y‖ ^ 2)
    (hq : ⟪η t y, σ t y * imQ (direction he u y)⟫ = q * ‖σ t y‖ ^ 2)
    (hG : G = star (normalVector e σ t y (σ t y)))
    (hT : T = G * imQ (v t y) -
      pathDirac he u P σ t y * imQ (direction he u y) * star (σ t y)) :
    (pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      (fun s z => modeVariation he u v κ g ρ P σ B s z (η s z)) t y).fst.re =
    ρ * √(κ / 2) * (2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * moveFactor g (ρ * ‖σ t y‖) *
        (star G * (p • T - q • G)).re -
      ((moveFactor g (ρ * ‖σ t y‖) • (p • σ t y + q • (σ t y * imQ (direction he u y))) -
          (1 / 2 * (turnFactor g (ρ * ‖σ t y‖) + 2 * moveFactor g (ρ * ‖σ t y‖)) *
            (p * ‖σ t y‖ ^ 2)) • B t y +
          (1 / 2 * turnFactor g (ρ * ‖σ t y‖) * (q * ‖σ t y‖ ^ 2)) •
            (B t y * imQ (direction he u y))) * imQ (direction he u y) *
          ((2 * ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • star (σ t y) +
            (massFactor g (ρ * ‖σ t y‖) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • star (B t y))).re) +
      ((sliceTerm u 0 he y (modeVariation he u v κ g ρ P σ B t y (η t y))).fst.re -
        ρ * √(κ / 2) * massFactor g (ρ * ‖σ t y‖) * (∑ k, unit k * star (pathDeriv e
          (fun s z => modeVector he u v P σ s z (η s z)) t y (unit k))).re) := by
  have hr : 0 < ρ * ‖σ t y‖ := mul_pos hρ (norm_pos_iff.2 h0)
  have hV := contMDiff_modeVariation (κ := κ) hg hρ hn hn1 hv hv1 hσ hσv hB hη hX
  have d1 : HasDerivAt (fun r => ρ * √(κ / 2) * -massFactor g r) _ (ρ * ‖σ t y‖) :=
    (hasDerivAt_massFactor hg hr).neg.const_mul (ρ * √(κ / 2))
  obtain ⟨r1, r2⟩ := pathGradient_radial (e := e)
    (hσ.mdifferentiableAt (x := (t, y)) (by simp)) h0 d1
  have hX1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
    (fun p : ℝ × Y => modeVector he u v P σ p.1 p.2 (η p.1 p.2)) (t, y) :=
      hX.mdifferentiableAt (by simp)
  have hX2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
    (fun p : ℝ × Y => star (modeVector he u v P σ p.1 p.2 (η p.1 p.2))) (t, y) :=
      ContMDiff.mdifferentiableAt (starQuaternionCLM.contMDiff.comp hX) (by simp)
  have h1 (h : ℍ[ℝ]) := pathDeriv_smul (e := e) (c := fun s z =>
    ρ * √(κ / 2) * -massFactor g (ρ * ‖σ s z‖))
    (f := fun s z => star (modeVector he u v P σ s z (η s z))) r1 hX2 h
  have h2 (h : ℍ[ℝ]) : pathDeriv e (fun s z => star (modeVector he u v P σ s z (η s z))) t y h =
      star (pathDeriv e (fun s z => modeVector he u v P σ s z (η s z)) t y h) := by
    have h3 := pathDeriv_comp (e := e) (f := fun s z => modeVector he u v P σ s z (η s z))
      (g := starQuaternionCLM) hX1 starQuaternionCLM.differentiableAt h
    rwa [starQuaternionCLM.fderiv] at h3
  rw [pathHessian_fst_eq (hV.mdifferentiableAt (by simp)), modeVariation_snd_mul, hp, hq]
  have h3 : ∑ k, unit k * pathDeriv e
      (fun s z => (modeVariation he u v κ g ρ P σ B s z (η s z)).fst) t y (unit k) =
        pathGradient e (fun s z => ρ * √(κ / 2) * -massFactor g (ρ * ‖σ s z‖)) t y *
          star (modeVector he u v P σ t y (η t y)) +
        (ρ * √(κ / 2) * -massFactor g (ρ * ‖σ t y‖)) • ∑ k, unit k * star (pathDeriv e
          (fun s z => modeVector he u v P σ s z (η s z)) t y (unit k)) := by
    simp only [modeVariation, WithLp.toLp_fst, h1, h2, pathGradient, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  have hGN : pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y = (2 : ℝ) • star G := by
    rw [pathGradient_norm_sq (hσ.mdifferentiableAt (by simp)), hG, star_star]
  have hw := eq_smul_add_smul (hv1 t y) (hn1 y) (hσv t y) (hηv t y) h0 hp hq
  have hs0 := norm_ne_zero_iff.2 h0
  rw [h3, r2, hGN, star_modeVector (T := T) hn hn1 hv hv1 hσ hσv (hηv t y) h0 hp hq hG hT, ← hw]
  simp only [smul_mul_assoc, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
  field_simp
  ring

end SeibergWitten.VortexSurface
