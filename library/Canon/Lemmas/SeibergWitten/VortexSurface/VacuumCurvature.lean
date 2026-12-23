/-
The curvature of the vacuum of the sections of a line bundle.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# The curvature of the vacuum

Two sections of the line bundle `v σ = σ n` differ by a complex function `a + b i`. Off the zeros
their connections differ by the derivative of its angle, so both have the same curvature.

## Main results

* `SeibergWitten.VortexSurface.vacuumForm_smul_add_smul`: the connections of two sections.
* `SeibergWitten.VortexSurface.exists_pathCurvature_vacuumForm_eq`: the curvature.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The algebra for another section. -/
private theorem form_of_section {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {σ : ℍ[ℝ]}
    (hσ : imQ v * σ = σ * imQ n) (A B G D : ℍ[ℝ]) (a b : ℝ)
    (hD : star G * imQ v = (2 : ℝ) • (D * imQ n * star σ)) :
    star ((a ^ 2 + b ^ 2) • G + ‖σ‖ ^ 2 • ((2 * a) • A + (2 * b) • B)) * imQ v -
        (2 : ℝ) • ((star A * σ + a • D + (star B * (σ * imQ n) + b • (D * imQ n))) * imQ n *
          star (a • σ + b • (σ * imQ n))) =
      (2 * ‖σ‖ ^ 2) • star (a • B - b • A) := by
  have h1 := imQ_mul_self_of_dotProduct_self hn
  have h2 : σ * star σ = ((‖σ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h3 : imQ n * star (a • σ + b • (σ * imQ n)) = a • (imQ n * star σ) + b • star σ := by
    rw [star_add, Quaternion.star_smul, Quaternion.star_smul, star_mul, star_imQ, mul_add,
      mul_smul_comm, mul_smul_comm, neg_mul, mul_neg, ← mul_assoc, h1, neg_one_mul, neg_neg]
  have h4 (q : ℍ[ℝ]) : q * σ * (imQ n * star σ) = ‖σ‖ ^ 2 • (q * imQ v) := by
    rw [mul_assoc, ← mul_assoc σ, ← hσ, mul_assoc, h2, Quaternion.mul_coe_eq_smul, mul_smul_comm]
  have h5 (q : ℍ[ℝ]) : q * σ * star σ = ‖σ‖ ^ 2 • q := by
    rw [mul_assoc, h2, Quaternion.mul_coe_eq_smul]
  have h6 (q : ℍ[ℝ]) : q * (σ * imQ n) * (imQ n * star σ) = -(‖σ‖ ^ 2 • q) := by
    rw [mul_assoc, mul_assoc σ, ← mul_assoc (imQ n), h1, neg_one_mul, mul_neg, mul_neg, h2,
      Quaternion.mul_coe_eq_smul]
  have h7 (q : ℍ[ℝ]) : q * (σ * imQ n) * star σ = ‖σ‖ ^ 2 • (q * imQ v) := by
    rw [← h4, ← mul_assoc, ← mul_assoc]
  have h8 : D * imQ n * (imQ n * star σ) = -(D * star σ) := by
    rw [mul_assoc, ← mul_assoc (imQ n), h1, neg_one_mul, mul_neg]
  have h9 : D * (imQ n * star σ) = D * imQ n * star σ := (mul_assoc _ _ _).symm
  rw [mul_assoc _ (imQ n) (star _), h3]
  simp only [star_add, star_sub, Quaternion.star_smul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, hD, h4, h5, h6, h7, h8, h9]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]}
  {a b : ℝ → Y → ℝ}

/-- The length of a complex multiple. -/
theorem norm_sq_smul_add_smul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (q : ℍ[ℝ]) (a b : ℝ) :
    ‖a • q + b • (q * imQ n)‖ ^ 2 = (a * a + b * b) * ‖q‖ ^ 2 := by
  have h1 : ⟪q, q * imQ n⟫ = 0 := by
    have h2 := inner_mul_imQ n q q
    rw [real_inner_comm] at h2
    linarith
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul,
    norm_mul, norm_imQ hn, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

section Sections

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
  (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)

include hn hn1 hσ hσv ha hb

/-- The vacuum of another section of the line bundle. -/
theorem vacuumForm_smul_add_smul (h0 : σ t y ≠ 0) (hab : a t y ^ 2 + b t y ^ 2 ≠ 0) :
    vacuumForm he u v (fun s z => a s z • σ s z + b s z • (σ s z * imQ (direction he u z))) t y =
      vacuumForm he u v σ t y + (2 * (a t y ^ 2 + b t y ^ 2)⁻¹) •
        (a t y • pathGradient e b t y - b t y • pathGradient e a t y) := by
  have hs := norm_ne_zero_iff.2 h0
  have h1 := norm_sq_smul_add_smul (hn1 y) (σ t y) (a t y) (b t y)
  have h2 : a t y • σ t y + b t y • (σ t y * imQ (direction he u y)) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← pow_ne_zero_iff two_ne_zero, h1, ← sq, ← sq]
    exact mul_ne_zero hab (pow_ne_zero 2 hs)
  have h3 := vacuumForm_sub (he := he) (u := u) (v := v) (vacuumForm he u v σ) h0 (hn1 y)
  have h4 := vacuumForm_sub (he := he) (u := u) (v := v)
    (σ := fun s z => a s z • σ s z + b s z • (σ s z * imQ (direction he u z)))
    (vacuumForm he u v σ) h2 (hn1 y)
  rw [sub_self, eq_comm, smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero 2 hs)),
    star_eq_zero, sub_eq_zero, two_mul, ← two_smul ℝ] at h3
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have ha1 := ha.mdifferentiableAt (x := (t, y)) (by simp)
  have hb1 := hb.mdifferentiableAt (x := (t, y)) (by simp)
  have hσn : IsSmoothFunctionFamily fun s z => σ s z * imQ (direction he u z) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := σ) hσ
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn))
  have hσn1 := hσn.mdifferentiableAt (x := (t, y)) (by simp)
  have h5 : pathGradient e (fun s z =>
      ‖a s z • σ s z + b s z • (σ s z * imQ (direction he u z))‖ ^ 2) t y =
        (a t y ^ 2 + b t y ^ 2) • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y +
          ‖σ t y‖ ^ 2 •
            ((2 * a t y) • pathGradient e a t y + (2 * b t y) • pathGradient e b t y) := by
    have h6 (s : ℝ) (z : Y) := norm_sq_smul_add_smul (hn1 z) (σ s z) (a s z) (b s z)
    simp only [h6]
    rw [pathGradient_mul ((ha1.mul ha1).add (hb1.mul hb1))
      ((isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (x := (t, y)) (by simp)),
      pathGradient_add (ha1.mul ha1) (hb1.mul hb1), pathGradient_mul ha1 ha1,
      pathGradient_mul hb1 hb1]
    module
  have h6 := pathDirac_add (he := he) (u := u) (P := vacuumForm he u v σ)
    (φ := fun s z => a s z • σ s z) (χ := fun s z => b s z • (σ s z * imQ (direction he u z)))
    (ha1.smul hσ1) (hb1.smul hσn1)
  rw [pathDirac_smul ha1 hσ1, pathDirac_smul hb1 hσn1, pathDirac_mul_direction hn hn1 hσ] at h6
  rw [← sub_eq_iff_eq_add', h4, h5, h6, two_mul (_ * _), ← two_smul ℝ,
    form_of_section (hn1 y) (hσv t y) _ _ _ _ _ _ h3, h1, Quaternion.star_smul, star_star,
    smul_smul]
  congr 1
  field_simp

variable (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)

include hv

/-- The curvature of the vacuum of a complex multiple of a section. -/
theorem pathCurvature_vacuumForm_smul_add_smul (h0 : σ t y ≠ 0)
    (hab : a t y ^ 2 + b t y ^ 2 ≠ 0) :
    pathCurvature he u (vacuumForm he u v
      fun s z => a s z • σ s z + b s z • (σ s z * imQ (direction he u z))) t y =
        pathCurvature he u (vacuumForm he u v σ) t y := by
  obtain ⟨V, hV, hV'⟩ := exists_contMDiff_eq_vacuumForm (he := he) (p := (t, y)) hn hv hσ h0
  have hσ1 := ((hV (t, y)).congr_of_eventuallyEq hV').mdifferentiableAt (by simp)
  have ha1 := ha.mdifferentiableAt (x := (t, y)) (by simp)
  have hb1 := hb.mdifferentiableAt (x := (t, y)) (by simp)
  have hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => a p.1 p.2 * a p.1 p.2 + b p.1 p.2 * b p.1 p.2) (t, y) :=
    (ha1.mul ha1).add (hb1.mul hb1)
  have hab' : a t y * a t y + b t y * b t y ≠ 0 := by simpa only [← sq] using hab
  have hd (k : ℝ) : HasDerivAt (fun x => k * x⁻¹) (k * -((a t y * a t y + b t y * b t y) ^ 2)⁻¹)
      (a t y * a t y + b t y * b t y) := (hasDerivAt_inv hab').const_mul k
  have hR (k : ℝ) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => k * (a p.1 p.2 * a p.1 p.2 + b p.1 p.2 * b p.1 p.2)⁻¹) (t, y) :=
    (hd k).differentiableAt.comp_mdifferentiableAt
      (f := fun p : ℝ × Y => a p.1 p.2 * a p.1 p.2 + b p.1 p.2 * b p.1 p.2) hq
  have hG (k : ℝ) : pathGradient e (fun s z => k * (a s z * a s z + b s z * b s z)⁻¹) t y =
      (k * -((a t y * a t y + b t y * b t y) ^ 2)⁻¹) •
        ((2 * a t y) • pathGradient e a t y + (2 * b t y) • pathGradient e b t y) := by
    rw [pathGradient_eq_smul (g := fun s z => a s z * a s z + b s z * b s z) fun w => by
      rw [pathDeriv_comp (f := fun s z => a s z * a s z + b s z * b s z) hq
        (hd k).differentiableAt, fderiv_eq_smul_deriv, (hd k).deriv, smul_eq_mul, mul_comm],
      pathGradient_add (ha1.mul ha1) (hb1.mul hb1), pathGradient_mul ha1 ha1,
      pathGradient_mul hb1 hb1]
    module
  have h1 : pathCurvature he u (vacuumForm he u v
      fun s z => a s z • σ s z + b s z • (σ s z * imQ (direction he u z))) t y =
      pathCurvature he u (fun s z => vacuumForm he u v σ s z +
        (2 * (a s z * a s z + b s z * b s z)⁻¹ * a s z) • pathGradient e b s z +
        (-2 * (a s z * a s z + b s z * b s z)⁻¹ * b s z) • pathGradient e a s z) t y := by
    refine pathCurvature_congr ?_
    filter_upwards [hσ.continuous.continuousAt.eventually_ne h0,
      ((ha.continuous.pow 2).add (hb.continuous.pow 2)).continuousAt.eventually_ne hab] with p h1 h2
    rw [vacuumForm_smul_add_smul hn hn1 hσ hσv ha hb h1 h2]
    simp only [← sq]
    module
  have hf1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => 2 * (a p.1 p.2 * a p.1 p.2 + b p.1 p.2 * b p.1 p.2)⁻¹ * a p.1 p.2) (t, y) :=
    (hR 2).mul ha1
  have hf2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => -2 * (a p.1 p.2 * a p.1 p.2 + b p.1 p.2 * b p.1 p.2)⁻¹ * b p.1 p.2)
      (t, y) := (hR (-2)).mul hb1
  have h2 := pathCurvature_add_smul_pathGradient (he := he) (u := u) hσ1
    (f := fun s z => 2 * (a s z * a s z + b s z * b s z)⁻¹ * a s z) hf1 hb
  have h3 := pathCurvature_add_smul_pathGradient (he := he) (u := u)
    (P := fun s z => vacuumForm he u v σ s z +
      (2 * (a s z * a s z + b s z * b s z)⁻¹ * a s z) • pathGradient e b s z)
    (f := fun s z => -2 * (a s z * a s z + b s z * b s z)⁻¹ * b s z)
    (hσ1.add (hf1.smul ((contMDiff_pathGradient he hb).mdifferentiableAt (by simp)))) hf2 ha
  rw [h1, h3, h2, sub_sub, sub_eq_self, pathGradient_mul (hR 2) ha1, pathGradient_mul (hR (-2)) hb1,
    hG, hG]
  generalize pathGradient e a t y = A
  generalize pathGradient e b t y = B
  have h4 (q : ℍ[ℝ]) : (q * star q).im = 0 := by
    rw [Quaternion.self_mul_star, Quaternion.im_coe]
  have h5 : (B * star A).im = -(A * star B).im := by
    rw [← Quaternion.im_star, star_mul, star_star]
  simp only [add_mul, smul_add, smul_mul_assoc, Quaternion.im_add, Quaternion.im_smul, h4, h5]
  have h6 : 4 * (a t y * a t y + b t y * b t y)⁻¹ -
      4 * (a t y * a t y + b t y * b t y) * ((a t y * a t y + b t y * b t y) ^ 2)⁻¹ = 0 := by
    field_simp
    ring
  rw [← zero_smul ℝ (A * star B).im, ← h6]
  module

omit ha hb in
/-- The curvature of the vacuum does not depend on the section. -/
theorem pathCurvature_vacuumForm_eq (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => τ p.1 p.2)
    (hτv : ∀ t y, imQ (v t y) * τ t y = τ t y * imQ (direction he u y)) (h0 : σ t y ≠ 0)
    (h1 : τ t y ≠ 0) : pathCurvature he u (vacuumForm he u v σ) t y =
      pathCurvature he u (vacuumForm he u v τ) t y := by
  have hz : IsSmoothFunctionFamily fun s z => σ s z * star (τ s z) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := σ) hσ
      (IsSmoothFunctionFamily.clm_comp (u := τ) hτ starQuaternionCLM)
  have ha : IsSmoothFunctionFamily fun s z => (σ s z * star (τ s z)).re := by
    have h2 (q : ℍ[ℝ]) : q.re = innerSL ℝ (1 : ℍ[ℝ]) q := by simp [Quaternion.inner_def]
    simp only [h2]
    exact hz.clm_comp (innerSL ℝ (1 : ℍ[ℝ]))
  have hb : IsSmoothFunctionFamily fun s z => ⟪σ s z * star (τ s z), imQ (v s z)⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hz (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM)
  have h2 (s : ℝ) (z : Y) := norm_sq_smul_eq (hv1 s z) (hτv s z) (hσv s z)
  have h3 := pathCurvature_vacuumForm_smul_add_smul hn hn1 hσ hσv
    (a := fun s z => ‖τ s z‖ ^ 2) (b := fun _ _ => 0) (isSmoothFunctionFamily_norm_sq hτ)
    contMDiff_const hv h0 (by simpa using h1)
  have h4 := pathCurvature_vacuumForm_smul_add_smul hn hn1 hτ hτv
    (a := fun s z => (σ s z * star (τ s z)).re)
    (b := fun s z => ⟪σ s z * star (τ s z), imQ (v s z)⟫) ha hb hv h1
    (by rw [(h2 t y).2]; exact pow_ne_zero 2 (mul_ne_zero (by simpa using h0) (by simpa using h1)))
  simp only [zero_smul, add_zero, fun s z => (h2 s z).1] at h3
  rw [← h3, h4]

omit hn1 hσv ha hb in
/-- The curvature of the vacuum is smooth off the zeros of the section. -/
theorem contMDiffAt_pathCurvature_vacuumForm {p : ℝ × Y} (h0 : σ p.1 p.2 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => pathCurvature he u (vacuumForm he u v σ) p.1 p.2) p := by
  obtain ⟨P, hP, h1⟩ := exists_contMDiff_eq_vacuumForm (he := he) hn hv hσ h0
  refine (contMDiff_pathCurvature hn hP p).congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_nhds] with q hq
  exact pathCurvature_congr hq

end Sections

/-- **The curvature of the vacuum** does not depend on the section of the line bundle. -/
theorem exists_pathCurvature_vacuumForm_eq
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ c : ℝ → Y → Fin 3 → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) ∧
      ∀ σ : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => σ p.1 p.2) →
      (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) → ∀ t y, σ t y ≠ 0 →
        pathCurvature he u (vacuumForm he u v σ) t y = imQ (c t y) := by
  choose q hq using fun t y => exists_alphaPart_ne_zero (v t y) (direction he u y)
  let α (q : ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] := alphaPart (v t y) (direction he u y) q
  have hα (q : ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => α q p.1 p.2 := contMDiff_alphaPart hn hv q
  have hαv (q : ℍ[ℝ]) (t : ℝ) (y : Y) : imQ (v t y) * α q t y = α q t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  refine ⟨fun t y => imPart (pathCurvature he u (vacuumForm he u v (α (q t y))) t y), fun p => ?_,
    fun σ hσ hσv t y h0 =>
      pathCurvature_vacuumForm_eq hn hn1 hσ hσv hv hv1 (hα _) (hαv _) h0 (hq t y)⟩
  have h1 := contMDiffAt_pathCurvature_vacuumForm (he := he) hn (hα (q p.1 p.2)) hv (hq p.1 p.2)
  refine (imVecCLM.contMDiff.contMDiffAt.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [(hα (q p.1 p.2)).continuous.continuousAt.eventually_ne (hq p.1 p.2)] with r hr
  exact congrArg imPart (pathCurvature_vacuumForm_eq hn hn1 (hα _) (hαv _) hv hv1 (hα _) (hαv _)
    (hq r.1 r.2) hr)

end SeibergWitten.VortexSurface
