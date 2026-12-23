/-
The linearised equation of a holomorphic curve and functions that are cut off.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# The operator of a curve with a wide strip

On a wide strip the linearised equation of a holomorphic curve commutes with cutting off, up to the
derivatives of the cut-off functions.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.norm_operator_cutStrip_sub_le`: the operator of a
  function that is cut off.
-/

open Complex FloerAnalysis Manifold Set
open FurtherProofs.InstantonKnot (wallField)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- A linear map acts on a component alone if it is bounded by it. -/
private theorem apply_congr {f : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {C : ℝ}
    {j : Fin g} (h : ∀ b, ‖f b j‖ ≤ C * ‖b j‖) {b b' : EuclideanSpace ℂ (Fin g)}
    (hb : b j = b' j) : f b j = f b' j := by
  have h1 := h (b - b')
  rw [map_sub, PiLp.sub_apply, PiLp.sub_apply, hb, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The derivative of functions that are cut off. -/
private theorem fderiv_cutStrip_apply {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hτ : ContDiff ℝ ∞ τ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ContDiff ℝ ∞ a) (z v : ℂ) (j : Fin g) :
    fderiv ℝ (cutStrip η τ a) z v j = (η j z.re * τ z) • fderiv ℝ a z v j +
      fderiv ℝ (fun z => η j z.re * τ z) z v • a z j := by
  have h1 (j : Fin g) : DifferentiableAt ℝ (fun z : ℂ => η j z.re * τ z) z :=
    (((hη j).comp reCLM.contDiff).mul hτ).differentiable (by simp) z
  have h2 (j : Fin g) : DifferentiableAt ℝ (fun z => a z j) z :=
    ((contDiff_piLp 2).1 ha j).differentiable (by simp) z
  have h3 (b : ℂ → EuclideanSpace ℂ (Fin g)) (hb : DifferentiableAt ℝ b z) :
      fderiv ℝ b z v j = fderiv ℝ (fun z => b z j) z v := by
    rw [(hasFDerivWithinAt_univ.1
      ((hasFDerivWithinAt_piLp 2).1 hb.hasFDerivAt.hasFDerivWithinAt j)).fderiv]
    rfl
  rw [h3 _ ((differentiableAt_piLp 2).2 fun j => (h1 j).smul (h2 j)),
    h3 a (ha.differentiable (by simp) z)]
  change fderiv ℝ (fun z => (η j z.re * τ z) • a z j) z v = _
  rw [fderiv_fun_smul (h1 j) (h2 j)]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K κ A r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ}
  {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

namespace WideCurve

/-- **The operator of a function that is cut off.** -/
theorem IsWide.norm_operator_cutStrip_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hτ : ContDiff ℝ ∞ τ)
    (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a) (z : ℂ) (j : Fin g) :
    ‖X.operator (cutStrip η τ a) z j - cutStrip η τ (X.operator a) z j‖ ≤
      3 * (‖fderiv ℝ (fun z => η j z.re * τ z) z‖ * ‖a z j‖) := by
  obtain ⟨hA, hA', hC⟩ : ‖X.A z (a z) j‖ ≤ 2 * ‖a z j‖ ∧
      (∀ b b' : EuclideanSpace ℂ (Fin g), b j = b' j → X.A z b j = X.A z b' j) ∧
        X.C z (cutStrip η τ a z) j = (η j z.re * τ z) • X.C z (a z) j := by
    by_cases h : z.re ∈ Icc 0 1
    · have h1 (i : Fin g) : η i z.re = 1 := hη1 i _ h
      refine ⟨?_, fun b b' hb => ?_, ?_⟩
      · rw [(hX.isWideLift.eq_page h _).1]
        linarith [norm_nonneg (a z j)]
      · rw [(hX.isWideLift.eq_page h _).1, (hX.isWideLift.eq_page h _).1, hb]
      · have h2 : cutStrip η τ a z = (η j z.re * τ z) • a z := by
          ext i
          simp [cutStrip, h1]
        rw [h2, map_smul]
        rfl
    · have h1 (b : EuclideanSpace ℂ (Fin g)) := hX.isWideLift.norm_layer_le h (j := j) b
      have h2 (b b' : EuclideanSpace ℂ (Fin g)) (hb : b j = b' j) : X.A z b j = X.A z b' j := by
        have h3 := apply_congr (f := X.A z - .id ℝ _) (C := 1 / 8)
          (fun b => (h1 b).1.trans_eq (by ring)) hb
        simpa [hb] using h3
      refine ⟨?_, h2, ?_⟩
      · have h3 : X.A z (a z) j = a z j + (X.A z (a z) - a z) j := by simp
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        linarith [(h1 (a z)).1, norm_nonneg (a z j)]
      · have h3 := apply_congr (f := X.C z - wallField X.m X.c (z.re, z.im)) (C := K)
          (fun b => (h1 b).2.1) (b := cutStrip η τ a z) (b' := (η j z.re * τ z) • a z) rfl
        have h4 : wallField X.m X.c (z.re, z.im) (cutStrip η τ a z) j =
            wallField X.m X.c (z.re, z.im) ((η j z.re * τ z) • a z) j := rfl
        rw [sub_apply, sub_apply, PiLp.sub_apply, PiLp.sub_apply, h4, sub_left_inj, map_smul] at h3
        exact h3
  set D := fderiv ℝ (fun z => η j z.re * τ z) z with hD
  have h1 : X.operator (cutStrip η τ a) z j - cutStrip η τ (X.operator a) z j =
      D I • X.A z (a z) j - I * D 1 • a z j := by
    have h2 : X.A z (fderiv ℝ (cutStrip η τ a) z I) j =
        (η j z.re * τ z) • X.A z (fderiv ℝ a z I) j + D I • X.A z (a z) j := by
      rw [hA' _ ((η j z.re * τ z) • fderiv ℝ a z I + D I • a z)
        (fderiv_cutStrip_apply hη hτ ha z I j), map_add, map_smul, map_smul]
      rfl
    change -(I * fderiv ℝ (cutStrip η τ a) z 1 j) + X.A z (fderiv ℝ (cutStrip η τ a) z I) j +
      X.C z (cutStrip η τ a z) j - (η j z.re * τ z) • (-(I * fderiv ℝ a z 1 j) +
        X.A z (fderiv ℝ a z I) j + X.C z (a z) j) = _
    rw [h2, hC, fderiv_cutStrip_apply hη hτ ha, ← hD]
    simp only [smul_add, smul_neg, mul_add, mul_smul_comm]
    ring
  rw [h1]
  have h2 (v : ℂ) (hv : ‖v‖ = 1) : ‖D v‖ ≤ ‖D‖ := D.unit_le_opNorm v hv.le
  have h3 := mul_le_mul (h2 I norm_I) hA (norm_nonneg _) (norm_nonneg D)
  have h4 := mul_le_mul_of_nonneg_right (h2 1 norm_one) (norm_nonneg (a z j))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_I, one_mul, norm_smul]
  linarith

end WideCurve

end SeibergWitten.VortexSurface
