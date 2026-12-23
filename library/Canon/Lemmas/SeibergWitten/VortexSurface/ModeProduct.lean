/-
Products of the modes along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts

/-!
# Products of modes along a curve

The products in mean square of modes of the same type are nearly those of the spinors on the curve,
up to a constant factor.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_mode_mode_sub_le`: modes of the first type.
* `SeibergWitten.VortexSurface.exists_abs_integral_comode_sub_le`: modes of the second type.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- If two quadratic functions are nearly proportional, then so are their mixed terms. -/
private theorem abs_sub_mul_le_of_forall {a b c a' b' c' m ε : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a')
    (hc : 0 ≤ c') (h : ∀ s : ℝ, |a - 2 * s * b + s ^ 2 * c - m * (a' - 2 * s * b' + s ^ 2 * c')| ≤
      ε * (a' - 2 * s * b' + s ^ 2 * c')) : |b - m * b'| ≤ ε * (√a' * √c') := by
  have h1 (s : ℝ) : 0 ≤ ε * c' * (s * s) + -2 * (b - m * b') * s + ε * a' := by
    have h2 := (neg_le_abs _).trans (h s)
    have h3 := (le_abs_self _).trans (h (-s))
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
  linarith

/-- Linear combinations of functions on the curve. -/
private theorem spread_sub_smul {Y : Type*} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    (x w : ℝ → Y → ℍ[ℝ]) (s : ℝ) : (spread σ d foot fun t y => x t y - s • w t y) =
      fun t y => spread σ d foot x t y - s • spread σ d foot w t y :=
  funext fun t => funext fun y => by simp only [spread, smul_sub, smul_comm s]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d κ : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Linear combinations of modes of the first type. -/
private theorem mode_sub_smul (x w : ℝ → Y → ℍ[ℝ]) (s ρ t : ℝ) (y : Y) :
    mode v e κ g ρ σ (normalField he u v σ d foot fun t y => x t y - s • w t y) t y =
      mode v e κ g ρ σ (normalField he u v σ d foot x) t y -
        s • mode v e κ g ρ σ (normalField he u v σ d foot w) t y := by
  have h1 (a b : ℍ[ℝ]) : normalVector e σ t y (a - s • b) =
      normalVector e σ t y a - s • normalVector e σ t y b := by
    simp only [normalVector_eq_adjoint (t, y), map_sub, map_smul]
  simp only [mode, normalField_sub, normalField_smul, h1, star_sub, Quaternion.star_smul, sub_mul,
    smul_mul_assoc]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [modeValue]
    module
  · simp [modeValue]
    module

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The norm of a difference. -/
private theorem pathMean_sub_smul_sq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {f g : ℝ → Y → W} (hf : IsCompactPath f)
    (hg : IsCompactPath g) (s : ℝ) : pathMean e (fun t y => f t y - s • g t y) ^ 2 =
      pathMean e f ^ 2 -
        2 * s * ∫ p : ℝ × Y, ⟪f p.1 p.2, g p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
          s ^ 2 * pathMean e g ^ 2 := by
  have h1 := hf.integrable_inner he hf
  have h2 := (hf.integrable_inner he hg).const_mul (2 * s)
  have h3 := (hg.integrable_inner he hg).const_mul (s ^ 2)
  have h4 : Integrable (fun p : ℝ × Y => ⟪f p.1 p.2, f p.1 p.2⟫ -
    2 * s * ⟪f p.1 p.2, g p.1 p.2⟫) (volume.prod (frameVolume e)) := h1.sub h2
  simp only [pathMean_sq, ← real_inner_self_eq_norm_sq]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2, ← integral_add h4 h3]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (f p.1 p.2)]
  ring

variable [T2Space Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hvl hv1 hσ hd hc

/-- The integral over the curve of the square of a difference. -/
theorem curveIntegral_norm_sub_smul_sq {x w : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
    (hxΩ : IsTestField Ω (spread σ d foot x)) (hw : IsTestField univ w)
    (hwΩ : IsTestField Ω (spread σ d foot w)) (s : ℝ) :
    curveIntegral e σ foot (fun t y => ‖x t y - s • w t y‖ ^ 2) =
      curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) -
        2 * s * curveIntegral e σ foot (fun t y => ⟪x t y, w t y⟫) +
          s ^ 2 * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  have g1 := isCurveFunction_norm_sq hd hx hxΩ
  have g2 := isCurveFunction_norm_sq hd hw hwΩ
  have g3 := hx.isCurveFunction_inner hd hxΩ hw.1.continuous
  have g4 := g1.of_eq_zero g2 (h := fun t y => 1 * ‖x t y‖ ^ 2 + s ^ 2 * ‖w t y‖ ^ 2)
    ((g1.1.const_mul _).add (g2.1.const_mul _)) fun t y h h' => by rw [h, h']; ring
  rw [curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g4 g3 1 (-(2 * s)) fun t y _ => ?_,
    curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g1 g2 1 (s ^ 2) fun t y _ => rfl]
  · ring
  · rw [norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

/-- Products of fields that depend linearly on spinors on the curve, with nearly the same norms. -/
private theorem abs_integral_inner_sub_le {x w : ℝ → Y → ℍ[ℝ]} {U V : ℝ → Y → SpinorPair}
    {c C ρ : ℝ} (hρ : 0 < ρ) (hx : IsTestField univ x) (hxΩ : IsTestField Ω (spread σ d foot x))
    (hw : IsTestField univ w) (hwΩ : IsTestField Ω (spread σ d foot w)) (hU : IsTestField Ω U)
    (hV : IsTestField Ω V) (h : ∀ s : ℝ, |pathMean e (fun t y => U t y - s • V t y) ^ 2 -
        c * curveIntegral e σ foot (fun t y => ‖x t y - s • w t y‖ ^ 2)| ≤
      C / ρ * curveIntegral e σ foot fun t y => ‖x t y - s • w t y‖ ^ 2) :
    |∫ p : ℝ × Y, ⟪U p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
        c * curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
      |C| / ρ * (√(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  have h1 (s : ℝ) := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc (hx.sub (hw.smul s))
    (by rw [spread_sub_smul]; exact hxΩ.sub (hwΩ.smul s))
  simp only [pathMean_sub_smul_sq he hU.isCompactPath hV.isCompactPath,
    curveIntegral_norm_sub_smul_sq hn hn1 hv hvl hv1 hσ hd hc hx hxΩ hw hwΩ] at h h1
  exact abs_sub_mul_le_of_forall (by positivity)
    (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hxΩ)
    (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hwΩ) fun s =>
    (h s).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self C) hρ.le) (h1 s))

variable (hg : IsProfile κ g) (hκ : 0 < κ)

include hg hκ

/-- **Products of modes** of the first type. -/
theorem exists_abs_integral_mode_mode_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (x w : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) →
      (∀ t y, imQ (v t y) * x t y = x t y * imQ (direction he u y)) → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) →
      (∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) →
      |∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot x) p.1 p.2,
            mode v e κ g ρ σ (normalField he u v σ d foot w) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) -
          (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
            curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
        C / ρ * (√(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  obtain ⟨C, h1⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  refine ⟨|C|, abs_nonneg C, fun ρ x w hρ hx hxΩ hxv hw hwΩ hwv => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h2 {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω (spread σ d foot x)) :=
    isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField (he := he) (u := u) hn hv hx)
  refine abs_integral_inner_sub_le hn hn1 hv hvl hv1 hσ hd hc hρ0 hx hxΩ hw hwΩ (h2 hxΩ) (h2 hwΩ)
    fun s => ?_
  have h3 := (h1 ρ _ hρ (hx.sub (hw.smul s)) (by
    rw [spread_sub_smul]
    exact hxΩ.sub (hwΩ.smul s))).1 fun t y => by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hxv, hwv]
  rwa [show mode v e κ g ρ σ (normalField he u v σ d foot fun t y => x t y - s • w t y) = _ from
    funext fun t => funext fun y => mode_sub_smul x w s ρ t y] at h3

/-- **Products of modes** of the second type. -/
theorem exists_abs_integral_comode_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (x w : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) → IsConormal he u v σ x →
      IsTestField univ w → IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      |∫ p : ℝ × Y, ⟪comode he u κ g ρ σ (spread σ d foot x) p.1 p.2,
            comode he u κ g ρ σ (spread σ d foot w) p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
            curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
        C / ρ * (√(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  obtain ⟨C, h1⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  refine ⟨|C|, abs_nonneg C, fun ρ x w hρ hx hxΩ hxc hw hwΩ hwc => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h2 {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω (spread σ d foot x)) :=
    isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hx
  refine abs_integral_inner_sub_le hn hn1 hv hvl hv1 hσ hd hc hρ0 hx hxΩ hw hwΩ (h2 hxΩ) (h2 hwΩ)
    fun s => ?_
  have h3 := (h1 ρ _ hρ (hx.sub (hw.smul s)) (by
    rw [spread_sub_smul]
    exact hxΩ.sub (hwΩ.smul s))).2 fun t y h0 a b ha hb => by
      rw [inner_sub_left, real_inner_smul_left, hxc t y h0 a b ha hb, hwc t y h0 a b ha hb,
        mul_zero, sub_zero]
  rwa [spread_sub_smul, show comode he u κ g ρ σ (fun t y => _) = _ from
    funext fun t => funext fun y => comode_sub_smul _ s t y] at h3

end SeibergWitten.VortexSurface
