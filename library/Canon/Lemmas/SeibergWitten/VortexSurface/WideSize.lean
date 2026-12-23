/-
The size of variations near a holomorphic curve, in terms of functions on its wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# The size of variations near a curve

Near a holomorphic curve the size of a variation that nearly solves the formal adjoint of the
linearised equations is its product with a mode of the second type. On a part of the curve where
conormal fields are values of functions on the strip, this is the mode of such a function.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsInner`: these parts of the curve.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_smul_le`: the size of variations.
-/

open Complex Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K K₁ κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {E : Fin g → Set ℂ} {θ : ℝ → Y → ℝ}

/-- Where the function `θ` on the curve is not zero, conormal fields are values of functions on the
strip. The components `j` of these functions vanish off the sets `E j`. There normal fields do not
see components off these sets. -/
structure IsInner (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K : ℝ) (E : Fin g → Set ℂ) (θ : ℝ → Y → ℝ)
    (X : WideCurve Y g) : Prop where
  hasBoundedDerivs : HasBoundedDerivs e θ
  mem_Icc (t : ℝ) (y : Y) : θ t y ∈ Icc (0 : ℝ) 1
  le_weight {t : ℝ} {y : Y} (h : θ t y ≠ 0) : 3 ≤ X.w t y
  apply_eq_zero {t : ℝ} {y : Y} (h0 : X.σ t y = 0) (h : θ t y ≠ 0) {b : EuclideanSpace ℂ (Fin g)}
    (hb : ∀ j, b j ≠ 0 → X.π (t, y) ∉ E j) : X.L (t, y) b = 0
  exists_function {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hc : IsConormal he u X.v X.σ x)
    (h0 : ∀ t y, θ t y = 0 → x t y = 0) : ∃ c : ℂ → EuclideanSpace ℂ (Fin g),
      Continuous c ∧ HasCompactSupport c ∧
        (∀ t y, X.σ t y = 0 → X.L' (t, y) (c (X.π (t, y))) = x t y) ∧
        (∀ j z, c z j ≠ 0 → z ∈ E j) ∧
        ∫ z, ‖c z‖ ^ 2 ≤ K * curveIntegral e X.σ X.foot fun t y => ‖x t y‖ ^ 2

/-- **The size of variations near the curve** is seen by functions on the strip. -/
theorem IsWide.exists_pathMean_smul_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hK₁ : 0 ≤ K₁) (hθ : X.IsInner he u K₁ E θ) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      X.IsNear he u κ₀ f 1 ρ B φ → IsTestField univ V → ∃ c : ℂ → EuclideanSpace ℂ (Fin g),
        Continuous c ∧ HasCompactSupport c ∧
        (∀ j z, c z j ≠ 0 → z ∈ E j) ∧ ∫ z, ‖c z‖ ^ 2 ≤ K₁ ∧
        pathMean e (fun t y => θ t y • V t y) ≤
          ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
            C / ρ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) := by
  obtain ⟨m₀, hm₀, hm⟩ := hX.exists_le_strength
  obtain ⟨C, ρ₀, -, h1⟩ := hX.isCurveSetting.exists_pathMean_smul_le_integral
    hX.isTransverseSection hf hκ₀ hX.strength hm₀ hm hX.exists_strength_sub_le hX.weight
    hX.mem_of_weight_pos hθ.hasBoundedDerivs hθ.mem_Icc fun _ _ => hθ.le_weight
  refine ⟨C, ρ₀, fun ρ B φ V hρ hB hV => ?_⟩
  obtain ⟨x, hx, -, hxc, hx0, hx1, h2⟩ :=
    h1 ρ B φ V hρ hB.contMDiff_form hB.contMDiff_spinor hB.norm_sub_le hV
  obtain ⟨c, hc, hcs, hcx, hcp, hcK⟩ := hθ.exists_function hx hxc hx0
  refine ⟨c, hc, hcs, hcp, hcK.trans (mul_le_of_le_one_right hK₁ hx1), ?_⟩
  have h3 : spread X.σ X.d X.foot x =
      spread X.σ X.d X.foot fun t y => X.L' (t, y) (c (X.π (t, y))) := by
    have hR := hX.isCurveSetting.isRetraction
    have hd := hR.pos
    refine funext₂ fun t y => ?_
    rcases lt_or_ge ‖X.σ t y‖ X.d with h1 | h1
    · rw [spread, spread, hcx _ _ (hR.eq_zero (t, y) h1)]
    · rw [spread, spread, tubeCutoff_eq_zero hd (by linarith), zero_smul, zero_smul]
  simpa only [comode, unitComode, h3] using h2

end SeibergWitten.VortexSurface.WideCurve
