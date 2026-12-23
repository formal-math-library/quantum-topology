/-
Modes of turned functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Modes of turned functions on a wide strip

Functions on a wide strip are normal fields along a holomorphic curve, and the complex structure
turns these fields. We show that the modes of the turned fields are the turned modes, up to a small
error. The angle may depend on the point of the curve.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_turn_unitMode_le`: normal fields.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_turn_mode_le`: functions on a wide
  strip.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {c c' : ℝ → Y → ℝ}

/-- **The modes of turned normal fields** are the turned modes, up to a small error. -/
theorem IsCurveSetting.exists_pathMean_turn_unitMode_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hc : HasBoundedDerivs e c)
    (hc' : HasBoundedDerivs e c') : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (η ζ : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsTestField univ η → IsTestField Ω (spread σ d foot η) →
      (∀ t y, σ t y = 0 →
        ζ t y = c t y • η t y + c' t y • (η t y * imQ (direction he u y))) →
      pathMean e (fun t y => c t y • unitMode he u v κ₀ f σ d foot η ρ t y +
          c' t y • turnPair (v t y) (direction he u y) (unitMode he u v κ₀ f σ d foot η ρ t y) -
          unitMode he u v κ₀ f σ d foot ζ ρ t y) ≤
        C / ρ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_pathMean_unitMode_le hf hκ₀
  obtain ⟨C₂, hC₂, h2⟩ := exists_pathMean_turnPair_mode_sub_le hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le
    hf hκ₀
  obtain ⟨D, hD⟩ := h.exists_abs_sub_foot_le hσ hc
  obtain ⟨D', hD'⟩ := h.exists_abs_sub_foot_le hσ hc'
  obtain ⟨M, hM⟩ := hc'.exists_norm_le []
  obtain ⟨N, hN⟩ : ∃ N, N = (√(∫ z : ℂ, ‖modeValue κ₀ f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  have hM' (t : ℝ) (y : Y) : |c' t y| ≤ |M| := (hM t y).trans (le_abs_self M)
  refine ⟨(|D| + |D'|) * C₁ + |M| * (|N| * C₂), by positivity, fun ρ η ζ hρ hη hηΩ hζ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hturn := (hη.spread_mul h.isNormalSection h.isRetraction hηΩ
    (M := fun _ y => imQ (direction he u y)) ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)).2
  -- modes are test fields
  have hmode {q : ℝ → Y → ℍ[ℝ]} (hq : IsTestField Ω (spread σ d foot q)) :
      IsTestField univ (unitMode he u v κ₀ f σ d foot q ρ) := by
    have h3 := isTestField_mode (κ := κ₀) hf hρ0 hn hn1 h.contMDiff h.dotProduct_self
      hσ.contMDiff hσ.imQ_mul (isTestField_normalField (he := he) (u := u) hn h.contMDiff hq)
    exact IsTestField.smul ⟨h3.1, h3.2.1, subset_univ _⟩ _
  have hm := hmode hηΩ
  have hm' := hmode hturn
  have h3 := h1 ρ 1 η (fun t y => ‖σ t y‖) hρ zero_le_one hη hηΩ
    (fun t y _ => by rw [abs_norm, one_mul]) _ (.inl rfl)
  have h4 := h2 ρ η hρ hη hηΩ
  choose T T' hT using fun (t : ℝ) (y : Y) => exists_linearMap_modes he u v κ₀ f σ d foot ρ t y
  have e1 (t : ℝ) (y : Y) : unitMode he u v κ₀ f σ d foot ζ ρ t y =
      c (foot (t, y)).1 (foot (t, y)).2 • unitMode he u v κ₀ f σ d foot η ρ t y +
        c' (foot (t, y)).1 (foot (t, y)).2 • unitMode he u v κ₀ f σ d foot
          (fun t y => η t y * imQ (direction he u y)) ρ t y := by
    rw [(hT t y _).1, (hT t y _).1, (hT t y _).1, h.isRetraction.spread_congr hζ, ← map_smul,
      ← map_smul, ← map_add]
    congr 1
    simp only [spread, smul_add, smul_comm (tubeCutoff σ d t y)]
  have e2 (t : ℝ) (y : Y) : turnPair (v t y) (direction he u y)
      (unitMode he u v κ₀ f σ d foot η ρ t y) - unitMode he u v κ₀ f σ d foot
        (fun t y => η t y * imQ (direction he u y)) ρ t y = N • (turnPair (v t y) (direction he u y)
          (mode v e κ₀ f ρ σ (normalField he u v σ d foot η) t y) -
        mode v e κ₀ f ρ σ (normalField he u v σ d foot fun s z =>
          η s z * imQ (direction he u z)) t y) := by
    have h4 (V : SpinorPair) : turnPair (v t y) (direction he u y) (N • V) =
        N • turnPair (v t y) (direction he u y) V :=
      pair_ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)
    rw [unitMode, unitMode, ← hN, h4, smul_sub]
  have e3 (t : ℝ) (y : Y) (h0 : ¬‖σ t y‖ < d) : unitMode he u v κ₀ f σ d foot η ρ t y = 0 ∧
      unitMode he u v κ₀ f σ d foot ζ ρ t y = 0 := by
    have h5 (q : ℝ → Y → ℍ[ℝ]) : spread σ d foot q t y = 0 := by
      rw [spread, tubeCutoff_eq_zero h.isRetraction.pos (by linarith [h.isRetraction.pos]),
        zero_smul]
    rw [(hT t y _).1, (hT t y _).1, h5, h5, map_zero]
    exact ⟨rfl, rfl⟩
  generalize unitMode he u v κ₀ f σ d foot η ρ = m at *
  generalize unitMode he u v κ₀ f σ d foot (fun t y => η t y * imQ (direction he u y)) ρ = m' at *
  have h5 : IsCompactPath fun t y => ‖σ t y‖ • m t y :=
    hm.isCompactPath.of_eq_zero (hσ.contMDiff.continuous.norm.smul hm.1.continuous)
      fun t y h0 => by rw [h0, smul_zero]
  have h6 : IsCompactPath fun t y => turnPair (v t y) (direction he u y) (m t y) - m' t y :=
    (hm.turnPair h.contMDiff_field h.field_ne_zero h.contMDiff).isCompactPath.sub hm'.isCompactPath
  have h7 (t : ℝ) (y : Y) : ‖c t y • m t y + c' t y • turnPair (v t y) (direction he u y) (m t y) -
      unitMode he u v κ₀ f σ d foot ζ ρ t y‖ ≤ (|D| + |D'|) * ‖‖σ t y‖ • m t y‖ +
        |M| * ‖turnPair (v t y) (direction he u y) (m t y) - m' t y‖ := by
    by_cases h0 : ‖σ t y‖ < d
    · have e4 : c t y • m t y + c' t y • turnPair (v t y) (direction he u y) (m t y) -
          unitMode he u v κ₀ f σ d foot ζ ρ t y =
          (c t y - c (foot (t, y)).1 (foot (t, y)).2) • m t y +
            (c' t y - c' (foot (t, y)).1 (foot (t, y)).2) •
              turnPair (v t y) (direction he u y) (m t y) +
            c' (foot (t, y)).1 (foot (t, y)).2 •
              (turnPair (v t y) (direction he u y) (m t y) - m' t y) := by
        rw [e1]
        module
      have e5 := mul_le_mul_of_nonneg_right ((hD t y h0).trans
        (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _))) (norm_nonneg (m t y))
      have e6 := mul_le_mul_of_nonneg_right ((hD' t y h0).trans
        (mul_le_mul_of_nonneg_right (le_abs_self D') (norm_nonneg _))) (norm_nonneg (m t y))
      rw [e4]
      refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_norm,
        norm_turnPair (h.dotProduct_self t y) (hn1 y), Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, add_mul, ← mul_assoc, ← mul_assoc]
      exact add_le_add (add_le_add e5 e6) (mul_le_mul_of_nonneg_right (hM' _ _) (norm_nonneg _))
    · rw [(e3 t y h0).1, (e3 t y h0).2]
      have h8 : turnPair (v t y) (direction he u y) 0 = 0 := by simp [turnPair]
      rw [h8, smul_zero, smul_zero, add_zero, sub_zero, norm_zero]
      positivity
  refine ((h5.norm_le_add he h6 (by positivity) (abs_nonneg M) h7).1).trans ?_
  simp only [e2, pathMean_const_smul]
  rw [one_mul] at h3
  have h8 := mul_le_mul_of_nonneg_left ((le_div_iff₀' hρ0).2 h3.2)
    (by positivity : 0 ≤ |D| + |D'|)
  have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ |M| * |N|)
  rw [← mul_assoc]
  refine (add_le_add h8 h9).trans_eq ?_
  ring

namespace WideCurve

variable {g : ℕ} {K κ A r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **The modes of turned functions on a wide strip** are the turned modes, up to a small error. -/
theorem IsWide.exists_pathMean_turn_mode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hc : HasBoundedDerivs e c)
    (hc' : HasBoundedDerivs e c') : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (a b : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ t y, X.σ t y = 0 → X.L (t, y) (b (X.π (t, y))) = c t y • X.L (t, y) (a (X.π (t, y))) +
        c' t y • (X.L (t, y) (a (X.π (t, y))) * imQ (direction he u y))) →
      pathMean e (fun t y => c t y • X.mode he u κ₀ f ρ a t y +
          c' t y • turnPair (X.v t y) (direction he u y) (X.mode he u κ₀ f ρ a t y) -
          X.mode he u κ₀ f ρ b t y) ≤ C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, hC, h1⟩ := hX.isCurveSetting_region.exists_pathMean_turn_unitMode_le
    hX.isTransverseSection hf hκ₀ hc hc'
  refine ⟨C * √|K'|, by positivity, fun ρ a b hρ ha hab => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨η, hη, hηΩ, -, hηa, e1⟩ := hX.exists_mode_eq ha
  rw [e1]
  refine (h1 ρ η (fun t y => X.L (t, y) (b (X.π (t, y)))) hρ hη hηΩ fun t y h0 => by
    rw [hηa t y h0, hab t y h0]).trans ?_
  rw [mul_div_right_comm, mul_assoc, ← Real.sqrt_mul (abs_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((hL.curveIntegral_le η hη.1.continuous a ha (.inl hηa)).trans ?_)) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)

end WideCurve

end SeibergWitten.VortexSurface
