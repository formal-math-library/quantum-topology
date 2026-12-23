/-
Variations off a region.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleModes
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceComodes

/-!
# Variations off a region

Along an invertible surface variations are bounded by the formal adjoint of the linearised
equations. If we know a variation on the surface near the boundary of a region, then it is enough to
know this value off the region. The factor of the known part does not depend on the other pieces of
the surface.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_isConcentratedField_gradient`: the variation
  where a function on the surface changes.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_pathMean_one_sub_smul_le`: the estimate.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_pathMean_one_sub_smul_add_le_of_clocks`: the
  estimate with clocks.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ w : ℝ → Y → ℝ}

omit [T2Space Y] in
/-- The products of a variation with the derivatives of a function, in coordinates. -/
private theorem pathMean_smul_pathSymbol_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q θ : ℝ → Y → ℝ}
    {V : ℝ → Y → SpinorPair} (hq : HasBoundedDerivs e q) (hθ : HasBoundedDerivs e θ)
    (hV : IsTestField univ V) :
    pathMean e (fun t y => q t y • pathSymbol (-1) (pathGradient e θ t y) (V t y)) ≤
      ∑ k, pathMean e fun t y => (q t y * pathDeriv e θ t y (unit k)) • V t y := by
  have hqV (k : Fin 4) : IsTestField univ fun t y =>
      (q t y * pathDeriv e θ t y (unit k)) • V t y := hV.smul_of_tsupport
    ((hq.prodMk he (hθ.pathDeriv he k)).comp he (contDiff_fst.mul contDiff_snd)).contMDiff
      (subset_univ _)
  have h1 (t : ℝ) (y : Y) : q t y • pathSymbol (-1) (pathGradient e θ t y) (V t y) =
      ∑ k, symbolBilin (-1) (unit k) ((q t y * pathDeriv e θ t y (unit k)) • V t y) := by
    rw [← symbolBilin_apply, pathGradient, map_sum, sum_apply, Finset.smul_sum]
    simp only [map_smul, smul_apply, smul_smul]
  simp only [h1]
  refine (IsCompactPath.pathMean_sum_le he Finset.univ fun k _ => (hqV k).isCompactPath.of_eq_zero
    ((symbolBilin (-1) (unit k)).continuous.comp (hqV k).1.continuous) fun t y h => by
      rw [h, map_zero]).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← one_mul (pathMean e fun t y => (q t y * pathDeriv e θ t y (unit k)) • V t y)]
  exact pathMean_le_mul he zero_le_one (hqV k) fun t y => by
    rw [symbolBilin_apply, norm_pathSymbol (.inr rfl), norm_unit]

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem pathGradient_ne_zero {θ : ℝ → Y → ℝ} {t : ℝ} {y : Y} {k : Fin 4}
    (hk : pathDeriv e θ t y (unit k) ≠ 0) : pathGradient e θ t y ≠ 0 := fun h0 => hk <| by
  have h1 := congrArg (fun q : ℍ[ℝ] => ⟪unit k, q⟫) h0
  simpa [pathGradient, inner_sum, real_inner_smul_right, inner_unit] using h1

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem isTestField_gradient (h : IsCurveSetting he u v Ω σ P B d foot R) {θ : ℝ → Y → ℝ}
    (hθ : HasBoundedDerivs e θ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ fun t y => pathSymbol (-1) (pathGradient e θ t y) (V t y) := by
  have h1 {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) := hW.pathHessian (he := he)
    (A := fun _ _ => 0) (φ := fun _ _ => 0) h.contMDiff_field h.field_ne_zero contMDiff_const
    contMDiff_const (-1)
  have h2 := (h1 (hV.smul_of_tsupport hθ.contMDiff (subset_univ _))).sub
    ((h1 hV).smul_of_tsupport hθ.contMDiff (subset_univ _))
  simpa only [pathHessian_smul (hθ.contMDiff.mdifferentiableAt (by simp))
    (hV.1.mdifferentiableAt (by simp)), add_sub_cancel_left] using h2

variable (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y) {θ q : ℝ → Y → ℝ}
  (hθ : HasBoundedDerivs e θ) (hq : HasBoundedDerivs e q)

include h hg hκ hμ hm hμm hθ hq

/-- **Variations where a function changes off the curve** are small. -/
private theorem exists_mul_pathMean_gradient_le {c : ℝ} (hc : 0 < c)
    (hqσ : ∀ t y, q t y ≠ 0 → pathGradient e θ t y ≠ 0 → (t, y) ∈ Ω ∧ c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      ρ * pathMean e (fun t y => q t y • pathSymbol (-1) (pathGradient e θ t y) (V t y)) ≤
        C * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) := by
  have hqθ (k : Fin 4) : HasBoundedDerivs e fun t y => q t y * pathDeriv e θ t y (unit k) :=
    (hq.prodMk he (hθ.pathDeriv he k)).comp he (contDiff_fst.mul contDiff_snd)
  have h0 {t : ℝ} {y : Y} {k : Fin 4} (hk : q t y * pathDeriv e θ t y (unit k) ≠ 0) :=
    hqσ t y (left_ne_zero_of_mul hk) (pathGradient_ne_zero (right_ne_zero_of_mul hk))
  choose C ρ₀ h1 using fun k => h.isNormalSection.exists_pathMean_smul_le_of_strength
    h.contMDiff_field h.field_ne_zero ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
    h.dotProduct_self hg hκ hμ hm hμm hc (hqθ k) fun t y hk => (h0 hk).2
  refine ⟨∑ k, |C k|, max 0 (∑ k, |ρ₀ k|), by positivity, fun ρ A φ V hρ hA hφ hAφ hV => ?_⟩
  obtain ⟨hρ0, hρ1⟩ := max_le_iff.1 hρ
  refine (mul_le_mul_of_nonneg_left (pathMean_smul_pathSymbol_le he hq hθ hV) hρ0).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (h1 k (-1) ρ A φ V (.inr rfl) ?_ hA hφ
    (fun t y hk => hAφ _ (h0 hk).1) hV).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))
  exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |ρ₀ k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k))).trans hρ1

/-- **Variations where a function changes** are concentrated on the curve. -/
theorem IsCurveSetting.exists_isConcentratedField_gradient (hσ : IsTransverseSection he u v σ)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hqw : ∀ t y, q t y ≠ 0 → 3 ≤ w t y) {Z : Set (ℝ × Y)}
    (hZ : ∀ t y, σ t y = 0 → pathGradient e θ t y ≠ 0 → (t, y) ∈ Z) :
    ∃ (D : (ℝ → Y → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair), 0 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      IsConcentratedField e σ Z D ρ (C * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)))
        fun t y => q t y • pathSymbol (-1) (pathGradient e θ t y) (V t y) := by
  obtain ⟨Q, hQ⟩ := hθ.exists_norm_pathGradient_le
  obtain ⟨Q', hQ'⟩ := hq.exists_norm_le []
  have hN (V : ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) :
      pathMean e V ≤ pathMean e V + pathMean e (pathHessian he u (-1) A φ V) :=
    le_add_of_nonneg_right (pathMean_nonneg _)
  -- the bound with a factor `χ`
  have h1 (χ : ℝ → Y → ℝ) (hχ : HasBoundedDerivs e χ)
      (h0 : ∀ t y, (t, y) ∈ Z → σ t y = 0 → χ t y = 0) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 0 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ V →
      ρ * pathMean e (fun t y => χ t y • q t y •
          pathSymbol (-1) (pathGradient e θ t y) (V t y)) ≤
        D * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) := by
    have hχq : HasBoundedDerivs e fun t y => χ t y * q t y :=
      (hχ.prodMk he hq).comp he (contDiff_fst.mul contDiff_snd)
    have hk (k : Fin 4) :
        HasBoundedDerivs e fun t y => χ t y * q t y * pathDeriv e θ t y (unit k) :=
      (hχq.prodMk he (hθ.pathDeriv he k)).comp he (contDiff_fst.mul contDiff_snd)
    choose C ρ₀ hC h2 using fun k => h.exists_mul_pathMean_smul_le hσ hg hκ hμ hm hμm hμσ hw hwΩ
      (hk k) (fun t y hσ0 => by
        by_contra h3
        exact h3 (by rw [h0 t y (hZ t y hσ0 (pathGradient_ne_zero (right_ne_zero_of_mul h3))) hσ0,
          zero_mul, zero_mul]))
      fun t y h3 => hqw t y (right_ne_zero_of_mul (left_ne_zero_of_mul h3))
    choose K hK using fun k => (hk k).exists_norm_le []
    refine ⟨∑ k, (C k + |ρ₀ k| * |K k|), Finset.sum_nonneg fun k _ =>
      add_nonneg (hC k) (by positivity), fun ρ A φ V hρ hA hφ hAφ hV => ?_⟩
    simp only [smul_smul]
    refine (mul_le_mul_of_nonneg_left (pathMean_smul_pathSymbol_le he hχq hθ hV) hρ).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h6 := add_nonneg (pathMean_nonneg (e := e) V)
      (pathMean_nonneg (e := e) (pathHessian he u (-1) A φ V))
    rcases le_total (ρ₀ k) ρ with h7 | h7
    · exact (h2 k ρ A φ V h7 hA hφ hAφ hV).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h6)
    · have h8 : pathMean e (fun t y => (χ t y * q t y * pathDeriv e θ t y (unit k)) • V t y) ≤
          |K k| * pathMean e V := pathMean_le_mul he (abs_nonneg _) hV fun t y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hK k t y).trans (le_abs_self _)) (norm_nonneg _)
      rw [add_mul]
      refine (mul_le_mul (h7.trans (le_abs_self _)) h8 (pathMean_nonneg _) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hN V A φ) (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg (hC k) h6))
  choose! D hD0 hD using h1
  refine ⟨D, max 1 (|Q'| * |Q|), by positivity,
    fun ρ A φ V hρ hA hφ hAφ hV => ⟨?_, ?_, fun χ hχ h0 => ?_⟩⟩
  · exact (isTestField_gradient h hθ hV).smul_of_tsupport hq.contMDiff (subset_univ _)
  · refine (pathMean_le_mul he (by positivity) hV fun t y => ?_).trans
      (mul_le_mul_of_nonneg_left (hN V A φ) (by positivity : 0 ≤ max 1 (|Q'| * |Q|)))
    rw [norm_smul, norm_pathSymbol (.inr rfl), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul ((hQ' t y).trans (le_abs_self _))
      ((hQ t y).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)).trans (le_max_right _ _))
        (norm_nonneg _)
  · exact (hD χ hχ h0 ρ A φ V hρ hA hφ hAφ hV).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
        (le_max_left _ _)) (hD0 χ hχ h0))

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- A bound for a vector and coefficients, if the coefficients have a small factor on the right. -/
private theorem add_le_of_small {y c k u X B E γ T s : ℝ} (hy : 0 ≤ y) (hkX : 0 ≤ k * X)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hET : E ≤ T) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hsB : s * B ≤ γ) (hu : u ≤ s / 2 * c) (h : y + c ≤ k * X + u + B * E + γ * T) :
    y + c ≤ 2 * (k * X) + B * E + 3 * (γ * T) := by
  have hT := hE.trans hET
  have h1 : 0 ≤ B * E := mul_nonneg hB hE
  have h2 : 0 ≤ γ * T := mul_nonneg hγ hT
  rcases le_or_gt c 0 with hc | hc
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ s / 2) hc]
  have h3 : s * c ≤ c := mul_le_of_le_one_left hc.le hs1
  have h4 : c ≤ 2 * (k * X + B * E + γ * T) := by linarith
  have h5 : s * c ≤ 2 * (k * X + γ * T + γ * T) := by
    refine (mul_le_mul_of_nonneg_left h4 hs).trans ?_
    have h5 := mul_le_of_le_one_left hkX hs1
    have h6 := mul_le_of_le_one_left h2 hs1
    have h7 := (mul_le_mul_of_nonneg_right hsB hE).trans (mul_le_mul_of_nonneg_left hET hγ)
    linarith
  linarith

/-- **Variations off a region** are bounded by the formal adjoint there, and by the variation where
the cut-off function `θ` changes. This function is one in the region. It may change near the surface
if this is invertible, and where the normal section is large. The adjoint may be bordered by fields
`G i`, concentrated on the zeros in `Z₃`, where `θ` is zero. On the right there may be a further
field `F`, concentrated on the surface. The factors of the last two terms depend only on the bound
`K` for the surface. -/
theorem StillSet.HasSurface.exists_pathMean_one_sub_smul_add_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      IsProfile κ f → (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
        (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
        IsPositiveMultiple Ω c σ₀ σ → N.IsContinued (interior N.carrier) v μ σ →
        ∀ {l' K : ℝ} {W : Set Y} {Z₁ Z₂ Z₃ : Set (ℝ × Y)} {ι₁ : Type} [Fintype ι₁]
          {G : ι₁ → ℝ → ℝ → Y → SpinorPair}, l ≤ l' →
          N.HasParts χ v T k m m' b η S l' L r σ W Z₁ Z₂ → 0 ≤ K → IsConcentrated e σ Z₃ G →
          HasCurveBound he u v κ f σ P B d foot (-1) G (fun (_ : Fin 0) _ _ _ => 0) Z₁ Z₂ K
            (1 / 4) →
        ∀ {w θ : ℝ → Y → ℝ} {Z₀ : Set (ℝ × Y)} {c₁ : ℝ}, HasBoundedDerivs e w →
          (∀ t y, 0 < w t y → (t, y) ∈ Ω) → HasBoundedDerivs e θ → 0 < c₁ →
          (∀ t y, pathGradient e θ t y ≠ 0 → 4 ≤ w t y ∨ (t, y) ∈ Ω ∧ c₁ ≤ ‖σ t y‖) →
          (∀ p ∈ Z₃, θ p.1 p.2 = 0) →
          (∀ p : ℝ × Y, σ p.1 p.2 = 0 → pathGradient e θ p.1 p.2 ≠ 0 ∨ p ∈ Z₀ ∪ Z₃ →
            p ∈ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ p.2 ∉ N.carrier ∧ ∀ j, χ j p.2 = 0) →
          ∀ (M γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 < γ → ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
            ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
            IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₀ ε M f σ P B a a' A φ →
            ∀ (U F : ℝ → Y → SpinorPair) (c : ι₁ → ℝ) (x : ℝ), IsTestField univ U →
              IsConcentratedField e σ Z₀ D ρ x F →
              pathMean e (fun t y => (1 - θ t y) • U t y) + ‖c‖ ≤
                K' * pathMean e (fun t y => (1 - θ t y) •
                  (pathHessian he u (-1) A φ U t y + ∑ i, c i • G i ρ t y + F t y)) +
                3 * (K + 1) * (pathMean e (fun t y => (1 - θ t y) • F t y) +
                  pathMean e fun t y => ‖pathGradient e θ t y‖ • U t y) +
                γ * (x + pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ := StillSet.HasSurface.exists_pathMean_le (Y := Y) hκ
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η} hχ h hf hν => ?_⟩
  obtain ⟨ε, l, hε, H⟩ := H (s := -1) hu0 hu hχ h hf hν (.inr rfl) fun h => by norm_num at h
  refine ⟨ε, max l 0, hε, fun L hL => ?_⟩
  obtain ⟨S₀, H⟩ := H L ((le_max_left _ _).trans hL)
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, H⟩ := H S hS
  refine ⟨r₀, hr₀, fun r c₀ d σ P B foot R hr hr' hΩ hσ h0 hσN {l' K W Z₁ Z₂ Z₃ ι₁} _ {G} hl' hP hK
    hG hc {w θ Z₀ c₁} hw hwΩ hθ hc₁ hθw hθ0 hZ₀ M γ D hγ => ?_⟩
  obtain ⟨hl1, hl2⟩ := max_le_iff.1 hl'
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  have hμσ : ∃ M, ∀ p ∈ simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier},
      |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨M, hM⟩ := h.exists_abs_sub_le
    obtain ⟨C, hC, h11⟩ := h0.exists_norm_le
    refine ⟨|M| * C ^ 2, fun p hp => ?_⟩
    refine ((hM p.1 p.2 fun h1 => hp.2 (h.subset_interior h1)).trans (mul_le_mul_of_nonneg_right
      (le_abs_self M) (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (h11 p hp).1
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Set (ℝ × Y), Z' = {p | σ p.1 p.2 = 0 ∧
    (pathGradient e θ p.1 p.2 ≠ 0 ∨ p ∈ Z₀ ∪ Z₃)} := ⟨_, rfl⟩
  -- the function changes near the surface and where the section is large
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Y → ℝ, q = fun t y => Real.smoothTransition (w t y - 3) := ⟨_, rfl⟩
  have hqd : HasBoundedDerivs e q := hq ▸
    hw.comp he (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hq1 : HasBoundedDerivs e fun t y => q t y - 1 :=
    hqd.comp he (contDiff_id.sub contDiff_const)
  obtain ⟨D₁, C₁, hC₁, h1⟩ := hΩ.exists_isConcentratedField_gradient hf hκ
    h.isSteady_length.toHasBoundedDerivs hm₀ hμm hθ hqd hσ hμσ hw hwΩ (Z := Z') (fun t y h2 => by
      by_contra! h3
      exact h2 (hq ▸ Real.smoothTransition.zero_of_nonpos (by linarith))) fun t y h2 h3 => by
      rw [hZ']
      exact ⟨h2, .inl h3⟩
  obtain ⟨C₂, ρ₂, hC₂, h1'⟩ := exists_mul_pathMean_gradient_le hΩ hf hκ
    h.isSteady_length.toHasBoundedDerivs hm₀ hμm hθ hq1 hc₁ fun t y h2 h3 =>
      (hθw t y h3).resolve_left fun h4 => h2 (by
        simp only [hq, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ w t y - 3), sub_self])
  have hθ1 : HasBoundedDerivs e fun t y => 1 - θ t y := hθ.comp he (contDiff_const.sub contDiff_id)
  obtain ⟨Q, hQ⟩ := hθ1.exists_norm_le []
  obtain ⟨γ', hγ', hγγ⟩ : ∃ γ' > 0, 3 * γ' * (max 1 Q + C₁ + 1) ≤ γ :=
    ⟨γ / (3 * (max 1 Q + C₁ + 1)), by positivity, by field_simp; rfl⟩
  have hG' : IsConcentrated e σ Z' G := ⟨hG.isTestField, hG.exists_pathMean_le,
    fun χ hχ h0 => hG.exists_pathMean_smul_le χ hχ fun t y hp h2 => h0 t y (by
      rw [hZ']
      exact ⟨h2, .inr (.inr hp)⟩) h2⟩
  obtain ⟨C₃, hC₃, h2'⟩ := hG.exists_cutoff_le he hθ1 fun t y hp _ => by rw [hθ0 _ hp, sub_zero]
  have hZ (p : ℝ × Y) (hp : σ p.1 p.2 = 0) (h2 : p ∈ Z') :
      p ∈ Z₂ ∩ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ ∀ j, χ j p.2 = 0 := by
    rw [hZ'] at h2
    obtain ⟨h3, h4, h5⟩ := hZ₀ p hp h2.2
    exact ⟨⟨hP.subset (hP.mem p hp (simpleRegion_subset (by linarith) (by linarith) (by norm_num)
      h3) h4 fun j hj => by simpa [h5 j] using hj.self_of_nhds), h3⟩, h5⟩
  obtain ⟨K', δ, ρ₀, hδ, H⟩ := H r c₀ d σ P B foot R hr hr' hΩ hσ h0 hσN (Z₀ := Z') hG'
    isConcentrated_of_isEmpty hP.isOpen hP.carrier_subset hK hc (fun p hp => ⟨hZ p hp,
      fun h2 h3 h4 => hP.mem p hp (simpleRegion_subset (by gcongr) le_rfl le_rfl h2) h3 h4,
        hP.mem_simpleRegion p⟩) M γ' (fun χ => |D fun t y => χ t y * (1 - θ t y)| + |D₁ χ|) hγ'
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = 2 * |K'| * C₃ * (1 + 3 * (K + 1) / γ') := ⟨_, rfl⟩
  refine ⟨2 * |K'|, min δ 1, max (max 1 ρ₁) (max ρ₀ (max ρ₂ (|K'| * C₂ / γ'))), by positivity,
    fun ρ A φ hρ hA U F c x hU hF => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4, hρ5⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hAφ := (hA.mono (min_le_right δ 1)).norm_sub_le
  have h2 := h1 ρ A φ U hρ0.le hA.contMDiff_form hA.contMDiff_spinor
    (fun p hp => hAφ p hp.1 hp.2) hU
  have h3 := h1' ρ A φ U hρ4 hA.contMDiff_form hA.contMDiff_spinor
    (fun p hp => hAφ p hp.1 hp.2) hU
  have hθU : IsTestField univ fun t y => (1 - θ t y) • U t y :=
    hU.smul_of_tsupport hθ1.contMDiff (subset_univ _)
  have hθF : IsTestField univ fun t y => (1 - θ t y) • F t y :=
    hF.isTestField.smul_of_tsupport hθ1.contMDiff (subset_univ _)
  have hx : 0 ≤ x := (pathMean_nonneg _).trans hF.pathMean_le
  have hN : 0 ≤ pathMean e U + pathMean e (pathHessian he u (-1) A φ U) :=
    add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have hFx : pathMean e (fun t y => (1 - θ t y) • F t y) ≤ max 1 Q * x :=
    (pathMean_le_mul he (by positivity) hF.isTestField fun t y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hQ t y).trans (le_max_right _ _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hF.pathMean_le (by positivity))
  -- the field on the right
  have h4 : IsConcentratedField e σ Z' (fun χ => |D fun t y => χ t y * (1 - θ t y)| + |D₁ χ|) ρ
      (max 1 Q * x + C₁ * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)))
      fun t y => (1 - θ t y) • F t y + q t y • pathSymbol (-1) (pathGradient e θ t y) (U t y) := by
    have hC := mul_nonneg hC₁ hN
    refine ⟨⟨hθF.1.add h2.isTestField.1, (hθF.isCompactPath.add h2.isTestField.isCompactPath).2,
      subset_univ _⟩, (hθF.isCompactPath.pathMean_add_le he
      h2.isTestField.isCompactPath).trans (add_le_add hFx h2.pathMean_le), fun q hq hq0 => ?_⟩
    have h5 := hF.mul_pathMean_smul_le (fun t y => q t y * (1 - θ t y))
      ((hq.prodMk he hθ1).comp he (contDiff_fst.mul contDiff_snd)) fun t y h6 h7 => by
        rw [hq0 t y (by rw [hZ']; exact ⟨h7, .inr (.inl h6)⟩) h7, zero_mul]
    have h6 := h2.mul_pathMean_smul_le q hq hq0
    have h7 := (hθF.smul_of_tsupport hq.contMDiff (subset_univ _)).isCompactPath.pathMean_add_le he
      (h2.isTestField.smul_of_tsupport hq.contMDiff (subset_univ _)).isCompactPath
    simp only [smul_smul] at h6 h7
    simp only [smul_add, smul_smul]
    refine (mul_le_mul_of_nonneg_left h7 hρ0.le).trans ?_
    rw [mul_add, add_mul]
    refine add_le_add (h5.trans ?_) (h6.trans ?_)
    · refine mul_le_mul (le_abs_self _) ?_ hx (abs_nonneg _)
      exact (le_mul_of_one_le_left hx (le_max_left _ _)).trans (le_add_of_nonneg_right hC)
    · exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_left (by positivity)) hC (abs_nonneg _)
  have h5 (t : ℝ) (y : Y) : pathHessian he u (-1) A φ (fun t y => (1 - θ t y) • U t y) t y =
      (1 - θ t y) • pathHessian he u (-1) A φ U t y -
        pathSymbol (-1) (pathGradient e θ t y) (U t y) := by
    have h6 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => U p.1 p.2) (t, y) := hU.1.mdifferentiableAt (by simp)
    have h7 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => θ p.1 p.2) (t, y) :=
      hθ.contMDiff.mdifferentiableAt (by simp)
    simp only [sub_smul, one_smul]
    rw [pathHessian_sub h6 (h7.smul h6), pathHessian_smul h7 h6, sub_add_eq_sub_sub]
  have h6 := H ρ A φ hρ3 (hA.mono (min_le_left _ _)) _ _ c _ hθU h4
  have h7 (t : ℝ) (y : Y) : (1 - θ t y) • pathHessian he u (-1) A φ U t y -
      pathSymbol (-1) (pathGradient e θ t y) (U t y) + ∑ i, c i • G i ρ t y +
        ((1 - θ t y) • F t y + q t y • pathSymbol (-1) (pathGradient e θ t y) (U t y)) =
      (1 - θ t y) • (pathHessian he u (-1) A φ U t y + ∑ i, c i • G i ρ t y + F t y) +
        ((1 - (1 - θ t y)) • ∑ i, c i • G i ρ t y +
          (q t y - 1) • pathSymbol (-1) (pathGradient e θ t y) (U t y)) := by
    rw [smul_add, smul_add, sub_sub_cancel, sub_smul 1 (θ t y) (∑ i, c i • G i ρ t y), one_smul,
      sub_smul (q t y) 1, one_smul]
    abel
  simp only [h5, Finset.univ_eq_empty, Finset.sum_empty, add_zero, h7] at h6
  have hS := isTestField_gradient hΩ hθ hU
  have hqS : pathMean e (fun t y => q t y • pathSymbol (-1) (pathGradient e θ t y) (U t y)) ≤
      pathMean e fun t y => ‖pathGradient e θ t y‖ • U t y := by
    refine (pathMean_le_mul he zero_le_one hS fun t y => ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (hq ▸ Real.smoothTransition.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hq ▸ Real.smoothTransition.le_one _) (norm_nonneg _)
    · simp only [one_mul, pathMean, norm_pathSymbol (.inr rfl), norm_smul, norm_norm]
  have hLU := hU.pathHessian (he := he) hu hu0 hA.contMDiff_form hA.contMDiff_spinor (-1)
  have hGc := hG.isTestField_sum hρ1 c
  have hR : IsTestField univ fun t y =>
      pathHessian he u (-1) A φ U t y + ∑ i, c i • G i ρ t y + F t y :=
    ⟨(hLU.1.add hGc.1).add hF.isTestField.1,
      ((hLU.isCompactPath.add hGc.isCompactPath).add hF.isTestField.isCompactPath).2, subset_univ _⟩
  have hθG := hGc.smul_of_tsupport (q := fun t y => 1 - (1 - θ t y))
    (contMDiff_const.sub hθ1.contMDiff) (subset_univ _)
  have hqS' := hS.smul_of_tsupport (q := fun t y => q t y - 1) hq1.contMDiff (subset_univ _)
  have h8 := ((hR.smul_of_tsupport (q := fun t y => 1 - θ t y) hθ1.contMDiff
    (subset_univ _)).isCompactPath.pathMean_add_le he
      (hθG.isCompactPath.add hqS'.isCompactPath)).trans
        (add_le_add_right (hθG.isCompactPath.pathMean_add_le he hqS'.isCompactPath) _)
  have h9 := hθF.isCompactPath.pathMean_add_le he h2.isTestField.isCompactPath
  have h10 := add_nonneg (pathMean_nonneg (e := e) fun t y => (1 - θ t y) • F t y)
    (pathMean_nonneg (e := e) fun t y =>
      q t y • pathSymbol (-1) (pathGradient e θ t y) (U t y))
  have h11 := add_le_add hFx h2.pathMean_le
  have h12 : |K'| * pathMean e (fun t y => (q t y - 1) •
      pathSymbol (-1) (pathGradient e θ t y) (U t y)) ≤
      γ' * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
    refine le_of_mul_le_mul_left ?_ hρ0
    have h13 := mul_le_mul_of_nonneg_left h3 (abs_nonneg K')
    have h14 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ').1 hρ5) hN
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = max 1 Q * x +
    (C₁ + 1) * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := ⟨_, rfl⟩
  have h13 : 3 * (γ' * T) ≤ γ * (x + pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hγγ (by linarith))
    have h14 : T ≤ (max 1 Q + C₁ + 1) *
        (x + pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
      have := mul_nonneg hC₁ hx
      have := mul_nonneg (by positivity : 0 ≤ max 1 Q) hN
      rw [hT]
      linarith
    linarith [mul_le_mul_of_nonneg_left h14 hγ'.le]
  have h14 := h6.trans (add_le_add (add_le_add (mul_le_mul (le_abs_self K') h8 (pathMean_nonneg _)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 3 * (K + 1)))) le_rfl)
  have h15 : 0 < 1 + 3 * (K + 1) / γ' := by positivity
  have h16 : 2 * |K'| * C₃ * (1 + 3 * (K + 1) / γ') ≤ ρ := hρ₁ ▸ hρ2
  have h17 : 0 ≤ 2 * |K'| * C₃ := by positivity
  have h18 := mul_le_mul_of_nonneg_left hqS (by positivity : 0 ≤ 3 * (K + 1))
  have h19 : pathMean e (fun t y => (1 - θ t y) • U t y) + ‖c‖ ≤
      |K'| * pathMean e (fun t y => (1 - θ t y) •
        (pathHessian he u (-1) A φ U t y + ∑ i, c i • G i ρ t y + F t y)) +
      |K'| * pathMean e (fun t y => (1 - (1 - θ t y)) • ∑ i, c i • G i ρ t y) +
      3 * (K + 1) * (pathMean e (fun t y => (1 - θ t y) • F t y) +
        pathMean e fun t y => q t y • pathSymbol (-1) (pathGradient e θ t y) (U t y)) + γ' * T := by
    rw [hT]
    linarith
  refine (add_le_of_small (s := 2 * |K'| * C₃ / ρ) (pathMean_nonneg _)
    (mul_nonneg (abs_nonneg _) (pathMean_nonneg _)) (by positivity) h10 (by rw [hT]; linarith)
      hγ'.le (by positivity) ((div_le_one hρ0).2 ?_) ?_ ?_ h19).trans ?_
  · linarith [le_mul_of_one_le_right h17 (by linarith [show 0 ≤ 3 * (K + 1) / γ' by positivity] :
      1 ≤ 1 + 3 * (K + 1) / γ')]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h16 hγ'.le)
    have h21 : γ' * (2 * |K'| * C₃ * (1 + 3 * (K + 1) / γ')) =
        γ' * (2 * |K'| * C₃) + 2 * |K'| * C₃ * (3 * (K + 1)) := by field_simp
    linarith [mul_nonneg hγ'.le h17]
  · refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' hρ0).2 ((h2' ρ hρ1).1 c))
      (abs_nonneg _)).trans_eq ?_
    field_simp
  · rw [mul_assoc 2]
    linarith

/-- **Variations off a region** are bounded by the formal adjoint there, and by the variation where
the cut-off function `θ` changes. This function is one in the region. It may change near an
invertible surface, and where the normal section is large. On the right there may be a further field
`F`, concentrated on the surface. The factors of these two terms depend only on the bound `K` for
the surface. -/
theorem StillSet.HasSurface.exists_pathMean_one_sub_smul_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      IsProfile κ f → (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
        (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
        IsPositiveMultiple Ω c σ₀ σ → N.IsContinued (interior N.carrier) v μ σ →
        ∀ {l' K : ℝ} {W : Set Y} {Z₁ Z₂ : Set (ℝ × Y)}, l ≤ l' →
          N.HasInverse χ v T k m m' b η S l' L r σ P B d foot W Z₁ Z₂ K →
        ∀ {w θ : ℝ → Y → ℝ} {Z₀ : Set (ℝ × Y)} {c₁ : ℝ}, HasBoundedDerivs e w →
          (∀ t y, 0 < w t y → (t, y) ∈ Ω) → HasBoundedDerivs e θ → 0 < c₁ →
          (∀ t y, pathGradient e θ t y ≠ 0 → 4 ≤ w t y ∨ (t, y) ∈ Ω ∧ c₁ ≤ ‖σ t y‖) →
          (∀ p : ℝ × Y, σ p.1 p.2 = 0 → pathGradient e θ p.1 p.2 ≠ 0 ∨ p ∈ Z₀ →
            p ∈ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ p.2 ∉ N.carrier ∧ ∀ j, χ j p.2 = 0) →
          ∀ (M γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 < γ → ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
            ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
            IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₀ ε M f σ P B a a' A φ →
            ∀ (U F : ℝ → Y → SpinorPair) (x : ℝ), IsTestField univ U →
              IsConcentratedField e σ Z₀ D ρ x F →
              pathMean e (fun t y => (1 - θ t y) • U t y) ≤
                K' * pathMean e (fun t y => (1 - θ t y) •
                  (pathHessian he u (-1) A φ U t y + F t y)) +
                3 * (K + 1) * (pathMean e (fun t y => (1 - θ t y) • F t y) +
                  pathMean e fun t y => ‖pathGradient e θ t y‖ • U t y) +
                γ * (x + pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_pathMean_one_sub_smul_add_le (Y := Y) hκ
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η} hχ h hf hν => ?_⟩
  obtain ⟨ε, l, hε, H⟩ := H hu0 hu hχ h hf hν
  refine ⟨ε, l, hε, fun L hL => ?_⟩
  obtain ⟨S₀, H⟩ := H L hL
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, H⟩ := H S hS
  refine ⟨r₀, hr₀, fun r c d σ P B foot R hr hr' hΩ hσ h0 hσN {l' K W Z₁ Z₂} hl' hK {w θ Z₀ c₁} hw
    hwΩ hθ hc₁ hθw hZ₀ M γ D hγ => ?_⟩
  have hc : HasCurveBound he u v κ f σ P B d foot (-1) (fun (_ : Fin 0) _ _ _ => 0)
      (fun (_ : Fin 0) _ _ _ => 0) Z₁ Z₂ K (1 / 4) := fun Ω' β q h1 h2 h3 h4 h5 h6 h7 h8 => by
    obtain ⟨C, ρ₀, h9⟩ := hK.isSolvable.hasCurveBound hΩ hf hκ hK.nonneg (by norm_num)
      (G := fun (_ : Fin 0) _ _ _ => 0) (H := fun (_ : Fin 0) _ _ _ => 0) Ω' β q h1 h2 h3 h4 h5 h6
        h7 h8
    refine ⟨C, ρ₀, fun ρ hρ V c hV => (h9 ρ hρ V c hV).trans ?_⟩
    have := pathMean_nonneg (e := e) V
    gcongr
    norm_num
  obtain ⟨K', δ, ρ₀, hδ, H⟩ := H r c d σ P B foot R hr hr' hΩ hσ h0 hσN hl' hK.toHasParts hK.nonneg
    (Z₃ := ∅) isConcentrated_of_isEmpty hc hw hwΩ hθ hc₁ hθw (fun p hp => hp.elim)
      (fun p hp h1 => hZ₀ p hp (by simpa using h1)) M γ D hγ
  refine ⟨K', δ, ρ₀, hδ, fun ρ A φ hρ hA U F x hU hF => ?_⟩
  simpa only [norm_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using
    H ρ A φ hρ hA U F 0 x hU hF

/-- **Variations off a region, and clocks**: the formal adjoint may be bordered by the modes of the
clocks with the weights `b i` and the one-forms `η i`, if the cut-off function `θ` is zero where the
clocks see the surface. -/
theorem StillSet.HasSurface.exists_pathMean_one_sub_smul_add_le_of_clocks {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      IsProfile κ f → (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
        (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
        IsPositiveMultiple Ω c σ₀ σ → N.IsContinued (interior N.carrier) v μ σ →
        ∀ {l' K : ℝ} {W : Set Y} {Z₁ Z₂ : Set (ℝ × Y)}, l ≤ l' →
          N.HasInverse χ v T k m m' b η S l' L r σ P B d foot W Z₁ Z₂ K →
          (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
            ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) →
        ∀ {w θ : ℝ → Y → ℝ} {Z₀ : Set (ℝ × Y)} {c₁ : ℝ}, HasBoundedDerivs e w →
          (∀ t y, 0 < w t y → (t, y) ∈ Ω) → HasBoundedDerivs e θ → 0 < c₁ →
          (∀ t y, pathGradient e θ t y ≠ 0 → 4 ≤ w t y ∨ (t, y) ∈ Ω ∧ c₁ ≤ ‖σ t y‖) →
          (∀ i t y, σ t y = 0 → clockNormal he u v σ (b i) (η i) t y ≠ 0 → θ t y = 0) →
          (∀ p : ℝ × Y, σ p.1 p.2 = 0 → pathGradient e θ p.1 p.2 ≠ 0 ∨ p ∈ Z₀ →
            p ∈ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ p.2 ∉ N.carrier ∧ ∀ j, χ j p.2 = 0) →
          ∀ (M γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 < γ → ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
            ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
            IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₀ ε M f σ P B a a' A φ →
            ∀ (U F : ℝ → Y → SpinorPair) (c : Fin n → ℝ) (x : ℝ), IsTestField univ U →
              IsConcentratedField e σ Z₀ D ρ x F →
              pathMean e (fun t y => (1 - θ t y) • U t y) + ‖c‖ ≤
                K' * pathMean e (fun t y => (1 - θ t y) • (pathHessian he u (-1) A φ U t y + ∑ i,
                  c i • unitMode he u v κ f σ d foot (clockNormal he u v σ (b i) (η i)) ρ t y +
                    F t y)) +
                3 * (2 * K + 1) * (pathMean e (fun t y => (1 - θ t y) • F t y) +
                  pathMean e fun t y => ‖pathGradient e θ t y‖ • U t y) +
                γ * (x + pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_pathMean_one_sub_smul_add_le (Y := Y) hκ
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η} hχ h hf hν => ?_⟩
  obtain ⟨ε, l, hε, H⟩ := H hu0 hu hχ h hf hν
  refine ⟨ε, l, hε, fun L hL => ?_⟩
  obtain ⟨S₀, H⟩ := H L hL
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, H⟩ := H S hS
  refine ⟨r₀, hr₀, fun r c d σ P B foot R hr hr' hΩ hσ h0 hσN {l' K W Z₁ Z₂} hl' hK hη {w θ Z₀ c₁}
    hw hwΩ hθ hc₁ hθw hθ0 hZ₀ M γ D hγ => ?_⟩
  obtain ⟨hG, -, hc, -⟩ := hK.isConcentrated_hasCurveBound hκ hf hΩ hσ hη
  refine H r c d σ P B foot R hr hr' hΩ hσ h0 hσN hl' hK.toHasParts (by linarith [hK.nonneg]) hG hc
    hw hwΩ hθ hc₁ hθw (fun p hp => hp.2.elim fun i hi => hθ0 i _ _ hp.1 hi) (fun p hp h1 => ?_) M γ
      D hγ
  rcases or_assoc.2 h1 with h1 | h1
  · exact hZ₀ p hp h1
  · obtain ⟨i, hi⟩ := h1.2
    obtain ⟨h2, h3⟩ := hK.mem_of_clockNormal_ne_zero p hp i hi
    exact ⟨h2.2, fun h4 => (hK.mem_simpleRegion p h2.1).2 (hK.carrier_subset h4), h3⟩

end SeibergWitten.VortexEnd
