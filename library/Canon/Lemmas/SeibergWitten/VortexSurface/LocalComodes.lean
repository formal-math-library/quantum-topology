/-
Products of variations near a part of a curve with the modes of the second type.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.ComodeProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff

/-!
# Products with the modes of the second type near the curve

The products of a variation with the modes of the second type see the linearised equations at the
variation only near the curve. We cut the variation off by a function that is one on the curve. The
rest has small products with the modes, since these are concentrated on the curve.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_smul_comode_le`: products far from
  the curve.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_local_comode_le`: **products near
  the curve.**
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Maps that keep the inner products of test fields are additive. -/
theorem map_add_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ι (fun t y => V t y + W t y) = ι V + ι W := by
  have h1 : IsTestField univ fun t y => V t y + W t y :=
    ⟨hV.1.add hW.1, hV.2.1.add hW.2.1, subset_univ _⟩
  have h2 {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      ⟪ι U, ι (fun t y => V t y + W t y) - (ι V + ι W)⟫ = 0 := by
    rw [inner_sub_right, inner_add_right, hι _ _ hU h1, hι _ _ hU hV, hι _ _ hU hW,
      ← integral_add (IsCompactPath.integrable_inner he ⟨hU.1.continuous, hU.2.1⟩
        ⟨hV.1.continuous, hV.2.1⟩) (IsCompactPath.integrable_inner he ⟨hU.1.continuous, hU.2.1⟩
        ⟨hW.1.continuous, hW.2.1⟩)]
    simp only [inner_add_right, sub_self]
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  nth_rw 1 [inner_sub_left, inner_add_left]
  rw [h2 h1, h2 hV, h2 hW, add_zero, sub_zero]

namespace WideCurve

variable [T2Space Y] [CompactSpace Y] {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

/-- Modes of the second type are small far from a part of the curve. -/
private theorem IsWide.exists_pathMean_smul_comode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {m : ℝ → Y → ℝ} (hm : HasBoundedDerivs e m) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ t y, X.σ t y = 0 → X.L' (t, y) (a (X.π (t, y))) ≠ 0 → m t y = 0) →
        IsTestField univ (X.comode he u κ₀ f ρ a) ∧
          pathMean e (fun t y => m t y • X.comode he u κ₀ f ρ a t y) ≤
            C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  have hS := hX.isCurveSetting_region
  obtain ⟨C, D, hC, h1⟩ := hS.exists_isConcentratedField (Z := {p | m p.1 p.2 = 0})
    hX.isTransverseSection hf hκ₀
  refine ⟨|D m| * C * √K, by positivity, fun ρ a hρ ha h0 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨w, hw, hwΩ, -, hwa, e1⟩ := hX.exists_comode_eq ha
  have h2 := h1 ρ w hρ hw hwΩ (fun t y h2 h3 => h0 t y h2 (by rwa [← hwa t y h2])) _ (.inr rfl)
  have h3 := h2.mul_pathMean_smul_le m hm fun t y h3 _ => h3
  rw [e1]
  refine ⟨h2.isTestField, ?_⟩
  have h4 := hX.isWideLift.curveIntegral_value_le (contDiff_of_isPlaneTest ha).continuous
    (hasCompactSupport_of_isPlaneTest ha) fun j => (ha j).tsupport_subset
  rw [hS.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by rw [hwa t y h0]] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀' hρ0, mul_assoc, mul_assoc,
    ← Real.sqrt_mul' K (integral_nonneg fun z => sq_nonneg _)]
  refine h3.trans ?_
  gcongr
  exact le_abs_self _

/-- **Products far from the curve**: a variation that vanishes on the curve has small products with
the modes of the second type. -/
theorem IsWide.exists_abs_inner_smul_comode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) {m : ℝ → Y → ℝ}
    (hm : HasBoundedDerivs e m) (h0 : ∀ t y (b : ℂ → EuclideanSpace ℂ (Fin g)), X.σ t y = 0 →
      X.L' (t, y) (cutStrip η τ b (X.π (t, y))) ≠ 0 → m t y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}, 1 ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ c x V, IsPlanePath c x → Continuous (cutStrip η τ c) → HasCompactSupport (cutStrip η τ c) →
        IsTestField univ V → ⟪ι V, N x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u κ₀ f ρ (cutStrip η τ c) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ V, IsTestField univ V → ∀ x,
        |⟪ι fun t y => m t y • V t y, N x⟫| ≤ C / ρ * ‖ι V‖ * ‖x‖ := by
  obtain ⟨C, hC, h1⟩ := hX.exists_pathMean_smul_comode_le hf hκ₀ hm
  refine ⟨C, hC, fun {ρ H _ _ ι N} hρ hι hN V hV x => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  refine dense_stripPath.induction (P := fun x => |⟪ι fun t y => m t y • V t y, N x⟫| ≤
    C / ρ * ‖ι V‖ * ‖x‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨c, hc, hx⟩
  have ha := isPlaneTest_cutStrip (a := c) hr (fun j => (hη j).1) (fun j => (hη j).2.2) hτ hτZ
    hc.contDiff hc.hasCompactSupport
  have ha0 := (contDiff_of_isPlaneTest ha).continuous
  have ha1 := hasCompactSupport_of_isPlaneTest ha
  obtain ⟨h2, h3⟩ := h1 ρ _ hρ ha fun t y => h0 t y c
  have h4 {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ fun t y => m t y • W t y :=
    hW.of_eq_zero (hm.contMDiff.smul hW.1) fun t y h => by rw [h, smul_zero]
  rw [hN c x _ hx ha0 ha1 (h4 hV)]
  simp only [real_inner_smul_left, ← real_inner_smul_right]
  rw [← hι _ _ hV (h4 h2)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_eq_pathMean_of_inner hι (h4 h2)]
  have h5 := Real.sqrt_le_sqrt (hx.integral_norm_cutStrip_sq_le (fun j => (hη j).2.1) (fun j s hs =>
    (hη j).2.2 s fun h1 => hs ⟨by linarith [(hX.hasBarriers.left j).1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.2, h1.2]⟩) hτ1 ha0 ha1)
  rw [Real.sqrt_sq (norm_nonneg x)] at h5
  calc _ ≤ ‖ι V‖ * (C / ρ * ‖x‖) := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

omit [T2Space Y] in
/-- The size of a variation that is cut off, and of the linearised equations at it. -/
private theorem norm_pathHessian_smul_le {B φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    {D : ℝ} (hD : ∀ t y, |θ t y| ≤ 1 ∧ ‖pathGradient e θ t y‖ ≤ D) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) :
    IsTestField univ (fun t y => θ t y • V t y) ∧ ‖ι fun t y => θ t y • V t y‖ ≤ ‖ι V‖ ∧
      ‖ι (pathHessian he u (-1) B φ fun t y => θ t y • V t y)‖ ≤
        ‖ι fun t y => θ t y • pathHessian he u (-1) B φ V t y‖ + |D| * ‖ι V‖ := by
  have h1 {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ fun t y => θ t y • W t y :=
    hW.of_eq_zero (hθ.smul hW.1) fun t y h => by rw [h, smul_zero]
  have h2 := (h1 hV).pathHessian (he := he) hu hu0 hB hφ (-1)
  have h3 := h1 (hV.pathHessian (he := he) hu hu0 hB hφ (-1))
  have h4 := h2.sub h3
  refine ⟨h1 hV, ?_, ?_⟩
  · rw [norm_eq_pathMean_of_inner hι hV, norm_eq_pathMean_of_inner hι (h1 hV),
      ← one_mul (pathMean e V)]
    refine pathMean_le_mul he zero_le_one hV fun t y => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hD t y).1 (norm_nonneg _)
  · have h5 := map_add_of_inner he hι h3 h4
    simp only [add_sub_cancel] at h5
    refine ((congrArg norm h5).trans_le (norm_add_le _ _)).trans ?_
    gcongr
    rw [norm_eq_pathMean_of_inner hι hV, norm_eq_pathMean_of_inner hι h4]
    refine pathMean_le_mul he (abs_nonneg D) hV fun t y => ?_
    rw [pathHessian_smul (hθ.mdifferentiableAt (x := (t, y)) (by simp))
      (hV.1.mdifferentiableAt (x := (t, y)) (by simp)), add_sub_cancel_left,
      norm_pathSymbol (.inr rfl)]
    exact mul_le_mul_of_nonneg_right ((hD t y).2.trans (le_abs_self D)) (norm_nonneg _)

/-- The sum of the two products. -/
private theorem add_le_mul {v L v₁ L₁ v₂ x y R C C' D D' ε ρ : ℝ} (hL : 0 ≤ L) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hD' : 0 ≤ D') (hD : D = 1 + D')
    (hε : 0 < ε) (hρ : 0 < ρ) (hρC : 9 / 4 * C' / ε ≤ ρ) (h1 : v₁ ≤ v) (h2 : L₁ ≤ L + D' * v)
    (h3 : v₂ ≤ v) (hy0 : 0 ≤ y) (hy : y ≤ 9 / 8 * x) :
    (v₁ + L₁) * (C * R + ε / (2 * D) * x) + C' / ρ * v₂ * y ≤
      (v + L) * (D * C * R + ε * x) := by
  have hD0 : 0 < D := hD ▸ by positivity
  have h4 : v₁ + L₁ ≤ D * (v + L) := by
    rw [hD]
    nlinarith [mul_nonneg hD' hL]
  have h5 : C' / ρ * v₂ * y ≤ (v + L) * (ε / 2 * x) := by
    rw [div_le_iff₀ hε] at hρC
    have h6 : C' / ρ ≤ 4 / 9 * ε := by
      rw [div_le_iff₀ hρ]
      linarith
    calc C' / ρ * v₂ * y ≤ C' / ρ * (v + L) * y := by gcongr; linarith
      _ ≤ 4 / 9 * ε * (v + L) * (9 / 8 * x) := by gcongr
      _ = _ := by ring
  have h7 : (v₁ + L₁) * (C * R + ε / (2 * D) * x) ≤ D * (v + L) * (C * R + ε / (2 * D) * x) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  refine (add_le_add h7 h5).trans_eq ?_
  field_simp
  ring

/-- **Products near the curve.** The function `m` is one on the part of the curve where `θ₀` is not
zero. Then the product of a variation that is zero off this part with the mode of `x`, up to the
rest in the layers, is bounded by the linearised equations at the variation where `m` is not zero,
and by the solution of the standard equation on the strip, up to a small multiple of `x`. -/
theorem IsWide.exists_abs_inner_local_comode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 < r) (hαβ : α < β) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0)
    (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) {M : ℝ}
    (hM : ∀ j z, ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ M)
    {b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hb1 : ∀ x, ‖b x‖ ≤ 1 / 8) (hb : ∀ z a, b (z.re, z.im) a = X.A z a - a) {m θ₀ : ℝ → Y → ℝ}
    (hm : HasBoundedDerivs e m) (hmI : ∀ t y, m t y ∈ Icc (0 : ℝ) 1) (hθ₀ : HasBoundedDerivs e θ₀)
    (h0 : ∀ t y (b : ℂ → EuclideanSpace ℂ (Fin g)), X.σ t y = 0 →
      X.L' (t, y) (cutStrip η τ b (X.π (t, y))) ≠ 0 → θ₀ t y ≠ 0 → m t y = 1) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {ρ : ℝ} {B φ : ℝ → Y → ℍ[ℝ]} {H : Type*}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H},
      ρ₀ ≤ ρ → X.IsNear he u κ₀ f δ ρ B φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ c x V, IsPlanePath c x → Continuous (cutStrip η τ c) → HasCompactSupport (cutStrip η τ c) →
        IsTestField univ V → ⟪ι V, N x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u κ₀ f ρ (cutStrip η τ c) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ θ : ℝ → Y → ℝ, (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) →
      (∀ t y, |θ t y| ≤ 1 ∧ ‖pathGradient e θ t y‖ ≤ k) → (∀ t y, θ t y ≠ 0 → θ₀ t y = 1) →
      ∀ V, IsTestField univ V → ∀ x,
        |⟪ι fun t y => θ t y • V t y, N (x + layerOperator α β b x)⟫| ≤
          (‖ι V‖ + ‖ι fun t y => (θ t y * m t y) • pathHessian he u (-1) B φ V t y‖) *
            (C * ‖timeGreen (intervalInverse α β) x‖ + ε * ‖x‖) := by
  obtain ⟨G, hG⟩ := hm.exists_norm_pathGradient_le
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + |k + G| := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ by positivity
  obtain ⟨C, δ, ρ₀, hC, hδ, h1⟩ := hX.exists_abs_inner_comode_le hr hαβ hf hκ₀ hη hη1 hτ hτ1 hτZ hM
    hb1 hb (ε := ε / (2 * D)) (by positivity)
  have hm' : HasBoundedDerivs e fun t y => θ₀ t y * (1 - m t y) := (hθ₀.prodMk he hm).comp he
    (Φ := fun p : ℝ × ℝ => p.1 * (1 - p.2)) (by fun_prop)
  obtain ⟨C', hC', h2⟩ := hX.exists_abs_inner_smul_comode_le hr hf hκ₀ hη hτ hτ1 hτZ hm'
    fun t y b h2 h3 => by
      by_cases h4 : θ₀ t y = 0
      · rw [h4, zero_mul]
      · rw [h0 t y b h2 h3 h4, sub_self, mul_zero]
  refine ⟨D * C, δ, max ρ₀ (max 1 (9 / 4 * C' / ε)), by positivity, hδ,
    fun {ρ B φ H _ _ _ ι N} hρ hB hι hN θ hθ hθ1 hθ0 V hV x => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ₀, hρ1, hρC⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hu := hX.isCurveSetting.contMDiff_field
  have hu0 := hX.isCurveSetting.field_ne_zero
  obtain ⟨i1, i2, -⟩ := norm_pathHessian_smul_le (he := he) (B := B) (φ := φ) hu hu0
    hB.contMDiff_form hB.contMDiff_spinor hι hθ hθ1 hV
  obtain ⟨j1, j2, j3⟩ := norm_pathHessian_smul_le (he := he) (B := B) (φ := φ) (D := k + G) hu hu0
    hB.contMDiff_form hB.contMDiff_spinor hι (θ := fun t y => θ t y * m t y)
    (hθ.mul hm.contMDiff) (fun t y => ⟨by
      rw [abs_mul, abs_of_nonneg (hmI t y).1]
      exact mul_le_one₀ (hθ1 t y).1 (hmI t y).1 (hmI t y).2, by
      rw [pathGradient_mul (hθ.mdifferentiableAt (x := (t, y)) (by simp))
        (hm.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)), add_comm]
      refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul, Real.norm_eq_abs]
      · rw [abs_of_nonneg (hmI t y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hmI t y).2).trans (hθ1 t y).2
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 t y).1).trans (hG t y)⟩) hV
  have h3 := h2 hρ1 hι hN _ i1 (x + layerOperator α β b x)
  have h4 := h1 hρ₀ hB hι hN _ j1 x
  have h5 : ι (fun t y => θ t y • V t y) = ι (fun t y => (θ t y * m t y) • V t y) +
      ι fun t y => (θ₀ t y * (1 - m t y)) • θ t y • V t y := by
    rw [← map_add_of_inner he hι j1 (i1.of_eq_zero (hm'.contMDiff.smul i1.1) fun t y h => by
      rw [h, smul_zero])]
    refine congrArg ι (funext₂ fun t y => ?_)
    rw [smul_smul, ← add_smul]
    congr 1
    by_cases h6 : θ t y = 0
    · simp [h6]
    · rw [hθ0 t y h6]
      ring
  have h6 : ‖x + layerOperator α β b x‖ ≤ 9 / 8 * ‖x‖ := by
    linarith [norm_add_le x (layerOperator α β b x),
      norm_layerOperator_le hαβ (by norm_num) hb1 x]
  rw [h5, inner_add_left]
  exact (abs_add_le _ _).trans ((add_le_add h4 h3).trans (add_le_mul (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hC hC' (abs_nonneg _) hD hε hρ0 hρC j2 j3 i2 (norm_nonneg _)
      h6))

end WideCurve

end SeibergWitten.VortexSurface
