/-
Variations near a holomorphic curve beside modes and further terms.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.WideSize
import Canon.Lemmas.SeibergWitten.VortexSurface.WideStart

/-!
# Terms beside the linearised equations of a curve

Near a holomorphic curve with a wide strip the linearised Seiberg-Witten equations are bounded
below. This is so also beside the mode of a function on the strip and a term that is concentrated
on the curve. The size of variations near the part of the curve over the handles is seen by the
modes of the second type.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_le_mode_add`: variations beside a
  mode and a further term.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_smul_mode_le`: modes away from the
  part of the curve that belongs to a function.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_smul_le_adjoint`: the size of
  variations near this part.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_coupled_terms`: the same for vectors of a
  Hilbert space, as the coupled equations of finitely many curves use it.
-/

open ContinuousLinearMap FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)} {θ : ℝ → Y → ℝ}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair} {E : Fin g → Set ℂ}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- **Variations beside modes and further terms.** The term `T` is concentrated on the curve, and
`θ` is zero off the part `Z₀` of the curve. -/
theorem IsWide.exists_pathMean_le_mode_add (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start)
    (hθ : HasBoundedDerivs e θ) (hθ1 : ∀ t y, θ t y ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ t y, X.σ t y = 0 → θ t y ≠ 0 → (t, y) ∈ Z₀) (D : (ℝ → Y → ℝ) → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V T : ℝ → Y → SpinorPair) (v : Fin n → ℝ)
      (a : ℂ → EuclideanSpace ℂ (Fin g)) (k s : ℝ), ρ₀ ≤ ρ → Start δ ρ B φ → IsTestField univ V →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j z, z.re ∉ Ioo (q j false) (q j true) → a z j = 0) → 0 ≤ k →
      IsConcentratedField e X.σ univ D ρ s T →
        pathMean e V ≤ C * pathMean e (fun t y =>
            borderedHessian he u B φ (fun i => G i ρ) V v t y +
              (k • X.mode he u κ₀ f ρ a t y + θ t y • T t y)) +
          |K₁| * pathMean e (fun t y => k • X.mode he u κ₀ f ρ a t y + θ t y • T t y) +
            ε * (k * √(∫ z, ‖a z‖ ^ 2) + s) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, D', hC, h1⟩ := hX.isCurveSetting_region.exists_isConcentratedField (Z := Z₀)
    hX.isTransverseSection hf hκ₀
  have hC' : 0 < C * √|K'| + 1 := by positivity
  obtain ⟨K₂, δ, ρ₀, hδ, h2⟩ := hS.exists_pathMean_le (ε / (C * √|K'| + 1))
    (fun χ => |D' χ| + |D fun t y => χ t y * θ t y|) (by positivity)
  refine ⟨|K₂|, δ, max ρ₀ 1, abs_nonneg _, hδ, fun ρ B φ V T v a k s hρ hB hV ha ha0 hk hT => ?_⟩
  obtain ⟨hρ0, hρ1⟩ := max_le_iff.1 hρ
  obtain ⟨η, hη, hηΩ, -, hηa, h3⟩ := hX.exists_mode_eq ha
  have hM := h1 ρ η hρ1 hη hηΩ (fun t y h4 h5 => by_contra fun h6 => h5 ((hηa t y h4).trans
    (hS.apply_eq_zero h4 h6 fun j h7 => h7.elim (fun h8 => image_eq_zero_of_notMem_tsupport
      (f := fun z => a z j) fun h9 => ((ha j).tsupport_subset h9).1 h8) (ha0 j _)))) _ (.inl rfl)
  rw [← h3 κ₀ f ρ] at hM
  set m := X.mode he u κ₀ f ρ a
  set J := √(curveIntegral e X.σ X.foot fun t y => ‖η t y‖ ^ 2)
  have h4 : J ≤ √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
    rw [← Real.sqrt_mul (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ((hL.curveIntegral_le η hη.1.continuous a ha (.inl hηa)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hs : 0 ≤ s := (pathMean_nonneg _).trans hT.pathMean_le
  have hρ2 : 0 ≤ ρ := zero_le_one.trans hρ1
  have i1 : IsTestField univ fun t y => k • m t y := hM.isTestField.smul k
  have i2 {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ) {U : ℝ → Y → SpinorPair}
      (hU : IsTestField univ U) : IsTestField univ fun t y => χ t y • U t y :=
    hU.of_eq_zero (hχ.contMDiff.smul hU.1) fun t y h5 => by rw [h5, smul_zero]
  have i3 := i2 hθ hT.isTestField
  have hF : IsConcentratedField e X.σ Z₀ (fun χ => |D' χ| + |D fun t y => χ t y * θ t y|) ρ
      (k * (C * J) + s) fun t y => k • m t y + θ t y • T t y := by
    refine ⟨⟨i1.1.add i3.1, i1.2.1.add i3.2.1, subset_univ _⟩, ?_, fun χ hχ hχ0 => ?_⟩
    · refine (i1.isCompactPath.pathMean_add_le he i3.isCompactPath).trans (add_le_add ?_ ?_)
      · rw [pathMean_const_smul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left hM.pathMean_le hk
      · refine (hT.isTestField.isCompactPath.pathMean_le_mul he zero_le_one fun t y => ?_).trans
          ((one_mul _).trans_le hT.pathMean_le)
        rw [norm_smul, Real.norm_of_nonneg (hθ1 t y).1]
        exact mul_le_mul_of_nonneg_right (hθ1 t y).2 (norm_nonneg _)
    · have k1 := (i2 hχ i1).isCompactPath.pathMean_add_le he (i2 hχ i3).isCompactPath
      have k2 : pathMean e (fun t y => χ t y • k • m t y) =
          k * pathMean e fun t y => χ t y • m t y := by
        rw [← abs_of_nonneg hk, ← pathMean_const_smul, abs_of_nonneg hk]
        simp only [smul_comm k]
      have k3 := hM.mul_pathMean_smul_le χ hχ hχ0
      have k4 := hT.mul_pathMean_smul_le (fun t y => χ t y * θ t y)
        (hχ.bilin he hθ (ContinuousLinearMap.mul ℝ ℝ)) fun t y _ h5 => by
          by_cases h6 : θ t y = 0
          · rw [h6, mul_zero]
          · rw [hχ0 t y (hθ0 t y h5 h6) h5, zero_mul]
      have k5 := mul_le_mul_of_nonneg_right (le_abs_self (D' χ)) (mul_nonneg hC hJ)
      have k6 := mul_le_mul_of_nonneg_right (le_abs_self (D fun t y => χ t y * θ t y)) hs
      have k7 := mul_le_mul_of_nonneg_left (k3.trans k5) hk
      have k8 := mul_le_mul_of_nonneg_left k1 hρ2
      simp only [smul_add, mul_smul] at k8 k4 ⊢
      rw [k2] at k8
      have k9 : 0 ≤ |D fun t y => χ t y * θ t y| * (k * (C * J)) := by positivity
      have k10 : 0 ≤ |D' χ| * s := by positivity
      linarith
  have h5 := h2 ρ B φ hρ0 hB V _ v _ hV hF
  have h6 : ε / (C * √|K'| + 1) * (k * (C * J) + s) ≤ ε * (k * √(∫ z, ‖a z‖ ^ 2) + s) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC) hk
    have k2 : 0 ≤ k * √(∫ z, ‖a z‖ ^ 2) := by positivity
    have k3 : 0 ≤ C * √|K'| * s := by positivity
    linarith
  have h7 := mul_le_mul_of_nonneg_right (le_abs_self K₂) (pathMean_nonneg (e := e) fun t y =>
    borderedHessian he u B φ (fun i => G i ρ) V v t y + (k • m t y + θ t y • T t y))
  have h8 := mul_le_mul_of_nonneg_right (le_abs_self K₁)
    (pathMean_nonneg (e := e) fun t y => k • m t y + θ t y • T t y)
  linarith [norm_nonneg v]

/-- **Modes of functions that do not belong to the part of the curve** where `θ` is not zero are
small there. -/
theorem IsWide.exists_pathMean_smul_mode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hθ : X.IsInner he u K₁ E θ) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) → (∀ j, ∀ z ∈ E j, a z j = 0) →
        pathMean e (fun t y => θ t y • X.mode he u κ₀ f ρ a t y) ≤
          C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨C, D, hC, h1⟩ := hX.isCurveSetting_region.exists_isConcentratedField
    (Z := {p | θ p.1 p.2 = 0}) hX.isTransverseSection hf hκ₀
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  refine ⟨|D θ| * (C * √|K'|), by positivity, fun ρ a hρ ha h0 => ?_⟩
  obtain ⟨η, hη, hηΩ, -, hηa, h2⟩ := hX.exists_mode_eq ha
  rw [h2]
  have h3 := (h1 ρ η hρ hη hηΩ (fun t y h4 h5 => by_contra fun h6 => h5 ((hηa t y h4).trans
    (hθ.apply_eq_zero h4 h6 fun j h7 h8 => h7 (h0 j _ h8)))) _ (.inl rfl)).mul_pathMean_smul_le θ
      hθ.hasBoundedDerivs fun t y h4 _ => h4
  have h4 : √(curveIntegral e X.σ X.foot fun t y => ‖η t y‖ ^ 2) ≤
      √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
    rw [← Real.sqrt_mul (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ((hL.curveIntegral_le η hη.1.continuous a ha (.inl hηa)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (one_pos.trans_le hρ), mul_comm]
  refine h3.trans ((mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h4 hC)
    (by positivity) (abs_nonneg _)).trans_eq ?_)
  ring

/-- **The size of variations near a part of the curve** is seen by the modes of the second type of
functions on the strip, as a bounded operator. -/
theorem IsWide.exists_pathMean_smul_le_adjoint (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hK₁ : 0 ≤ K₁)
    (hθ : X.IsInner he u K₁ E θ) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z)
    (hE : ∀ j, ∀ z ∈ E j, η j z.re * τ z = 1) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ {ρ : ℝ} {B φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → H}
      {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}, ρ₀ ≤ ρ → X.IsNear he u κ₀ f 1 ρ B φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest α β a → IsPlanePath a x →
        N x = ι (X.comode he u κ₀ f ρ (cutStrip η τ a))) →
      ∀ {V : ℝ → Y → SpinorPair}, IsTestField univ V →
        pathMean e (fun t y => θ t y • V t y) ≤ √K₁ * ‖adjoint N (ι V)‖ +
          C / ρ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) := by
  obtain ⟨C, ρ₁, h1⟩ := hX.exists_pathMean_smul_le hf hκ₀ hK₁ hθ
  obtain ⟨C', ρ₂, hC', h2⟩ := hX.exists_modeMaps hr hf hκ₀ hη hτ hτ1 hτZ
  obtain ⟨ρ₃, h3⟩ := hX.exists_pathMean_comode_le hf hκ₀
  refine ⟨|C|, max (max ρ₁ ρ₂) (max ρ₃ 1), abs_nonneg _,
    fun {ρ B φ H _ _ _ ι N} hρ hB hι hN V hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hρ
  obtain ⟨F₀, F, hF₀, hF', hF⟩ := h2 r2 hι
  obtain ⟨c, hc, hcc, hcE, hcK, h4⟩ := h1 ρ B φ V r1 hB hV
  have e1 : cutStrip η τ c = c := by
    ext z j
    change (η j z.re * τ z) • c z j = c z j
    by_cases h5 : c z j = 0
    · rw [h5, smul_zero]
    · rw [hE j z (hcE j z h5), one_smul]
  have e2 (z : ℂ) (hz : z.re ∉ Icc α β) : c z = 0 := PiLp.ext fun j => by
    by_contra h5
    refine left_ne_zero_of_mul_eq_one (hE j z (hcE j z h5)) ((hη j).2.2 _ fun h6 => hz ?_)
    exact ⟨by linarith [h6.1, (hX.hasBarriers.left j).1],
      by linarith [h6.2, (hX.hasBarriers.right j).2.2.2]⟩
  obtain ⟨x, hx⟩ := exists_isPlanePath (α := α) (β := β) hc hcc
  have e3 : ⟪ι V, F x⟫ = ⟪ι V, N x⟫ := by
    refine dense_stripPath.induction (P := fun x => ⟪ι V, F x⟫ = ⟪ι V, N x⟫) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) x
    rintro x ⟨a, ha, hx⟩
    have k1 := isPlaneTest_cutStrip (a := a) hr (fun j => (hη j).1) (fun j => (hη j).2.2) hτ hτZ
      ha.contDiff ha.hasCompactSupport
    have k2 := continuous_of_isPlaneTest k1
    rw [hF a x V hx k2.1 k2.2 hV, hN a x ha hx, hι V _ hV (h3 ρ _ r3 k1).1]
  have e4 : ‖x‖ ≤ √K₁ := by
    rw [← Real.sqrt_sq (norm_nonneg x), hx.norm_sq_eq_integral hc e2]
    exact Real.sqrt_le_sqrt hcK
  have e5 := hF c x V hx (e1.symm ▸ hc) (e1.symm ▸ hcc) hV
  rw [e1, e3, ← adjoint_inner_left] at e5
  rw [← e5] at h4
  refine h4.trans (add_le_add ((real_inner_le_norm _ _).trans ?_) ?_)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right e4 (norm_nonneg _)
  · have k1 : C / ρ ≤ |C| / ρ := by gcongr; exact le_abs_self C
    exact mul_le_mul_of_nonneg_right k1 (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The modes are linear in the functions on the strip. -/
private theorem mode_sub (κ₀ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (a b : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ)
    (y : Y) : X.mode he u κ₀ f ρ (fun z => a z - b z) t y =
      X.mode he u κ₀ f ρ a t y - X.mode he u κ₀ f ρ b t y := by
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ t y
  simp only [mode, (hT _).1, spread, map_sub, smul_sub]

omit [T2Space Y] in
/-- Maps of test fields that keep the products are linear. -/
private theorem apply_add_smul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → H} (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) (c : ℝ) :
    ι (fun t y => V t y + c • W t y) = ι V + c • ι W := by
  have h1 {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      MemLp (fun p : ℝ × Y => V p.1 p.2) 2 (volume.prod (frameVolume e)) :=
    hV.isCompactPath.memLp he 2
  obtain ⟨J, -, hJ⟩ := exists_fieldOperator he hι
  have h2 : IsTestField univ fun t y => V t y + c • W t y :=
    ⟨hV.1.add (hW.smul c).1, hV.2.1.add (hW.smul c).2.1, subset_univ _⟩
  rw [← (hJ _ _ h2).1 (h1 h2).coeFn_toLp, ← (hJ _ _ hV).1 (h1 hV).coeFn_toLp,
    ← (hJ _ _ hW).1 (h1 hW).coeFn_toLp, ← map_smul, ← map_add]
  exact congrArg J rfl

/-- The norm in mean square of functions on the strip that are bounded by another one. -/
private theorem sqrt_integral_le {a b : ℂ → EuclideanSpace ℂ (Fin g)}
    {x : SquarePaths (IntervalFunctions g α β)} (hx : IsPlanePath a x) (ha : Continuous a)
    (hac : HasCompactSupport a) (hb : ∀ z : ℂ, z.re ∉ Icc α β → b z = 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, ‖b z‖ ≤ c * ‖a z‖) : √(∫ z, ‖b z‖ ^ 2) ≤ c * ‖x‖ := by
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 := hx.inner_eq hx ha.aestronglyMeasurable ha.aestronglyMeasurable
  simp only [real_inner_self_eq_norm_sq] at h1
  rw [mul_pow, h1, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {z : ℂ | z.re ∈ Icc α β}) fun z hz => by simp [hb z hz]]
  refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    (((ha.norm.pow 2).integrable_of_hasCompactSupport
      (hac.mono fun z hz h0 => hz (by simp [h0]))).restrict.const_mul _) (.of_forall fun z => ?_)
  exact (pow_le_pow_left₀ (norm_nonneg _) (h z) 2).trans_eq (mul_pow _ _ _)

/-- **The terms of the coupled equations of one curve.** Here `θ` is zero off the part of the curve
that belongs to functions with components in the sets `E j`, where the cut-off functions are one. -/
theorem IsWide.exists_coupled_terms (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hθ : X.IsInner he u K₁ E θ)
    {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {p₁ : Fin g → Bool → ℝ} (hη : IsEdgeCutoff p₁ q η)
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z)
    (hE : ∀ j, ∀ z ∈ E j, η j z.re * τ z = 1) (hS : X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start)
    (hθ0 : ∀ t y, X.σ t y = 0 → θ t y ≠ 0 → (t, y) ∈ Z₀) (D : (ℝ → Y → ℝ) → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ {ρ : ℝ} {B φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → H}
      {N N' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}, ρ₀ ≤ ρ → Start δ ρ B φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest α β a → IsPlanePath a x →
        N x = ι (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
        N' x = ι (X.comode he u κ₀ f ρ (cutStrip η τ a))) →
      ∀ {V T : ℝ → Y → SpinorPair} {v : Fin n → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)}
        {x : SquarePaths (IntervalFunctions g α β)} {k s : ℝ}, IsTestField univ V →
        IsStripTest α β a → IsPlanePath a x → 0 ≤ k → IsConcentratedField e X.σ univ D ρ s T →
          let L := ι (borderedHessian he u B φ (fun i => G i ρ) V v)
          let R := ι fun t y => θ t y • T t y
          pathMean e (fun t y => θ t y • V t y) ≤
            √K₁ * ‖adjoint N' (ι V)‖ + ε * (‖ι V‖ + ‖L‖) ∧
          ‖R‖ = pathMean e (fun t y => θ t y • T t y) ∧
          (∀ a₂ : ℂ → EuclideanSpace ℂ (Fin g),
            (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a₂ z j) → (∀ z, ‖a₂ z‖ ≤ ‖a z‖) →
            (∀ j z, η j z.re * τ z = 1 → a₂ z j = a z j) →
              |⟪R, ι (X.mode he u κ₀ f ρ a₂)⟫ - ⟪R, N x⟫| ≤ ε * (s * ‖x‖)) ∧
          ‖ι V‖ ≤ C * ‖L + k • N x + R‖ + |K₂| * (k * ‖N x‖ + ‖R‖) + ε * (k * ‖x‖ + s) := by
  obtain ⟨C₁, δ₁, ρ₁, hC₁, hδ₁, h1⟩ := hX.exists_pathMean_pathHessian_le hS
  have hη' (j : Fin g) : ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0 :=
    ⟨hη.contDiff j, hη.mem_Icc j, fun s hs => hη.eq_zero fun h1 => hs
      ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
        by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩⟩
  obtain ⟨C₂, ρ₂, hC₂, h2⟩ := hX.exists_pathMean_smul_le_adjoint hr hf hκ₀ hK₁ hθ hη' hτ hτ1 hτZ hE
  obtain ⟨C₃, hC₃, h3⟩ := hX.exists_pathMean_smul_mode_le hf hκ₀ hθ
  obtain ⟨C₄, δ₄, ρ₄, hC₄, hδ₄, h4⟩ := hX.exists_pathMean_le_mode_add hf hκ₀ hS
    hθ.hasBoundedDerivs hθ.mem_Icc hθ0 D hε
  obtain ⟨C₅, hC₅, h5⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨C₄, min (min δ₁ δ₄) 1, max (max ρ₁ ρ₂) (max (max ρ₄ 1) ((C₂ * (1 + C₁) + 2 * C₃) / ε)),
    hC₄, by positivity, ?_⟩
  intro ρ B φ H _ _ _ ι N N' hρ hB hι hN V T v a x k s hV ha hx hk hT L R
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r1, r2⟩, ⟨r4, r5⟩, r6⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le r5
  rw [div_le_iff₀ hε] at r6
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : ‖ι W‖ = pathMean e W := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (ι W)), ← real_inner_self_eq_norm_sq, hι W W hW hW]
    simp only [real_inner_self_eq_norm_sq]
  obtain ⟨i1, i2, i3, i4⟩ := h1 ρ B φ V v r1
    (hS.mono hB ((min_le_left _ _).trans (min_le_left _ _))) hV
  have hθU {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      IsTestField univ fun t y => θ t y • U t y :=
    hU.of_eq_zero (hθ.hasBoundedDerivs.contMDiff.smul hU.1) fun t y h => by rw [h, smul_zero]
  have hc := isPlaneTest_cutStrip (a := a) hr (fun j => (hη' j).1) (fun j => (hη' j).2.2) hτ hτZ
    ha.contDiff ha.hasCompactSupport
  have hs : 0 ≤ s := (pathMean_nonneg _).trans hT.pathMean_le
  have hac := ha.contDiff.continuous
  have hstrip {b : ℂ → EuclideanSpace ℂ (Fin g)}
      (hb : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => b z j) (z : ℂ)
      (hz : z.re ∉ Icc α β) : b z = 0 := PiLp.ext fun j => by
    by_contra h6
    have h7 := ((hb j).tsupport_subset (subset_tsupport (fun z => b z j) h6)).2
    exact hz ⟨by linarith [h7.1, (hX.hasBarriers.left j).1],
      by linarith [h7.2, (hX.hasBarriers.right j).2.2.2]⟩
  refine ⟨?_, hpm (hθU hT.isTestField), fun a₂ ha₂ hle heq => ?_, ?_⟩
  · -- the size of the variation
    refine (h2 r2 (hS.isNear (hS.mono hB (min_le_right _ _))) hι (fun a x ha hx => (hN a x ha hx).2)
      hV).trans (add_le_add_right ?_ _)
    rw [← hpm hV]
    rw [← hpm i2] at i4
    have k1 : C₂ / ρ * (1 + C₁) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
      linarith
    calc C₂ / ρ * (‖ι V‖ + pathMean e (pathHessian he u (-1) B φ V))
        ≤ C₂ / ρ * ((1 + C₁) * (‖ι V‖ + ‖L‖)) := by
          gcongr
          have := mul_nonneg hC₁ (norm_nonneg (ι V))
          linarith [norm_nonneg L]
      _ = C₂ / ρ * (1 + C₁) * (‖ι V‖ + ‖L‖) := by ring
      _ ≤ ε * (‖ι V‖ + ‖L‖) := by gcongr
  · -- modes away from the further term
    have hb (j : Fin g) : IsPlaneTest (stripPart r X.Z q' j)
        fun z => a₂ z j - cutStrip η τ a z j :=
      ⟨(ha₂ j).contDiff.sub (hc j).contDiff, (ha₂ j).hasCompactSupport.sub (hc j).hasCompactSupport,
        (tsupport_sub _ _).trans (union_subset (ha₂ j).tsupport_subset (hc j).tsupport_subset)⟩
    have k1 := h3 ρ (fun z => a₂ z - cutStrip η τ a z) r5 hb fun j z hz => by
      have k2 := hE j z hz
      change a₂ z j - (η j z.re * τ z) • a z j = 0
      rw [heq j z k2, k2, one_smul, sub_self]
    have k2 : √(∫ z, ‖a₂ z - cutStrip η τ a z‖ ^ 2) ≤ 2 * ‖x‖ :=
      sqrt_integral_le hx hac ha.hasCompactSupport (hstrip hb) two_pos.le fun z => by
        have k3 := norm_cutStrip_le (fun j => (hη' j).2.1) hτ1 a z
        exact (norm_sub_le _ _).trans (by linarith [hle z])
    have hm₂ := (h5 ρ _ _ r5 ha₂ ha₂).1
    have hm := (h5 ρ _ _ r5 hc hc).1
    have hmb := (h5 ρ (fun z => a₂ z - cutStrip η τ a z) _ r5 hb hc).1
    rw [(hN a x ha hx).1, hι _ _ (hθU hT.isTestField) hm₂, hι _ _ (hθU hT.isTestField) hm,
      ← integral_sub ((hθU hT.isTestField).isCompactPath.integrable_inner he hm₂.isCompactPath)
        ((hθU hT.isTestField).isCompactPath.integrable_inner he hm.isCompactPath)]
    have k3 : (∫ p : ℝ × Y, (⟪θ p.1 p.2 • T p.1 p.2, X.mode he u κ₀ f ρ a₂ p.1 p.2⟫ -
        ⟪θ p.1 p.2 • T p.1 p.2, X.mode he u κ₀ f ρ (cutStrip η τ a) p.1 p.2⟫)
          ∂(volume.prod (frameVolume e))) = ∫ p : ℝ × Y, ⟪T p.1 p.2, θ p.1 p.2 •
            X.mode he u κ₀ f ρ (fun z => a₂ z - cutStrip η τ a z) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [mode_sub, real_inner_smul_left, real_inner_smul_right, inner_sub_right]
      ring
    rw [k3]
    refine (hT.isTestField.isCompactPath.abs_integral_inner_le he (hθU hmb).isCompactPath).trans ?_
    have k4 : C₃ / ρ * 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
      have := mul_nonneg hC₂ (add_nonneg zero_le_one hC₁)
      linarith
    calc _ ≤ s * (C₃ / ρ * (2 * ‖x‖)) := mul_le_mul hT.pathMean_le (k1.trans (by gcongr))
          (pathMean_nonneg _) hs
      _ = C₃ / ρ * 2 * (s * ‖x‖) := by ring
      _ ≤ ε * (s * ‖x‖) := by gcongr
  · -- the first equation
    have hm := (h5 ρ _ _ r5 hc hc).1
    have k1 := h4 ρ B φ V T v (cutStrip η τ a) k s r4
      (hS.mono hB ((min_le_left _ _).trans (min_le_right _ _))) hV hc (fun j z hz => by
        simp [cutStrip, hη.eq_zero hz]) hk hT
    have hkm : IsTestField univ fun t y =>
        θ t y • T t y + k • X.mode he u κ₀ f ρ (cutStrip η τ a) t y :=
      ⟨(hθU hT.isTestField).1.add (hm.smul k).1, (hθU hT.isTestField).2.1.add (hm.smul k).2.1,
        subset_univ _⟩
    have hLF : IsTestField univ fun t y => borderedHessian he u B φ (fun i => G i ρ) V v t y +
        (1 : ℝ) • (θ t y • T t y + k • X.mode he u κ₀ f ρ (cutStrip η τ a) t y) :=
      ⟨i2.1.add (hkm.smul 1).1, i2.2.1.add (hkm.smul 1).2.1, subset_univ _⟩
    have k2 := apply_add_smul he hι (hθU hT.isTestField) hm k
    have k3 := apply_add_smul he hι i2 hkm 1
    rw [← (hN a x ha hx).1] at k2
    rw [k2, one_smul] at k3
    have k4 := hpm hkm
    have k5 := hpm hLF
    rw [k2] at k4
    rw [k3] at k5
    simp only [one_smul, add_comm (θ _ _ • T _ _)] at k4 k5
    have k6 : √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ 1 * ‖x‖ :=
      sqrt_integral_le hx hac ha.hasCompactSupport (hstrip hc) zero_le_one fun z =>
        (norm_cutStrip_le (fun j => (hη' j).2.1) hτ1 a z).trans_eq (one_mul _).symm
    rw [← k4, ← k5, ← hpm hV] at k1
    refine k1.trans (add_le_add (add_le_add (le_of_eq ?_) ?_) ?_)
    · rw [add_comm (ι _) (k • N x), ← add_assoc]
    · gcongr
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hk, add_comm]
    · rw [one_mul] at k6
      gcongr

end SeibergWitten.VortexSurface.WideCurve
