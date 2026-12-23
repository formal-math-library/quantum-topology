/-
Solutions of the Seiberg-Witten equations near an approximate solution are unique, for perturbations
that change in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.MovingUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.StartGauge

/-!
# Uniqueness of solutions for moving perturbations

Near an approximate solution of the Seiberg-Witten equations on the product of the line with a
closed three-manifold there is at most one solution with given times of its clocks, up to gauge. The
perturbation may change in time. The distance is measured in the supremum norm, in comparison with
the size of the perturbation.

## Main result

* `SeibergWitten.VortexSurface.exists_gaugeField_eq_of_isNearWithin`
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Solutions near a start** have small variations in a nearly orthogonal gauge. -/
private theorem exists_isGaugeVariation (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
      {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, pathError he u w A' φ' t y = 0 ∧ ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) → ∀ η : ℝ, 0 < η →
      ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), IsGaugeVariation he u A φ A' φ' θ V ∧
        (∀ t y, ‖V t y‖ ≤ ρ ∧ ‖V t y‖ ≤ δ * localScale w (ρ ^ 2) t y ∧
          |(pathHessian he u 1 A φ V t y).fst.re| ≤ η) ∧
        √(∫ p in Icc (-K) K ×ˢ univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤ δ := by
  obtain ⟨δ₂, hδ₂, H1⟩ := exists_sqrt_setIntegral_le_of_hasSmallMeans (he := he) hu hu0 K hδ
  set c := 3 * K ^ 2 + 1 with hc
  have hc0 : 0 < c := by positivity
  have hδ₃ : 0 < min (min δ δ₂) (1 / c) := by positivity
  obtain ⟨ε, hε, H2⟩ := exists_isGaugeVariation_of_isMovingStart (he := he) hu hu0 K hδ₃
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, H1⟩ := H1 (2 * τ) (by linarith)
  obtain ⟨ρ₂, H2⟩ := H2 τ hτ hτ1
  obtain ⟨ρ₃, H3⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop 2)
  refine ⟨max (max 1 ρ₁) (max ρ₂ ρ₃), fun ρ v m w χ k W A φ A' φ' hρ h hA' hφ' hd η hη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA := h.contMDiff_form
  have hφ := h.contMDiff_spinor
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = localScale w (ρ ^ 2) := ⟨_, rfl⟩
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := hΛ ▸ localScale_pos (by positivity)
  set v₀ := √((frameVolume e).real univ) with hv₀
  have hv0 : 0 ≤ v₀ := Real.sqrt_nonneg _
  have hη' : 0 < min η (ρ ^ (τ - 1) / (v₀ + 1)) := by positivity
  have hηv : min η (ρ ^ (τ - 1) / (v₀ + 1)) * v₀ ≤ ρ ^ (τ - 1) :=
    (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hv0
      (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨θ, V, hX, h1⟩ := H2 ρ v m w χ W A φ A' φ' hρ₂ h hA' hφ' (fun t y => ⟨by
    rw [(hd t y).1, norm_zero]
    exact mul_nonneg hε.le (sq_nonneg _), (hd t y).2⟩) _ hη'
  rw [← hΛ] at h1 ⊢
  have h2 (t : ℝ) (y : Y) {δ' : ℝ} (h : min (min δ δ₂) (1 / c) ≤ δ') : ‖V t y‖ ≤ δ' * Λ t y :=
    (h1 t y).1.trans (mul_le_mul_of_nonneg_right h (hΛ0 t y).le)
  have h3 (t : ℝ) (y : Y) : ‖V t y‖ ≤ ρ := by
    refine (h2 t y (min_le_right _ _)).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ hc0, mul_comm ρ]
    exact hΛ ▸ localScale_le_mul hρ1 (h.norm_perturbation_le t y)
  refine ⟨θ, V, hX, fun t y => ⟨h3 t y, h2 t y ((min_le_left _ _).trans (min_le_left _ _)),
    (h1 t y).2.trans (min_le_left _ _)⟩, H1 ρ ρ Λ A φ V hρ₁ le_rfl hA hφ hX.contMDiff_variation
      (hΛ ▸ h.hasSmallMeans) (fun t y => ⟨h2 t y ((min_le_left _ _).trans (min_le_right _ _)),
        (h3 t y).trans (le_self_pow₀ hρ1 two_ne_zero)⟩) fun s _ => ?_⟩
  have h4 := hX.windowMean_le hu hu0 (s := s) (by
    rintro Z (rfl | rfl | rfl | rfl)
    exacts [hA, hφ, hA', hφ']) (fun t y => (hd t y).1) hη'.le fun t _ y => (h1 t y).2
  have h5 : 2 * ρ ^ (τ - 1) ≤ ρ ^ (2 * τ - 1) := by
    rw [show 2 * τ - 1 = τ + (τ - 1) by ring, Real.rpow_add hρ0]
    exact mul_le_mul_of_nonneg_right (H3 ρ hρ₃) (by positivity)
  linarith [h.windowMean_le s]

/-- **Two solutions near a start** with the same clocks are gauge equivalent at one time. -/
private theorem exists_gaugeField_eq_of_isMovingStart {k : ℕ} {b : Fin k → ℝ → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hbc : ∀ i, HasCompactSupport (b i)) {η : Fin k → Y → Fin 3 → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) (K : ℝ) {n : ℝ} (hn : 1 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → 768 * ((n + 1) * τ) ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
      (A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ (fun i => clockField he (b i) (η i)) A φ →
      IsGaugeVariation he u A φ A₂ φ₂ θ V → (∀ s, windowMean e V s ≤ ρ ^ (n * τ - 1)) →
      (∀ X ∈ ({A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2) →
      (∀ x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))), ∀ t y,
        pathError he u w x.1 x.2 t y = 0 ∧ ‖x.1 t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
          ‖x.2 t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) →
      (∀ i, curvatureMean he u (b i) (η i) (fun t => (fun y => imPart (A₁ t y), φ₁ t)) =
        curvatureMean he u (b i) (η i) (fun t => (fun y => imPart (A₂ t y), φ₂ t))) →
      ∃ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (fun y => imPart (A₁ t y), φ₁ t) =
        (fun y => imPart (A₂ t y), φ₂ t) := by
  obtain ⟨δ, hδ, H1⟩ := exists_gaugeField_eq_of_hasSmallSquares (he := he) hu hu0 K
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁, δ₁ = min 1 δ / (4 * (|K| + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ₁ := by rw [hδ₁]; positivity
  have hδK : 4 * (|K| + 1) * δ₁ = min 1 δ := by rw [hδ₁]; field_simp
  have hδ1 : δ₁ ≤ min 1 δ := by nlinarith [mul_nonneg (abs_nonneg K) hδ0.le]
  obtain ⟨ε, hε, H2⟩ := exists_isGaugeVariation (he := he) hu hu0 K hδ0
  refine ⟨ε, hε, fun τ hτ hτ0 => ?_⟩
  have hnτ : 0 < n * τ := by positivity
  obtain ⟨ρ₁, H1⟩ := H1 ((n + 1) * τ) (by positivity) (by linarith)
  obtain ⟨ρ₂, H2⟩ := H2 τ hτ (by linarith)
  obtain ⟨l, hl⟩ := exists_nat_ge (K + 1)
  obtain ⟨C, hC⟩ : ∃ C, C = √(2 * l) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  obtain ⟨ρ₃, H3⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hτ).eventually_ge_atTop (2 * C)).and
      ((tendsto_rpow_atTop (y := 1 / 2) (by norm_num)).eventually_ge_atTop (C / δ₁)))
  refine ⟨max (max 1 ρ₁) (max ρ₂ ρ₃),
    fun ρ v m w χ A φ A₁ φ₁ A₂ φ₂ θ V hρ h hV hVm hs hx0 hc => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρ₃⟩ := hρ
  obtain ⟨hρτ, hρC⟩ := H3 ρ hρ₃
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨U, hU, hUM, hW⟩ := h.exists_clock
  obtain ⟨W, hW'⟩ : ∃ W : Fin k → ℝ → Y → SpinorPair, W = fun i t y =>
    clockField he (b i) (η i) t y - pathHessian he u (-1) A φ (U i) t y := ⟨_, rfl⟩
  replace hUM (i : Fin k) (t : ℝ) (y : Y) :
      ‖U i t y‖ ≤ K * pathMean e (W i) ∧ (K ≤ |t| → U i t y = 0) := hW' ▸ hUM i t y
  rw [← hW'] at hW
  obtain ⟨N, hN⟩ : ∃ N : (ℝ → Y → SpinorPair) → ℝ, N = fun X =>
    √(∫ p in Icc (-K) K ×ˢ univ, ‖X p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) := ⟨_, rfl⟩
  have hN0 (X : ℝ → Y → SpinorPair) : 0 ≤ N X := hN ▸ Real.sqrt_nonneg _
  have hVC : N V ≤ C * ρ ^ (n * τ - 1) := by
    rw [hN, hC]
    exact sqrt_setIntegral_le_of_windowMean_le he hV.contMDiff_variation.continuous hl hVm
  have hV1 : N V ≤ δ₁ := by
    have h1 : ρ ^ (n * τ - 1) ≤ ρ ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ0).1 hρC)
      (by positivity : 0 ≤ ρ ^ (-(1 / 2) : ℝ))
    rw [mul_right_comm, ← Real.rpow_add hρ0, add_neg_cancel, Real.rpow_zero, one_mul] at h2
    exact (hVC.trans (mul_le_mul_of_nonneg_left h1 hC0)).trans h2
  have hV2 : 2 * N V ≤ ρ ^ ((n + 1) * τ - 1) := by
    rw [show (n + 1) * τ - 1 = τ + (n * τ - 1) by ring, Real.rpow_add hρ0]
    have h1 := mul_le_mul_of_nonneg_right hρτ (by positivity : 0 ≤ ρ ^ (n * τ - 1))
    linarith
  have key {x x' : (ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ])} {θ θ' : ℝ → Y → ℝ} {X X' : ℝ → Y → SpinorPair}
      (hx : x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))))
      (hx' : x' ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))))
      (hX : IsGaugeVariation he u A φ x.1 x.2 θ X) (hX' : IsGaugeVariation he u A φ x'.1 x'.2 θ' X')
      (h1 : N X ≤ δ₁) (h2 : N X' ≤ δ₁) (i : Fin k) :
      |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2 - X' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        pathMean e (W i) * (min 1 δ * N fun t y => X t y - X' t y) := by
    have h3 (x) (hx : x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ])))) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => x.1 p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => x.2 p.1 p.2) ∧
        curvatureMean he u (b i) (η i) (fun t => (fun y => imPart (x.1 t y), x.2 t)) =
          curvatureMean he u (b i) (η i) (fun t => (fun y => imPart (A₂ t y), φ₂ t)) := by
      rcases hx with rfl | rfl
      exacts [⟨hs _ (by simp), hs _ (by simp), hc i⟩, ⟨hs _ (by simp), hs _ (by simp), rfl⟩]
    have h4 : |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2 - X' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        K * pathMean e (W i) * (2 * (N X + N X') * N fun t y => X t y - X' t y) := by
      rw [hN]
      exact hX.abs_integral_inner_sub_le hu hu0 (hb i).continuous (hbc i) (hη i) (by
        rintro Z (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [h.contMDiff_form, h.contMDiff_spinor, (h3 x hx).1, (h3 x hx).2.1, (h3 x' hx').1,
          (h3 x' hx').2.1]) hX' (fun t y => ⟨(hx0 x hx t y).1, (hx0 x' hx' t y).1⟩)
            ((h3 x hx).2.2.trans (h3 x' hx').2.2.symm) (hU i).1 (hU i).2 (hUM i)
              (hW.isTestField i) fun t y => by rw [hW']
    refine h4.trans ?_
    have h5 : K * (2 * (N X + N X')) ≤ min 1 δ := by
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self K)
        (mul_nonneg zero_le_two (add_nonneg (hN0 X) (hN0 X')))
      have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (mul_nonneg zero_le_two (abs_nonneg K))
      linarith
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5
      (hN0 fun t y => X t y - X' t y)) (pathMean_nonneg (e := e) (W i))
    linarith
  have single {x : (ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ])} {θ : ℝ → Y → ℝ} {X : ℝ → Y → SpinorPair}
      (hx : x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))))
      (hX : IsGaugeVariation he u A φ x.1 x.2 θ X) (h1 : N X ≤ δ₁) (i : Fin k) :
      |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        pathMean e (W i) * (δ * N X + ρ ^ ((n + 1) * τ - 1)) := by
    have h2 := key (x' := (A₂, φ₂)) hx (by simp) hX hV h1 hV1 i
    have h3 : |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2 - V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
          pathMean e (W i) * N V := by
      rw [hN]
      exact abs_integral_inner_le_add he (hW.isTestField i) (hW.eq_zero i)
        hX.contMDiff_variation.continuous hV.contMDiff_variation.continuous
    have h4 : N (fun t y => X t y - V t y) ≤ N X + N V := by
      rw [hN]
      exact sqrt_setIntegral_sub_le he hX.contMDiff_variation.continuous
        hV.contMDiff_variation.continuous K
    have h5 : min 1 δ * N (fun t y => X t y - V t y) + N V ≤
        δ * N X + ρ ^ ((n + 1) * τ - 1) := by
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ min 1 δ)
      have h7 := mul_le_mul_of_nonneg_right (min_le_right 1 δ) (hN0 X)
      have h8 := mul_le_mul_of_nonneg_right (min_le_left 1 δ) (hN0 V)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (pathMean_nonneg (e := e) (W i))
    linarith
  refine H1 v m w χ (localScale w (ρ ^ 2)) ρ A φ A₁ φ₁ A₂ φ₂ W hρ₁ h.contMDiff_unit.continuous
    h.dotProduct_unit (fun X hX => ?_) (h.hasSmallSquares.mono (by linarith) hρ1)
    (h.isUniformlyOnto.mono (by linarith) hρ1) hW
    (fun s => (h.windowMean_le s).trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
    (fun t y => ⟨(hx0 (A₁, φ₁) (by simp) t y).1, (hx0 (A₂, φ₂) (by simp) t y).1⟩)
    fun R κ hR hκ => ?_
  · rcases hX with rfl | rfl | hX
    exacts [h.contMDiff_form, h.contMDiff_spinor, hs X hX]
  obtain ⟨θ₁, V₁, h₁, b₁, n₁⟩ := H2 ρ v m w χ _ A φ A₁ φ₁ hρ₂ h (hs _ (by simp)) (hs _ (by simp))
    (hx0 (A₁, φ₁) (by simp)) κ hκ
  obtain ⟨θ₂, V₂, h₂, b₂, n₂⟩ := H2 ρ v m w χ _ A φ A₂ φ₂ hρ₂ h (hs _ (by simp)) (hs _ (by simp))
    (hx0 (A₂, φ₂) (by simp)) κ hκ
  refine ⟨θ₁, θ₂, V₁, V₂, h₁, h₂, ?_, ?_⟩
  · have h1 {x : (ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ])} {θ : ℝ → Y → ℝ} {X : ℝ → Y → SpinorPair}
        (hx : x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))))
        (hX : IsGaugeVariation he u A φ x.1 x.2 θ X) (h1 : ∀ t y, ‖X t y‖ ≤ ρ ∧
          ‖X t y‖ ≤ δ₁ * localScale w (ρ ^ 2) t y ∧ |(pathHessian he u 1 A φ X t y).fst.re| ≤ κ)
        (h2 : √(∫ p in Icc (-K) K ×ˢ univ, ‖X p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤ δ₁) :
        (∀ t y, ‖X t y‖ ≤ ρ ∧ ‖X t y‖ ≤ δ * localScale w (ρ ^ 2) t y ∧
          (|t| ≤ R → |(pathHessian he u 1 A φ X t y).fst.re| ≤ κ)) ∧
        ∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          pathMean e (W i) * (δ * √(∫ p in Icc (-K) K ×ˢ univ, ‖X p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e))) + ρ ^ ((n + 1) * τ - 1)) := by
      rw [hN] at single
      exact ⟨fun t y => ⟨(h1 t y).1, (h1 t y).2.1.trans (mul_le_mul_of_nonneg_right
        (hδ1.trans (min_le_right _ _)) (localScale_pos (by positivity)).le), fun _ => (h1 t y).2.2⟩,
          single hx hX h2⟩
    rintro X (rfl | rfl)
    exacts [h1 (x := (A₁, φ₁)) (by simp) h₁ b₁ n₁, h1 (x := (A₂, φ₂)) (by simp) h₂ b₂ n₂]
  · refine fun i => (key (x := (A₁, φ₁)) (x' := (A₂, φ₂)) (by simp) (by simp) h₁ h₂ (hN ▸ n₁)
      (hN ▸ n₂) i).trans (mul_le_mul_of_nonneg_left ?_ (pathMean_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 δ) (hN0 fun t y => V₁ t y - V₂ t y)
    rw [hN] at h2 ⊢
    linarith

/-- **Solutions near an approximate solution are unique**, up to gauge, if they have the same
clocks. The perturbation may change in time. -/
theorem exists_gaugeField_eq_of_isNearWithin {k : ℕ} {b : Fin k → ℝ → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hbc : ∀ i, HasCompactSupport (b i)) {η : Fin k → Y → Fin 3 → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) (K N : ℝ) :
    ∃ ε τ₀ : ℝ, 0 < ε ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ ρ₀ : ℝ,
      ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (x y x' y' : MonopoleFloer.Field Y)
      (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (z z' : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ (fun i => clockField he (b i) (η i)) A φ →
      IsNearbyLine he u v m (N * τ) ρ χ w A φ V z → IsMovingLine he u w x y z →
      IsMovingLine he u w x' y' z' →
      (∀ i, curvatureMean he u (b i) (η i) z' = curvatureMean he u (b i) (η i) z) →
      IsNearWithin he u (fun t q => ε * localScale w (ρ ^ 2) t q) z' z →
        ∃ g ∈ gaugeGroup Y, ∀ t, gaugeField he u g (z' t) = z t := by
  obtain ⟨n, hNn, hn⟩ : ∃ n, N ≤ n ∧ 1 ≤ n := ⟨max N 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ε, hε, H⟩ := exists_gaugeField_eq_of_isMovingStart (he := he) hu hu0 hb hbc hη K hn
  refine ⟨ε / 6, 1 / (768 * (n + 1)), by positivity, by positivity, fun τ hτ hτ0 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hτ0
  have hnτ : N * τ ≤ n * τ := mul_le_mul_of_nonneg_right hNn hτ.le
  obtain ⟨ρ₁, H⟩ := H τ hτ (by linarith)
  obtain ⟨ρ₂, H'⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (y := 1 / 8) (by norm_num)).eventually_ge_atTop (6 / ε))
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ v m w χ x y x' y' A φ V z z' hρ h hV hz hz' hc hd => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨θ, g, hg, hθ, hθA, hzg⟩ := hV.exists_gauge
  have hA₂ := contMDiff_sub_two_mul_star_fst h.contMDiff_form hV.contMDiff
  have hφ₂ := contMDiff_add_snd h.contMDiff_spinor hV.contMDiff
  have hzf : IsFlowOn he u (fun t _ => (w t, 0)) univ z := ⟨hz.smooth, fun t _ => hz.flow t⟩
  have hzf' : IsFlowOn he u (fun t _ => (w t, 0)) univ z' := ⟨hz'.smooth, fun t _ => hz'.flow t⟩
  obtain ⟨A₁, φ₁, hA₁, hφ₁, h₁, hG₁⟩ := hd.exists_pair hu hu0 hzf' hθ hθA hg hzg
  have hG₂ (t : ℝ) : ∃ G ∈ gaugeGroup Y, gaugeField he u G
      (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd) = z t := by
    have hθt : (fun y => exp (θ t y * I)) ∈ gaugeGroup Y :=
      ⟨(ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff
        (IsSmoothFunctionFamily.contMDiff hθ t), fun y => norm_exp_ofReal_mul_I _⟩
    exact ⟨_, mul_mem_gaugeGroup hθt hg, by rw [hzg, gaugeField_gaugeField hu0 hg hθt]⟩
  -- the distance to the approximate solution
  have hVΛ (t : ℝ) (y : Y) : ‖V t y‖ ≤ ε / 6 * localScale w (ρ ^ 2) t y := by
    have h1 : ρ ^ (1 / 2 + N * τ) ≤ ρ ^ (13 / 24 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (H' ρ hρ₂) (by positivity : 0 ≤ ρ ^ (13 / 24 : ℝ))
    rw [← Real.rpow_add hρ0, show (1 / 8 + 13 / 24 : ℝ) = 2 / 3 by norm_num] at h2
    refine ((hV.norm_le t y).trans h1).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (rpow_le_localScale_sq hρ0.le (w := w) (t := t)
      (y := y))) (by positivity : 0 ≤ ε / 6)
    rwa [← mul_assoc, show ε / 6 * (6 / ε) = 1 by field_simp, one_mul] at h3
  have hd₂ (t : ℝ) (y : Y) : ‖A t y - 2 * star (V t y).fst - A t y‖ ≤ 2 * ‖V t y‖ ∧
      ‖φ t y + (V t y).snd - φ t y‖ ≤ ‖V t y‖ := by
    rw [sub_sub_cancel_left, add_sub_cancel_left, norm_neg, two_mul, two_mul]
    have h1 := (norm_star (V t y).fst).trans_le (WithLp.norm_fst_le _ _)
    exact ⟨(norm_add_le _ _).trans (add_le_add h1 h1), WithLp.norm_snd_le _ _⟩
  obtain ⟨t, g₀, hg₀, ht⟩ := H ρ v m w χ A φ A₁ φ₁ (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) (fun _ _ => 0) V hρ₁ h ⟨contMDiff_const, hV.contMDiff,
      fun t y => by simp [pathGradient, pathDeriv, frameDeriv_fun_const],
      fun t y => by simp [spinorSMul]⟩
    (fun s => (hV.windowMean_le s).trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
    (by
      rintro X (rfl | rfl | rfl | rfl)
      exacts [hA₁, hφ₁, hA₂, hφ₂]) (by
      rintro x (rfl | rfl) t y
      · refine ⟨(h₁ t y).1, ?_, ?_⟩
        · have h1 := norm_sub_le_norm_sub_add_norm_sub (A₁ t y)
            (A t y - 2 * star (V t y).fst) (A t y)
          change ‖A₁ t y - A t y‖ ≤ _
          linarith [(h₁ t y).2.1, (hd₂ t y).1, hVΛ t y]
        · have h1 := norm_sub_le_norm_sub_add_norm_sub (φ₁ t y)
            (φ t y + (V t y).snd) (φ t y)
          change ‖φ₁ t y - φ t y‖ ≤ _
          linarith [(h₁ t y).2.2, (hd₂ t y).2, hVΛ t y, (norm_nonneg _).trans (hVΛ t y)]
      · have h1 := (norm_nonneg _).trans (hVΛ t y)
        exact ⟨hV.pathError_eq_zero t y, (hd₂ t y).1.trans (by linarith [hVΛ t y]),
          (hd₂ t y).2.trans (by linarith [hVΛ t y])⟩)
    (fun i => (curvatureMean_eq_of_forall_exists hu hu0 (b i) (η i) hz'.smooth hG₁).trans
      ((hc i).trans (curvatureMean_eq_of_forall_exists hu hu0 (b i) (η i)
        ⟨imVecCLM.contMDiff.comp hA₂, hφ₂⟩ hG₂)))
  obtain ⟨g₁, hg₁, h1⟩ := hG₁ t
  obtain ⟨g₂, hg₂, h2⟩ := hG₂ t
  have hg' := mul_mem_gaugeGroup hg₁ hg₀
  rw [← ht, ← h1, gaugeField_gaugeField hu0 hg₀ hg₁, gaugeField_gaugeField hu0 hg₂ hg'] at h2
  exact ⟨_, mul_mem_gaugeGroup hg' hg₂, congrFun (IsFlowOn.eq_of_eq hu hu0
    (hzf'.gaugeField hu hu0 (mul_mem_gaugeGroup hg' hg₂) fun t _ x _ =>
      Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])) hzf h2)⟩

end SeibergWitten.VortexSurface
