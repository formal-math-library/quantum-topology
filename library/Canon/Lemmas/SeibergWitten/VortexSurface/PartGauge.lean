/-
Gauge fixing near an approximate solution of the Seiberg-Witten equations, over a part.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeUnique

/-!
# Gauge fixing over a part

A pair that solves the Seiberg-Witten equations over an open part of a three-manifold only, and that
is near an approximate solution there, has gauge transforms over smaller parts that are small
variations of the approximate solution, almost orthogonal to the gauge orbit.

## Main result

* `SeibergWitten.VortexSurface.exists_isGaugeVariation_over`
-/

open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A function that is one near the closed set `B` and has its support in the open set `O`. -/
theorem exists_cutoff (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {B O : Set Y} (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O) : ∃ (ψ : Y → ℝ) (L : ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ᶠ y in 𝓝ˢ B, ψ y = 1) ∧ tsupport ψ ⊆ O ∧
      (∀ y, ψ y ∈ Icc 0 1) ∧ ∀ t y, ‖pathGradient e (fun _ => ψ) t y‖ ≤ L := by
  obtain ⟨T, hT, hBT, hTO⟩ := normal_exists_closure_subset hB hO hBO
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hB (t := T) (by rwa [hT.interior_eq])
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.2 :=
    f.contMDiff.comp contMDiff_snd
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y : Y =>
    pathGradient e (fun _ => f) 0 y) ((contMDiff_pathGradient he (c := fun _ => f)
      hf).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨f, L, f.contMDiff, hf1, (closure_mono fun y hy => ?_).trans hTO, hf01, fun t y => ?_⟩
  · by_contra h
    exact hy (hf0 y h)
  · refine le_of_eq_of_le ?_ (hL y trivial)
    simp [pathGradient_eq]

variable [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Gauge fixing over a part.** A pair that solves the equations over an open set and is near a
start there has a small variation in a nearly orthogonal gauge over each smaller closed set. The
gauge hardly changes in time if the pair and the start do not. -/
theorem exists_isGaugeVariation_over (K : ℝ) {δ : ℝ} (hδ : 0 < δ) {B O : Set Y} (hB : IsClosed B)
    (hO : IsOpen O) (hBO : B ⊆ O) : ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∃ ρ₀ : ℝ,
      ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
        (W : Fin k → ℝ → Y → SpinorPair) (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ →
      (∀ t, ∀ y ∈ O,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) (t, y) ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) (t, y) ∧
        pathError he u w A' φ' t y = 0 ∧ ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) → ∀ η : ℝ, 0 < η →
      ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        (∀ t y, ‖V t y‖ ≤ δ * localScale w (ρ ^ 2) t y) ∧ (∀ t, ∀ y ∈ B,
          A' t y - 2 * pathGradient e θ t y = A t y - 2 * star (V t y).fst ∧
          spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ' t y) =
            φ t y + (V t y).snd ∧
          ‖pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤
            ‖pathError he u w A φ t y‖ + η) ∧
        ((∀ t, A t = A 0 ∧ φ t = φ 0 ∧ ∀ y ∈ O, A' t y = A' 0 y ∧ φ' t y = φ' 0 y) →
          ∀ t y, |deriv (fun s => θ s y) t| ≤ η) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨ψ, L, hψ, hψ1, hψO, h01, hL⟩ := exists_cutoff he hB hO hBO
  obtain ⟨ε₁, hε₁, H⟩ := exists_isGaugeVariation_abs_deriv_le (he := he) hu hu0 K hδ
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ 8 * |L| * ε + 4 * ε ^ 2 ≤ ε₁ / 2 := by
    refine ⟨min 1 (min ε₁ (ε₁ / (2 * (8 * |L| + 4)))), by positivity,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    set ε := min 1 (min ε₁ (ε₁ / (2 * (8 * |L| + 4))))
    have h0 : 0 < ε := by positivity
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ ε₁ / (2 * (8 * |L| + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, H⟩ := H τ hτ hτ1
  obtain ⟨ρ₂, H2⟩ := exists_rpow_le_localScale_sq (Y := Y) (half_pos hε₁)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ v m w χ k W A φ A' φ' hρ h h' η hη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA := h.contMDiff_form
  have hφ := h.contMDiff_spinor
  have hψ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ψ p.2 :=
    hψ.comp contMDiff_snd
  have hfar (p : ℝ × Y) (hp : p.2 ∉ O) : ∀ᶠ q : ℝ × Y in 𝓝 p, ψ q.2 = 0 :=
    continuous_snd.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hψO h))
  have hΛ1 (t : ℝ) (y : Y) : 1 ≤ localScale w (ρ ^ 2) t y :=
    (Real.one_le_rpow hρ1 (by norm_num)).trans (rpow_le_localScale_sq hρ0.le)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ → Y → ℍ[ℝ], A₁ = fun t y => A t y + ψ y • (A' t y - A t y) :=
    ⟨_, rfl⟩
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ → Y → ℍ[ℝ], φ₁ = fun t y => φ t y + ψ y • (φ' t y - φ t y) :=
    ⟨_, rfl⟩
  have hA₁s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₁ p.1 p.2 := by
    rw [hA₁]
    exact contMDiff_glue (χ := fun _ => ψ) hψ' hA fun p => (em (p.2 ∈ O)).symm.imp (hfar p)
      fun hp => (h' p.1 p.2 hp).1
  have hφ₁s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₁ p.1 p.2 := by
    rw [hφ₁]
    exact contMDiff_glue (χ := fun _ => ψ) hψ' hφ fun p => (em (p.2 ∈ O)).symm.imp (hfar p)
      fun hp => (h' p.1 p.2 hp).2.1
  have key {f f' : ℝ → Y → ℍ[ℝ]} (t : ℝ) (y : Y)
      (hf : y ∈ O → ‖f' t y - f t y‖ ≤ ε * localScale w (ρ ^ 2) t y) :
      ‖f t y + ψ y • (f' t y - f t y) - f t y‖ ≤ ε₁ * localScale w (ρ ^ 2) t y := by
    have h0 : 0 ≤ localScale w (ρ ^ 2) t y := zero_le_one.trans (hΛ1 t y)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h01 y).1]
    by_cases hy : y ∈ O
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h01 y).2).trans
        ((hf hy).trans (mul_le_mul_of_nonneg_right hε1 h0))
    · rw [(hfar (t, y) hy).self_of_nhds, zero_mul]
      positivity
  have hE (t : ℝ) (y : Y) : ‖pathError he u w A₁ φ₁ t y‖ ≤ ε₁ * localScale w (ρ ^ 2) t y ^ 2 := by
    set Λ := localScale w (ρ ^ 2) t y with hΛ
    have h0 : 0 < Λ := one_pos.trans_le (hΛ1 t y)
    have h1 := norm_pathError_glue_le (he := he) (w := w) (A := A) (A' := A') (φ := φ) (φ' := φ')
      (χ := fun _ => ψ) (δ := ε * Λ) hn1 (hψ'.mdifferentiableAt (by simp) (x := (t, y))) (h01 y)
      ((hL t y).trans (le_abs_self L)) (by positivity) (hA.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) ((em (y ∈ O)).symm.imp (hfar (t, y)) fun hy =>
        .inr ⟨(h' t y hy).1.mdifferentiableAt (by simp),
          (h' t y hy).2.1.mdifferentiableAt (by simp), (h' t y hy).2.2.2⟩)
    have h2 : ψ y * ‖pathError he u w A' φ' t y‖ = 0 := by
      by_cases hy : y ∈ O
      · rw [(h' t y hy).2.2.1, norm_zero, mul_zero]
      · rw [(hfar (t, y) hy).self_of_nhds, zero_mul]
    have h3 : (1 - ψ y) * ‖pathError he u w A φ t y‖ ≤ ε₁ / 2 * Λ ^ 2 :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(h01 y).1])).trans
        ((h.norm_le t y).2.2.trans (H2 ρ τ hρ₂ hτ1 w t y))
    have h4 : 8 * |L| * (ε * Λ) ≤ 8 * |L| * ε * Λ ^ 2 := by
      have h5 : Λ ≤ Λ ^ 2 := le_self_pow₀ (hΛ1 t y) two_ne_zero
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 8 * |L| * ε)
      linarith
    have h5 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg Λ)
    rw [hA₁, hφ₁]
    refine h1.trans ?_
    rw [h2, mul_pow]
    linarith
  obtain ⟨θ, V, hX, hV, hs⟩ := H ρ v m w χ W A φ A₁ φ₁ hρ₁ h hA₁s hφ₁s (fun t y => ⟨hE t y,
    hA₁ ▸ key t y fun hy => (h' t y hy).2.2.2.1, hφ₁ ▸ key t y fun hy => (h' t y hy).2.2.2.2⟩) η hη
  have hst (h0 : ∀ t, A t = A 0 ∧ φ t = φ 0 ∧ ∀ y ∈ O, A' t y = A' 0 y ∧ φ' t y = φ' 0 y) (t : ℝ) :
      A₁ t = A₁ 0 ∧ φ₁ t = φ₁ 0 := by
    obtain ⟨h1, h2, h3⟩ := h0 t
    rw [hA₁, hφ₁]
    refine ⟨funext fun y => ?_, funext fun y => ?_⟩ <;> by_cases hy : y ∈ O
    · simp only [h1, h3 y hy]
    · simp only [h1, (hfar (t, y) hy).self_of_nhds, zero_smul]
    · simp only [h2, h3 y hy]
    · simp only [h2, (hfar (t, y) hy).self_of_nhds, zero_smul]
  refine ⟨θ, V, hX.contMDiff_phase, hX.contMDiff_variation, fun t y => (hV t y).1,
    fun t y hy => ?_, fun h0 => hs fun t => ⟨(h0 t).1, (h0 t).2.1, hst h0 t⟩⟩
  have hy1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), ψ q.2 = 1 :=
    (continuous_snd.tendsto (t, y)).eventually (hψ1.filter_mono (nhds_le_nhdsSet hy))
  have h1 {f f' : ℝ → Y → ℍ[ℝ]} : ∀ᶠ q : ℝ × Y in 𝓝 (t, y),
      f q.1 q.2 + ψ q.2 • (f' q.1 q.2 - f q.1 q.2) = f' q.1 q.2 := by
    filter_upwards [hy1] with q hq
    rw [hq, one_smul, add_sub_cancel]
  have h2 : pathError he u w A₁ φ₁ t y = 0 := by
    rw [hA₁, hφ₁, pathError_congr h1 h1]
    exact (h' t y (hBO hy)).2.2.1
  have h3 : A₁ t y = A' t y := hA₁ ▸ h1.self_of_nhds
  have h4 : φ₁ t y = φ' t y := hφ₁ ▸ h1.self_of_nhds
  refine ⟨h3 ▸ hX.form_eq t y, h4 ▸ hX.spinor_eq t y, ?_⟩
  rw [hX.pathHessian_add_pathQuadratic hu hu0 hA hφ hA₁s hφ₁s h2]
  refine (norm_sub_le _ _).trans ?_
  rw [WithLp.norm_toLp_fst, Quaternion.norm_coe, Real.norm_eq_abs, add_comm]
  exact add_le_add le_rfl (hV t y).2

end SeibergWitten.VortexSurface
