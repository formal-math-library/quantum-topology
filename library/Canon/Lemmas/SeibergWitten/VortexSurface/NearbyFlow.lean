/-
Flow lines near the same approximate solution are the same up to shifts.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.MovingUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.ShiftedLine

/-!
# Flow lines near an approximate solution are unique

Let the linearised Seiberg-Witten equations at an approximate solution satisfy uniform estimates,
and let a clock fix the time. Then two flow lines that are near the approximate solution, each in
some gauge, differ by a gauge transformation and a shift of the time.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_eq_gaugeField_of_near`
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Two flow lines near an approximate solution** `(A, φ)`, in the gauges given by `κ`, are the
same up to a gauge transformation and a shift. -/
theorem exists_forall_eq_gaugeField_of_near (K : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ →
    768 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (v : Y → Fin 3 → ℝ) (n : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (ρ : ℝ)
      (A φ : ℝ → Y → ℍ[ℝ]) (b : ℝ → Y → ℝ) (κ : Fin 2 → ℝ → Y → ℝ)
      (x : Fin 2 → ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ → Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      HasSmallSquares he u (fun _ => v) n K τ ρ χ (fun _ _ => ρ) A φ →
      IsUniformlyOnto he u (fun _ => v) n τ ρ χ A φ → HasMass Set.univ K ρ φ e →
      IsClock e K ρ φ b → (∀ t y, K ≤ |t| → b t y = 0) →
      FixesTime he u K A φ (fun (_ : Fin 1) t y => WithLp.toLp 2 (0, b t y • φ t y)) →
      ρ * pathMean e b ≤ K * pathMean e (fun t y => b t y • φ t y) →
      (∀ t y, ‖φ t y‖ ≤ K * ρ ∧ ‖pathError he u (fun _ y => ρ ^ 2 • v y) A φ t y‖ ≤ ε * ρ ^ 2) →
      (∀ s, windowMean e (pathError he u (fun _ y => ρ ^ 2 • v y) A φ) s ≤ ρ ^ (τ - 1)) →
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => κ i p.1 p.2) ∧
        IsFlowOn he u (fun _ => perturbation v 0 (ρ ^ 2)) Set.univ (x i) ∧ ∀ t y,
          ‖deriv (fun s => (x i s).1 y) t‖ ≤ K * ρ ^ 2 ∧
          ‖deriv (fun s => (x i s).2 y) t‖ ≤ K * ρ ^ 2 ∧
          ‖imQ ((x i t).1 y) - 2 * pathGradient e (κ i) t y - A t y‖ ≤ ε * ρ ∧
          ‖spinorSMul (direction he u y) (exp (κ i t y * I)) ((x i t).2 y) - φ t y‖ ≤ ε * ρ) →
      ∃ g ∈ gaugeGroup Y, ∃ s, ∀ t, x 0 t = gaugeField he u g (x 1 (t + s)) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_gaugeField_eq_of_near (he := he) hu hu0 K
  obtain ⟨C, ε₀, hε₀, h2⟩ := exists_shift_of_isClock (he := he) hu hu0 K
  refine ⟨min ε₀ (ε₁ / (|C| + 1)), lt_min hε₀ (by positivity), fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, h1⟩ := h1 τ hτ hτ1
  refine ⟨max ρ₁ 1, fun v n χ ρ A φ b κ x hρ hv hv1 hA hφ hs ho hm hb hbK hW hbW hφK hE hx => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hε : min ε₀ (ε₁ / (|C| + 1)) ≤ ε₁ := (min_le_right _ _).trans
    (div_le_self hε₁.le (by linarith [abs_nonneg C]))
  have hCε : C * min ε₀ (ε₁ / (|C| + 1)) ≤ ε₁ := by
    have h3 : (|C| + 1) * (ε₁ / (|C| + 1)) = ε₁ := mul_div_cancel₀ _ (by positivity)
    have h4 : 0 ≤ min ε₀ (ε₁ / (|C| + 1)) := (lt_min hε₀ (by positivity)).le
    nlinarith [le_abs_self C, min_le_right ε₀ (ε₁ / (|C| + 1)), abs_nonneg C]
  have h3 (i : Fin 2) := h2 ρ _ v A φ b (κ i) (x i) hρ2 (lt_min hε₀ (by positivity)).le
    (min_le_left _ _) hb hφ (hx i).1 (hx i).2.1.1 (fun t => (hx i).2.1.2 t trivial)
    fun t y => ⟨(hφK t y).1, (hx i).2.2 t y⟩
  choose s A' φ' hA' hφ' h3 h4 h5 using h3
  obtain ⟨t, g, hg, h6⟩ := h1 (fun _ => v) n (fun _ y => ρ ^ 2 • v y) χ ρ A φ (A' 0) (φ' 0) (A' 1)
    (φ' 1) b hρ1 (hv.comp continuous_snd) (fun _ => hv1) (by
      rintro X (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [hA, hφ, hA' 0, hφ' 0, hA' 1, hφ' 1]) hs ho hm hb.isTestField.isCompactPath hbK hW hbW
    (fun t y => ⟨(hφK t y).1, (hφK t y).2.trans (by gcongr)⟩) hE (by
      have h7 {a : ℝ} (h : a ≤ C * min ε₀ (ε₁ / (|C| + 1)) * ρ) : a ≤ ε₁ * ρ :=
        h.trans (mul_le_mul_of_nonneg_right hCε (by linarith))
      rintro _ (rfl | rfl)
      exacts [⟨fun t y => ⟨h7 (h3 0 t y).1, h7 (h3 0 t y).2.1, (h3 0 t y).2.2⟩, h4 0⟩,
        ⟨fun t y => ⟨h7 (h3 1 t y).1, h7 (h3 1 t y).2.1, (h3 1 t y).2.2⟩, h4 1⟩])
  have hκ (i : Fin 2) : (fun y => exp (κ i t y * I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff (hx i).1 t) 1
  rw [h5 0, h5 1, gaugeField_gaugeField hu0 hg (hκ 0)] at h6
  have h7 := congrArg (gaugeField he u fun y => (exp (κ 0 t y * I) * g y)⁻¹) h6
  have hk := mul_mem_gaugeGroup (hκ 0) hg
  rw [gaugeField_inv_gaugeField hu0 hk, gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hk) (hκ 1)]
    at h7
  have hk' := mul_mem_gaugeGroup (hκ 1) (inv_mem_gaugeGroup hk)
  refine ⟨_, hk', s 1 - s 0, fun t' => ?_⟩
  have h8 := ((hx 1).2.1.shift (s 1 - s 0)).gaugeField hu hu0 hk' fun _ _ x _ =>
    Prod.ext rfl (funext fun y => by simp [perturbation, turnField, spinorSMul])
  refine congrFun (IsFlowOn.eq_of_eq hu hu0 (p := fun _ => perturbation v 0 (ρ ^ 2) 0) (hx 0).2.1 h8
    (t₀ := t + s 0) ?_) t'
  rw [h7, add_add_sub_cancel]

end SeibergWitten.VortexSurface
