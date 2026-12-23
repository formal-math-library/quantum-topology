/-
Solutions of the Seiberg-Witten equations near approximate solutions that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Solutions that do not move

Stationary pairs are constant solutions of the Seiberg-Witten equations on the product of the line
with a three-manifold. We show that near each approximate solution that does not move there is such
a solution.

## Main results

* `SeibergWitten.VortexSurface.isMovingLine_const`: stationary pairs are constant lines.
* `SeibergWitten.VortexSurface.exists_isNearbyLine_const`: constant lines near approximate
  solutions.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}

/-- Stationary pairs are constant lines. -/
theorem isMovingLine_const (hx : IsStationary he u (fun _ => (w, 0)) x) :
    IsMovingLine he u (fun _ => w) x x fun _ => x where
  smooth := ⟨hx.smooth.1.comp contMDiff_snd, hx.smooth.2.comp contMDiff_snd⟩
  flow t := by
    rw [hx.gradient_eq_zero, neg_zero]
    exact Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
  tendsto_atBot := ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
    fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  exists_tendsto_atTop := ⟨fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩, by
    rw [gaugeField_one]
    exact ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The perturbation by one one-form. -/
private theorem perturbation_zero_neg (v w : Y → Fin 3 → ℝ) :
    perturbation v (-w) 0 = fun _ => (w, 0) := by
  funext z
  simp [perturbation]

/-- Stationary pairs solve the equations on the product with the line. -/
private theorem pathError_eq_zero (hx : IsStationary he u (fun _ => (w, 0)) x) (t : ℝ) (y : Y) :
    pathError he u (fun _ => w) (fun _ y => imQ (x.1 y)) (fun _ => x.2) t y = 0 := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) := imQCLM.contMDiff.comp hx.smooth.1
  have h2 : transversePart (fun y => imQ (x.1 y)) x.2 = x :=
    Prod.ext (funext fun y => funext fun k => by fin_cases k <;> rfl) rfl
  have h3 : orbitDirection he u x (fun y => (imQ (x.1 y)).re / 2) = 0 := by
    simp only [imQ_re, zero_div]
    exact Prod.ext (funext fun y => funext fun k => by
      simp [orbitDirection, frameDeriv_fun_const]) (funext fun y => by simp [orbitDirection])
  have h4 := pathError_const (he := he) (u := u) (v := 0) (b := -w) (r := 0) (φ := x.2) h1
  rw [h2, h3, add_zero] at h4
  simp only [perturbation_zero_neg, hx.gradient_eq_zero] at h4
  rw [pathError_const_apply]
  refine (congrFun ((congrArg (fun w => pathError he u w _ _ 0) (funext₂ fun t y => ?_)).trans h4)
    y).trans (congrFun (map_zero extendedSection) y)
  simp

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Near approximate solutions that do not move** there are constant solutions. -/
theorem exists_isNearbyLine_const
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ τ : ℝ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (K ρ : ℝ) (w v m : Y → Fin 3 → ℝ)
      (χ : Y → ℝ) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) (fun _ => v) (fun _ => m) K τ ρ (fun _ => χ) W (fun _ => A)
        (fun _ => φ) → ∃ (x : MonopoleFloer.Field Y) (V : Y → SpinorPair),
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w, 0)) x ∧
          HasMonopoleEnds he u (fun _ => w) x x ∧ IsNearbyEnd e (N * τ) ρ A φ V x ∧
          IsNearbyLine he u (fun _ => v) (fun _ => m) (N * τ) ρ (fun _ => χ) (fun _ => w)
            (fun _ => A) (fun _ => φ) (fun _ => V) fun _ => x := by
  obtain ⟨N₁, hN₁, H1⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  obtain ⟨N₂, hN₂, H2⟩ := exists_isMonopole_of_isUniformlyOnto (he := he) hu hu0
  refine ⟨N₁ * N₂, one_le_mul_of_one_le_of_one_le hN₁ hN₂, fun τ hτ hNτ => ?_⟩
  have hτ2 : τ ≤ N₂ * τ := le_mul_of_one_le_left hτ.le hN₂
  have h2τ : N₂ * τ ≤ N₁ * (N₂ * τ) := le_mul_of_one_le_left (by positivity) hN₁
  rw [mul_assoc] at hNτ ⊢
  obtain ⟨ρ₁, H1⟩ := H1 (N₂ * τ) (by positivity) hNτ
  obtain ⟨ρ₂, H2⟩ := H2 τ hτ (by linarith)
  refine ⟨max 1 (max ρ₁ ρ₂), fun K ρ w v m χ k W A φ hρ h => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Y → F}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f :=
    hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hw := h0 h.contMDiff_perturbation
  have hA := h0 h.contMDiff_form
  have hφ := h0 h.contMDiff_spinor
  have hp := perturbation_zero_neg v w
  have hp' : (fun (_ : ℝ) y => (0 : ℝ) • v y - (-w) y) = fun _ => w := by
    funext t y
    simp
  obtain ⟨V, x, hV, hx, hmon, hnd, hVm, hVn, hVs⟩ := H2 ρ 0 v (-w) m χ A φ hρ₂
    (h0 h.contMDiff_unit) (h.dotProduct_unit 0) hw.neg (hp ▸ h.isTame_end 1 (by simp)) hA hφ
    h.isUniformlyOnto (fun y => by rw [hp']; exact h.norm_le 0 y) le_rfl (by positivity)
    (by rw [hp']; exact h.windowMean_le 0)
  rw [hp] at hmon hnd
  have hAV : (fun (_ : ℝ) y => A y - 2 * star (V y).fst) = fun _ y => imQ (x.1 y) :=
    funext₂ fun _ y => (hx y).1
  have hφV : (fun (_ : ℝ) y => φ y + (V y).snd) = fun _ => x.2 := funext₂ fun _ y => (hx y).2
  have hmono {a b : ℝ} (hab : a ≤ b) : ρ ^ a ≤ ρ ^ b := Real.rpow_le_rpow_of_exponent_le hρ1 hab
  have hVn' (y : Y) := (hVn y).trans (hmono (by linarith : _ ≤ 1 / 2 + N₁ * (N₂ * τ)))
  have hVm' := hVm.trans (hmono (by linarith : _ ≤ N₁ * (N₂ * τ) - 1))
  have hon := H1 ρ (fun _ => v) (fun _ => m) (fun _ => χ) (fun _ => A) (fun _ => φ) (fun _ => V) hρ₁
    h.contMDiff_unit h.dotProduct_unit h.contMDiff_form h.contMDiff_spinor (hV.comp contMDiff_snd)
    (fun l => by
      obtain ⟨B₁, h1⟩ := exists_norm_pathDerivs_const_le he hA l
      obtain ⟨B₂, h2⟩ := exists_norm_pathDerivs_const_le he hφ l
      obtain ⟨B₃, h3⟩ := exists_norm_pathDerivs_const_le he hV l
      exact ⟨max B₁ (max B₂ B₃), fun t y => ⟨(h1 t y).trans (le_max_left _ _),
        (h2 t y).trans (le_max_of_le_right (le_max_left _ _)),
        (h3 t y).trans (le_max_of_le_right (le_max_right _ _))⟩⟩)
    (h.isUniformlyOnto.mono hτ2 hρ1) hVs
  have hend (f : Y → ℍ[ℝ]) : HasEnd e f fun _ => f :=
    ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [pathDerivs_zero]⟩⟩
  refine ⟨x, V, hmon, ⟨h.contMDiff_perturbation, 0, w, w, fun _ _ => rfl, fun _ _ => rfl, ?_⟩,
    ⟨hV, fun y => (hx y).1, fun y => (hx y).2, hVn', hVm'⟩, {
      contMDiff := hV.comp contMDiff_snd
      exists_norm_pathDerivs_le := exists_norm_pathDerivs_const_le he hV
      norm_le := fun _ => hVn'
      windowMean_le := fun s => by
        rwa [windowMean_const he hV.continuous, ← windowMean_const he hV.continuous 0]
      isSlowlySmall := hVs.mono h2τ hρ1
      isUniformlyOnto := hon
      pathError_eq_zero := fun t y => by
        rw [hAV, hφV]
        exact pathError_eq_zero hmon.toIsStationary t y
      exists_hasEnd := fun s _ => ⟨x, hmon.smooth, ?_, ?_⟩
      exists_gauge := ⟨0, fun _ => 1, const_mem_gaugeGroup norm_one, contMDiff_const, ?_, ?_⟩ }⟩
  · rintro p (rfl | rfl) <;> exact ⟨h.isTame_end 1 (by simp), hmon, hnd⟩
  · simpa only [(hx _).1] using hend fun y => imQ (x.1 y)
  · simpa only [(hx _).2] using hend x.2
  · intro t y
    rw [(hx y).1, imQ_re, zero_div]
    exact deriv_const t 0
  · intro t
    rw [gaugeField_one]
    simp only [(hx _).1, (hx _).2]
    exact (gaugeField_imPart_imQ x).symm

end SeibergWitten.VortexSurface
