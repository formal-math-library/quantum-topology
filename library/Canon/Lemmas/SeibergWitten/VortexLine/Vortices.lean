/-
Spinors with vortices of given degrees along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.VacuumDistance

/-!
# Vortices along orbits

A spinor has vortices along closed orbits if its length is that of radial vortices and it turns about
the orbits as often as these. This does not change if the spinor changes a little.

## Main definitions

* `SeibergWitten.VortexLine.HasVortices T g d δ ρ α`: vortices of the degrees `d`, up to `δ`.

## Main results

* `SeibergWitten.VortexLine.HasVortices.of_norm_sub_le`: nearby spinors.
-/

open Complex Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexSurface
open SmoothEulerStructure
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}

/-- Up to `δ` the spinor `α` has the length of radial vortices of the degrees `d` along the cores of
the tubes, and of the vacuum off thin tubes. It turns about the cores as often as the vortices. -/
structure HasVortices (T : ι → LinearTube e) (g : ℕ → ℂ → ℝ) (d : ι → ℕ) (δ ρ : ℝ) (α : Y → ℍ[ℝ]) :
    Prop where
  hasVortexNorm : HasVortexNorm T g d δ ρ α
  le_norm (y : Y) (hy : ∀ i, y ∉ (T i).image δ) : 1 - δ ≤ ‖α y‖
  exists_hasTurns (i : ι) : ∃ w : ℝ → ℂ, HasTurns w (d i) ∧ ∀ t : ℝ,
    α (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I))) = orbitSpinor (w t)

variable {T : ι → LinearTube e} {g : ℕ → ℂ → ℝ} {d : ι → ℕ} {δ δ' ρ : ℝ} {α α' : Y → ℍ[ℝ]}

/-- The vortices are the same up to larger numbers. -/
theorem HasVortices.mono (h : HasVortices T g d δ ρ α) (hδ : δ ≤ δ') : HasVortices T g d δ' ρ α :=
  ⟨fun i p hp => (h.hasVortexNorm i p hp).trans hδ, fun y hy => (sub_le_sub_left hδ 1).trans
    (h.le_norm y fun i ⟨p, hp, hpy⟩ => hy i ⟨p, (hp : ‖p.2‖ < δ).trans_le hδ, hpy⟩),
    h.exists_hasTurns⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- **Spinors near vortices** have the same vortices. -/
theorem HasVortices.of_norm_sub_le (h : HasVortices T g d δ ρ α)
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hα' : Continuous α') (hαv : ∀ y, imQ (v y) * α' y = α' y * imQ (direction he u y))
    (hδ0 : 0 ≤ δ) (hδ : ∀ i, 2 * δ < (T i).radius) (hδ' : δ + δ' < 1)
    (hαα' : ∀ y, ‖α' y - α y‖ ≤ δ') : HasVortices T g d (δ + δ') ρ α' := by
  have h1 (y : Y) : |‖α' y‖ - ‖α y‖| ≤ δ' := (abs_norm_sub_norm_le _ _).trans (hαα' y)
  refine ⟨fun i p hp => ?_, fun y hy => ?_, fun i => ?_⟩
  · have h2 := abs_add_le (‖α' (T i p)‖ - ‖α (T i p)‖)
      (‖α (T i p)‖ - (ρ * ‖p.2‖) ^ d i * Real.exp (g (d i) (ρ * p.2)))
    rw [sub_add_sub_cancel] at h2
    linarith [h1 (T i p), h.hasVortexNorm i p hp]
  · have h2 : 0 ≤ δ' := (norm_nonneg _).trans (hαα' y)
    have h3 := h.le_norm y fun i ⟨p, hp, hpy⟩ =>
      hy i ⟨p, (hp : ‖p.2‖ < δ).trans_le (le_add_of_nonneg_right h2), hpy⟩
    linarith [(abs_le.1 (h1 y)).1]
  · obtain ⟨w, hw, hwα⟩ := h.exists_hasTurns i
    have hr := (T i).radius_pos
    have hz (t : ℝ) : ‖((T i).radius / 2 * exp (2 * Real.pi * t * I) : ℂ)‖ = (T i).radius / 2 := by
      have h2 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      have h3 : ((T i).radius / 2 : ℂ) = ((T i).radius / 2 : ℝ) := by push_cast; rfl
      rw [norm_mul, h2, mul_one, h3, norm_real, Real.norm_of_nonneg (by linarith)]
    have hz' (t : ℝ) :
        ‖((0 : ℝ), ((T i).radius / 2 * exp (2 * Real.pi * t * I) : ℂ)).2‖ < (T i).radius := by
      rw [hz]
      linarith
    refine ⟨fun t => firstValue (α' (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I)))),
      hw.of_norm_sub_lt ?_ (fun t => ?_) fun t => ?_, fun t => ?_⟩
    · exact firstValue.continuous.comp (hα'.comp (continuous_iff_continuousAt.2 fun t =>
        (LinearTube.contMDiffAt (hz' t)).continuousAt.comp (f := fun t : ℝ =>
          ((0 : ℝ), ((T i).radius / 2 * exp (2 * Real.pi * t * I) : ℂ))) (by fun_prop)))
    · have h2 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
        rw [← exp_periodic (2 * Real.pi * t * I)]
        push_cast
        ring_nf
      simp only [h2]
    · have h2 : w t = firstValue (α (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I)))) := by
        rw [hwα]
        exact Complex.ext rfl (neg_neg (w t).im).symm
      have h3 := h.le_norm _ (notMem_image hd (hz' t) (s := fun _ => δ)
        (fun j => by linarith [hδ j]) (by rw [hz]; linarith [hδ i]))
      rw [hwα, norm_orbitSpinor] at h3
      rw [h2, ← map_sub, ← h2]
      exact (norm_values_le.1.trans (hαα' _)).trans_lt (by linarith)
    · have h2 := hαv (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I)))
      rw [(hT i).field_eq _ (hz' t), (hT i).direction_eq _ (hz' t)] at h2
      exact (orbitSpinor_firstValue h2).symm

end SeibergWitten.VortexLine
