/-
The static limits of slowly small variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PairLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.Windows

/-!
# Limits of slowly small variations

Near vortices along a surface that comes to rest, the static limits of slowly small variations are
slowly small.

## Main results

* `SeibergWitten.VortexSurface.IsSlowlySmall.of_tendsto`: **limits** of slowly small variations.
* `SeibergWitten.VortexSurface.IsNearbyLine.isSlowlySmall_of_tendsToStatic`: the ends of **solutions
  near a path that comes to rest**.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {V : ℝ → Y → SpinorPair}

/-- **Limits of slowly small variations** are slowly small. -/
theorem IsSlowlySmall.of_tendsto (h : IsSlowlySmall he u v m τ ρ χ V)
    (hn : Continuous (direction he u)) (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) {c : ℕ → ℝ} {v' m' : Y → Fin 3 → ℝ} {χ' : Y → ℝ}
    (hend : ∀ t, ∀ᶠ k in atTop, v (c k + t) = v' ∧ m (c k + t) = m' ∧ χ (c k + t) = χ')
    {V' : Y → SpinorPair} (hV' : Continuous V')
    (hlim : ∀ t y, Tendsto (fun k => V (c k + t) y) atTop (𝓝 (V' y))) :
    IsSlowlySmall he u (fun _ => v') (fun _ => m') τ ρ (fun _ => χ') fun _ => V' := by
  have h1 (k : ℕ) : Continuous fun p : ℝ × Y => (c k + p.1, p.2) := by fun_prop
  obtain ⟨k₀, rfl, rfl, rfl⟩ := (hend 0).exists
  have h2 : Continuous fun p : ℝ × Y => (c k₀ + 0, p.2) := by fun_prop
  have h3 : Continuous fun p : ℝ × Y => fastVariation he u (fun _ => v (c k₀ + 0))
      (fun _ => m (c k₀ + 0)) (fun _ => χ (c k₀ + 0)) (fun _ => V') p.1 p.2 :=
    continuous_fastVariation hn (v := fun _ => v (c k₀ + 0)) (m := fun _ => m (c k₀ + 0))
      (χ := fun _ => χ (c k₀ + 0)) (V := fun _ => V') (hv.comp h2) (hm.comp h2) (hχ.comp h2)
        (hV'.comp continuous_snd)
  refine fun s => ⟨windowFour_le_of_tendsto he (f := fun k t => V (c k + t)) (g := fun _ => V')
    (fun k => hV.comp (h1 k)) (hV'.comp continuous_snd)
    (.of_forall fun p => hlim p.1 p.2) fun k => ?_,
    windowFour_le_of_tendsto he (f := fun k t => fastVariation he u v m χ V (c k + t))
      (fun k => (continuous_fastVariation hn hv hm hχ hV).comp (h1 k)) h3
        (.of_forall fun p => ?_) fun k => ?_⟩
  · rw [windowFour_comp_add he]
    exact (h _).1
  · have h4 : Continuous fun V =>
        slowPart (v (c k₀ + 0) p.2) (m (c k₀ + 0) p.2) (direction he u p.2) V :=
      continuous_slowPart continuous_const continuous_const continuous_const continuous_id
    refine (((continuous_id.sub (h4.const_smul (χ (c k₀ + 0) p.2))).tendsto _).comp
      (hlim p.1 p.2)).congr' ?_
    filter_upwards [hend p.1] with k hk
    simp only [Function.comp_apply, fastVariation, hk.1, hk.2.1, hk.2.2]
    rfl
  · rw [windowFour_comp_add he]
    exact (h _).2

variable [T2Space Y]

/-- **Static limits of solutions near a path that comes to rest** are slowly small variations. -/
theorem IsNearbyLine.isSlowlySmall_of_tendsToStatic {w : ℝ → Y → Fin 3 → ℝ} {K τ₀ : ℝ} {k : ℕ}
    {W : Fin k → ℝ → Y → SpinorPair} {A φ : ℝ → Y → ℍ[ℝ]} {z : ℝ → MonopoleFloer.Field Y}
    (hV : IsNearbyLine he u v m τ ρ χ w A φ V z) (h : IsMovingStart he u w v m K τ₀ ρ χ W A φ)
    (hn : Continuous (direction he u)) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {l : Filter ℝ}
    (hl : Tendsto (fun t => s * t) atTop l) {θ : ℝ → Y → ℝ} {A' φ' : Y → ℍ[ℝ]} {V' : Y → SpinorPair}
    {θ' : Y → ℝ} (ht : TendsToStatic e l A φ V θ A' φ' V' θ') :
    IsSlowlySmall he u (fun _ => v (s * ρ ^ τ₀)) (fun _ => m (s * ρ ^ τ₀)) τ ρ
      (fun _ => χ (s * ρ ^ τ₀)) fun _ => V' := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 (t : ℝ) : Tendsto (fun k : ℕ => (k : ℝ) + s * t) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 (t : ℝ) (k : ℕ) : s * ((k : ℝ) + s * t) = s * k + t := by linear_combination t * hs2
  refine hV.isSlowlySmall.of_tendsto hn h.contMDiff_unit.continuous
    h.isUniformlyOnto.continuous_plane h.isUniformlyOnto.continuous_cutoff hV.contMDiff.continuous
    (c := fun k => s * k) (fun t => ?_) ht.contMDiff_variation.continuous fun t y => ?_
  · filter_upwards [(h1 t).eventually_ge_atTop (ρ ^ τ₀)] with k hk
    have h3 := h.eq_end s hs _ hk
    rw [h2] at h3
    exact ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
  · have h3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp
      ((ht.tendstoUniformly.tendsto_at y).comp (hl.comp (h1 t)))
    simpa only [Function.comp_def, h2] using h3

end SeibergWitten.VortexSurface
