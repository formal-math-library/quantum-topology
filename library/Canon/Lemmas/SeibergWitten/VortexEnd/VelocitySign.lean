/-
The velocity of the solutions near the start of a current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.LineVelocity

/-!
# The sign of the velocity near a current

We apply the sign of the velocity to the approximate solutions for a current, where it is simple.

## Main result

* `SeibergWitten.VortexEnd.exists_integral_deriv_lt_zero`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {κ : ℝ} {f : ℂ → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

/-- **The sign of the velocity** of the solutions near the start of a current that moves with the
time. -/
theorem exists_integral_deriv_lt_zero
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)
    (hf : IsProfile κ f) {S l r d : ℝ} (hl : 0 ≤ l) {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R)
    {χ : ℝ → Y → ℝ} (hχ : IsTestField (simpleRegion T k m m' (S + l) r (1 / 2)) χ)
    (hχ0 : ∀ t y, 0 ≤ χ t y)
    (hχ1 : ∃ t y, σ t y = 0 ∧ 0 < χ t y ∧ deriv (fun s => σ s y) t ≠ 0) (K ε : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1 / 2) : ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (n : ℝ → Y → Fin 3 → ℝ)
      (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsStart he u v T k m m' ν κ ρ S (2 * l) r (ρ ^ (τ - 1)) ε K f σ P B a a' A φ →
      IsNearbyLine he u (fun _ => v) n τ ρ (fun _ _ => 1)
        (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ V z →
        ∫ p : ℝ × Y, χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖(z p.1).2 p.2‖ ^ 2) *
          (deriv (fun s => (z s).1 p.2) p.1 ⬝ᵥ v p.2) ∂(volume.prod (frameVolume e)) < 0 := by
  have h1 : simpleRegion T k m m' (S + l) r (1 / 2) ⊆ simpleRegion T k m m' (S + 2 * l) r (1 / 2) :=
    fun p hp i => ⟨(hp i).1, fun hi h => (hp i).2.1 hi (by linarith),
      fun hi h => (hp i).2.2 hi (by linarith)⟩
  obtain ⟨ρ₀, h2⟩ := hσ.isNormalSection.exists_integral_deriv_lt_zero hu hu0 hv hv1 hκ hf
    ⟨hχ.1, hχ.2.1, hχ.2.2.trans h1⟩ hχ0 hχ1 b₀ hτ hτ'
  exact ⟨ρ₀, fun ρ n A φ V z hρ hA hz => h2 ρ _ n _ A φ V z hρ hA.contMDiff_form
    hA.contMDiff_spinor hA.norm_sub_le hz⟩

end SeibergWitten.VortexEnd
