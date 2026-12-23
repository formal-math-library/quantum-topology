/-
Pontryagin numbers of framings standard at infinity under orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FramingNumberDiffeomorph
import Canon.Lemmas.Manifold3.KKT.Transport.Frame

/-!
# Pontryagin numbers at infinity under diffeomorphisms

An orientation-preserving diffeomorphism carries a filled framing to a filled framing, so it
carries the Pontryagin number of a framing standard at infinity to that of the carried framing;
the filling and the sphere of comparison stay the same.

## Main results

* `Manifold.IsFilledFraming.image`, `Manifold.IsAsymptoticFramingNumber.image`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {e : E₃ → M} {τ τ' : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A diffeomorphism carries a filled framing to a filled framing. -/
theorem IsFilledFraming.image {ρ : ℝ} {h : E₃ → E₃ ≃ₗ[ℝ] E₃}
    (hτ : IsFilledFraming e ρ h τ τ') (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsFilledFraming (Φ ∘ e) ρ h (mapFraming Φ (by simp) τ) (mapFraming Φ (by simp) τ') := by
  refine ⟨fun y hy => ?_, fun w hw v => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    have hx : x ∉ e '' Metric.closedBall 0 ρ := fun ⟨w, hw, hwx⟩ =>
      hy ⟨w, hw, congrArg Φ hwx⟩
    refine LinearEquiv.ext fun v => ?_
    rw [mapFraming_apply, mapFraming_apply, hτ.1 x hx]
  · rw [Function.comp_apply, mapFraming_apply, hτ.2 w hw v,
      mfderiv_diffeomorph_comp Φ e w]
    rfl

/-- **The Pontryagin number of a framing standard at infinity is natural** under
orientation-preserving diffeomorphisms. -/
theorem IsAsymptoticFramingNumber.image [T2Space M] [T2Space N] {o : Orientation (𝓡 3) M}
    {o' : Orientation (𝓡 3) N} {r p : ℝ} (hp : IsAsymptoticFramingNumber o e r τ p)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) :
    IsAsymptoticFramingNumber o' (Φ ∘ e) r (mapFraming Φ (by simp) τ) p := by
  obtain ⟨hstd, ρ, h, e₀, φ₀, τ₀, τ₀', τ', q, q₀, hρ, hρr, he₀, hφ₀, hinj, hrange, hinv, hτ₀, hfill,
    hfill₀, hq, hq₀, rfl⟩ := hp
  exact ⟨hstd.image Φ hΦ, ρ, h, e₀, φ₀, τ₀, τ₀', _, q, q₀, hρ, hρr, he₀, hφ₀, hinj, hrange, hinv,
    hτ₀, hfill.image Φ, hfill₀, hq.mapFraming hΦ, hq₀, rfl⟩

end Manifold

end
