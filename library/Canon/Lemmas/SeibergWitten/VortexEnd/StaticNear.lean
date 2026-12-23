/-
Constant solutions near a surface that does not move are near explicit pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticLines
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit

/-!
# Constant solutions near explicit pairs

## Main result

* `SeibergWitten.VortexEnd.StillSet.LineStart.IsStatic.isNearExplicit`: the constant solutions of
  explicit pairs that do not move are near these pairs, in the same gauge.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexEnd

/-- **Constant solutions are near their explicit pairs**, in the same gauge, if these do not
move. -/
theorem StillSet.LineStart.IsStatic.isNearExplicit {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} {N : StillSet he u J} {f : ℂ → ℝ}
    {ε : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
    {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
    {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
    {z : ℝ → ℝ → MonopoleFloer.Field Y}
    {s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z} (h : s.IsStatic)
    (hτ : s.τ' ≤ 1 / 2048) {l : Y → Fin 3 → ℝ} (hw : ∀ r t, w r t = r • l) :
    IsNearExplicit he u l (s.A · 0) (s.φ · 0) fun ρ => y (ρ ^ 2) := by
  refine ⟨s.K, s.τ, s.τ', s.τ_pos, s.τ_le, hτ, ?_⟩
  filter_upwards [s.eventually_isNearbyLine, s.eventually_isNearbyEnd] with ρ ⟨_, _, h1⟩ h2
  obtain ⟨-, h3, h4⟩ := h2 _ (.inr rfl)
  simp only [hw, (h.plane_eq ρ (ρ ^ s.τ)).1, (h.plane_eq ρ (ρ ^ s.τ)).2, (h.pair_eq ρ (ρ ^ s.τ)).1,
    (h.pair_eq ρ (ρ ^ s.τ)).2.1, h.variation_eq] at h3 h4
  refine ⟨s.unit ρ 0, s.plane ρ 0, s.X ρ 0, h3, ?_, h4⟩
  have h5 := h1.isSlowlySmall
  rwa [funext fun t => (h.plane_eq ρ t).1, funext fun t => (h.plane_eq ρ t).2,
    funext fun t => (h.pair_eq ρ t).2.2] at h5

end SeibergWitten.VortexEnd
