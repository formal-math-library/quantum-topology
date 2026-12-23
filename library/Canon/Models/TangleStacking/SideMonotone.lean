import Canon.Models.TangleStacking.BandSide

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- Along the side `s = s₀` (`s₀ = 0` or `1`) a homeomorphism of the square that fixes the two end
edges is strictly increasing in `t`. -/
theorem side_strictMono (ρ : I × I ≃ₜ I × I) (h0 : ∀ s, ρ (0, s) = (0, s))
    (h1 : ∀ s, ρ (1, s) = (1, s)) {s₀ : I} (hs₀ : s₀ = 0 ∨ s₀ = 1) :
    StrictMono fun t : I => ((ρ (t, s₀)).1 : ℝ) := by
  have hside := side_of_ends ρ h0 h1 hs₀
  refine Continuous.strictMono_of_inj_boundedOrder (continuous_subtype_val.comp
    (continuous_fst.comp (ρ.continuous.comp (continuous_id.prodMk continuous_const)))) ?_ ?_
  · show ((ρ (0, s₀)).1 : ℝ) ≤ ((ρ (1, s₀)).1 : ℝ)
    rw [h0, h1]
    simp
  · intro t t' h
    have e : ρ (t, s₀) = ρ (t', s₀) := Prod.ext (Subtype.ext h) (by rw [hside, hside])
    exact congrArg Prod.fst (ρ.injective e)

end TangleStacking
