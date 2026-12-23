import Canon.Models.Trefoil.R3.Statement

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.Ambient

open TrefoilR3
open Set Filter Topology
open scoped NNReal

/-- The local step: from the three pieces, for each parameter `u₀` of an isotopy and every
parameter `u` near it, some homeomorphism of `ℝ³` carries the knot at `u₀` to the knot at `u`. -/
theorem local_step (h1 : TrefoilR3.owed_biLipschitz) (h2 : TrefoilR3.owed_uniformC1)
    (h3 : TrefoilR3.owed_extension) (I : Set ℝ) (H : ℝ → Circle → ℝ³)
    (hK : ∀ u, IsRawKnot (H u)) (hH : IsRawFamily I H) :
    ∀ u₀ ∈ I, ∀ᶠ u in 𝓝[I] u₀,
      ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (H u₀ z) = H u z := by
  intro u₀ hu₀
  obtain ⟨c, hc, hbi⟩ := h1 (H u₀) (hK u₀)
  obtain ⟨η, hη, hclose⟩ := h2 I H hH u₀ hu₀ (c / 4) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun u hu huI => ?_⟩
  rw [Real.dist_eq] at hu
  have hinj : Function.Injective (H u₀) := (hK u₀).1
  let g : ℝ³ → ℝ³ := fun x =>
    H u (Function.invFun (H u₀) x) - H u₀ (Function.invFun (H u₀) x)
  have hg : ∀ z, g (H u₀ z) = H u z - H u₀ z := fun z => by
    simp only [g, Function.leftInverse_invFun hinj z]
  have hL : LipschitzOnWith (1 / 4) g (range (H u₀)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [hg, hg]
    have e1 := hclose u huI hu z w
    have e2 := hbi z w
    have e3 : (((1 / 4 : ℝ≥0)) : ℝ) = 1 / 4 := by norm_num
    rw [e3]
    nlinarith [dist_nonneg (x := z) (y := w)]
  have hsmall : (((1 / 4 : ℝ≥0)) : ℝ) * √3 < 1 := by
    have e3 : (((1 / 4 : ℝ≥0)) : ℝ) = 1 / 4 := by norm_num
    rw [e3]
    linarith [one_lt_sqrt3_lt_two.2]
  obtain ⟨ψ, hψ⟩ := h3 (range (H u₀)) g (1 / 4) hsmall hL
  refine ⟨ψ, fun z => ?_⟩
  rw [hψ _ (mem_range_self z), hg, add_sub_cancel]

/-- Propagation along the interval: if near each parameter the knots are carried to one another
by homeomorphisms of `ℝ³`, then the knot at the base is carried to the knot at every parameter. -/
theorem propagate (I : Set ℝ) (H : ℝ → Circle → ℝ³) (hH : IsRawFamily I H) {a : ℝ}
    (ha : a ∈ I)
    (hloc : ∀ u₀ ∈ I, ∀ᶠ u in 𝓝[I] u₀,
      ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (H u₀ z) = H u z) :
    ∀ b ∈ I, ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (H a z) = H b z := by
  intro b hb
  refine (hH.1.isPreconnected).induction₂
    (fun u v => ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (H u z) = H v z) hloc ?_ ?_ ha hb
  · rintro x y w - - - ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩
    exact ⟨ψ₁.trans ψ₂, fun z => by rw [Homeomorph.trans_apply, h₁, h₂]⟩
  · rintro x y - - ⟨ψ, hψ⟩
    exact ⟨ψ.symm, fun z => by rw [← hψ, Homeomorph.symm_apply_apply]⟩

/-- The ambient step from its pieces: isotopic knots are carried to one another by a
homeomorphism of `ℝ³`, given the bi-Lipschitz bound, the uniform closeness along an isotopy and
the extension of small Lipschitz maps. -/
theorem ambient_of_pieces : TrefoilR3.owed_ambient_of_pieces := by
  intro h1 h2 h3 f g ⟨I, H, hK, hH, ⟨a, ha, hfa⟩, b, hb, hgb⟩
  obtain ⟨ψ, hψ⟩ := propagate I H hH ha (local_step h1 h2 h3 I H hK hH) b hb
  refine ⟨ψ, fun z => ?_⟩
  have e := hψ z
  rw [hfa, hgb] at e
  exact e

end TrefoilR3.Ambient
