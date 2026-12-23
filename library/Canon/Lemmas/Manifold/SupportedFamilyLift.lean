/-
Lifting supported families to a product with a line.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lifting supported families to a product with a line

A family supported in `O ⊆ E` gives a family supported in `J ×ˢ O` whose stages keep the first
coordinate and act as the stages of the given family at height `0`.

## Main results

* `Manifold.IsSupportedFamily.exists_lift`.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The lift of a supported family.**  It keeps the first coordinate, agrees with the family at
first coordinate `0`, and at each point its stages are stages of the family. -/
theorem IsSupportedFamily.exists_lift {O : Set E} {Θ : ℝ → E → E} (h : IsSupportedFamily O Θ)
    {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    ∃ Ξ : ℝ → ℝ × E → ℝ × E, IsSupportedFamily (J ×ˢ O) Ξ ∧ (∀ t p, (Ξ t p).1 = p.1) ∧
      (∀ t z, Ξ t (0, z) = (0, Θ t z)) ∧ ∀ t p, ∃ r, (Ξ t p).2 = Θ r p.2 := by
  obtain ⟨ρ, hρ, -, hρ1, C₁, hC₁, hC₁J, hρ0⟩ :=
    exists_contDiff_eq_one_near (isCompact_singleton (x := (0 : ℝ))) hJ (singleton_subset_iff.2 h0)
  have hρ00 : ρ 0 = 1 := hρ1.self_of_nhdsSet 0 rfl
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := h
  have hsm : ∀ {g : ℝ → E → E}, ContDiff ℝ ∞ (uncurry g) →
      ContDiff ℝ ∞ (uncurry fun t (p : ℝ × E) => (p.1, g (ρ p.1 * t) p.2)) := fun {g} hg =>
    (contDiff_fst.comp contDiff_snd).prodMk (hg.comp
      (((hρ.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)))
  refine ⟨fun t p => (p.1, Θ (ρ p.1 * t) p.2), ⟨hsm h1, fun p => ?_,
      ⟨fun t p => (p.1, Θ' (ρ p.1 * t) p.2), hsm h3, fun t p => ?_⟩, C₁ ×ˢ C, hC₁.prod hC,
      prod_mono hC₁J hCO, fun t p hp => ?_⟩,
    fun t p => rfl, fun t z => ?_, fun t p => ⟨_, rfl⟩⟩
  · simp [h2]
  · simp [(h4 _ _).1, (h4 _ _).2]
  · rcases p with ⟨a, z⟩
    by_cases ha : a ∈ C₁
    · simp [hid _ z fun hz => hp ⟨ha, hz⟩]
    · simp [hρ0 a ha, h2]
  · simp [hρ00]

end Manifold
