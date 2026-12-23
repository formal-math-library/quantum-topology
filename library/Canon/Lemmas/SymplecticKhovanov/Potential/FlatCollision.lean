/-
Vanishing cycles of a collision for the flat potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Critical
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Family
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Extension
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatCycles
import Canon.SymplecticKhovanov.Invariant.Potential

/-!
# Collisions for the flat potential

For the functions `|z|² / 4` the potential on a slice is the flat one, and the vanishing cycles of
the collision of the ends of an arc are those of the Hermitian metric.

## Main results

* `SymplecticKhovanov.slicePotential_flat`
* `KahlerPotential.isRelativeVanishingCycle_collision_iff`
* `KahlerPotential.isRelativeVanishingCycle_collision`
-/

open EmbeddedKahler Function Set SymplecticKhovanov FurtherTheory.SymplecticKhovanov
  SeidelSmith.Transport
open scoped ContDiff

variable {n : ℕ}

theorem SymplecticKhovanov.slicePotential_flat (n : ℕ) :
    slicePotential n (fun _ z => ‖z‖ ^ 2 / 4) = fun y => ‖y‖ ^ 2 / 4 := by
  funext y
  rw [slicePotential, ← Finset.sum_div, Submodule.coe_norm, EuclideanSpace.norm_sq_eq]

namespace KahlerPotential

/-- On the collision of the ends of an arc no line is lost. -/
theorem isRelativeVanishingCycle_collision_iff {δ : Fin (n + 1) → ℝ → ℂ}
    (h : IsCrossinglessMatching δ) {s₀ : ℝ} (h₀ : 0 ≤ s₀) {K V : Set (Slice (n + 1))} :
    IsRelativeVanishingCycle (fun y => ‖y‖ ^ 2 / 4) (fun s => fibre (n + 1) (collision δ s)) K s₀
        V ↔
      EmbeddedKahler.IsRelativeVanishingCycle (fun s => fibre (n + 1) (collision δ s)) K s₀ V := by
  refine isRelativeVanishingCycle_flat_iff.trans (and_iff_left_of_imp fun _ s hs y hy => ?_)
  have hn := Nat.le_add_left 1 n
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  have hO : ∀ t ∈ Ico s₀ 1, Injective (collision δ t) := fun t ht =>
    injective_collision h ⟨h₀.trans ht.1, ht.2⟩
  have hT := isTameFamily_fibreEquation hn
  obtain ⟨u, rfl, hu, k, hk, hlim⟩ := hy
  simp only [← level_fibreEquation hn] at hu ⊢
  rw [hT.isTransportLine_iff fun t ht => hO t ⟨hs.1.trans ht.1, ht.2⟩] at hu
  obtain ⟨u', hu', he⟩ := hT.exists_isLine_extension
    (hε.contDiff_collision.comp (contDiff_prodMk_right 0)) hs.1 hs.2 hO hu
  exact ⟨u', he ⟨le_rfl, hs.2⟩, (hT.isTransportLine_iff hO).2 hu'⟩

/-- **Compact sets in the singular locus of a collision have relative vanishing cycles** for the
flat potential, at all times. -/
theorem isRelativeVanishingCycle_collision {δ : Fin (n + 1) → ℝ → ℂ}
    (h : IsCrossinglessMatching δ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) {K : Set (Slice (n + 1))}
    (hK : IsCompact K) (hKl : K ⊆ lociPath δ 1) :
    IsRelativeVanishingCycle (fun y => ‖y‖ ^ 2 / 4) (fun s => fibre (n + 1) (collision δ s)) K s₀
      (EmbeddedKahler.vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s₀) := by
  have hl := level_fibreEquation (Nat.le_add_left 1 n)
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hV := (isTameFamily_fibreEquation (Nat.le_add_left 1 n)).isRelativeVanishingCycle hβ hs₀.2
    (fun s hs => injective_collision h ⟨hs₀.1.trans hs.1, hs.2⟩) hK fun k hk =>
      ⟨(hl (collision δ 1)).ge (mem_fibre_collision_one h (hKl hk)),
        not_surjective_slope_collision (hKl hk)⟩
  rw [isRelativeVanishingCycle_collision_iff h hs₀.1]
  simpa only [hl] using hV

end KahlerPotential
