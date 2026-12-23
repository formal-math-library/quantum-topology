/-
Lagrangians of matchings for the flat potential.
-/
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatCollision
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Matching

/-!
# Lagrangians of matchings for the flat potential

For the functions `|z|² / 4` the Lagrangians of a matching are those of the flat Kähler form.

## Main result

* `KahlerPotential.isMatchingLagrangian_flat_iff`
-/

open FurtherTheory.SymplecticKhovanov SymplecticKhovanov

namespace KahlerPotential

variable {n : ℕ}

/-- **The Lagrangians of a matching for the flat potential** are those of the flat Kähler form. -/
theorem isMatchingLagrangian_flat_iff {δ : Fin n → ℝ → ℂ} {L : Set (Slice n)} :
    IsMatchingLagrangian (fun _ z => ‖z‖ ^ 2 / 4) n δ L ↔
      SymplecticKhovanov.IsMatchingLagrangian n δ L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine and_congr_right fun h => ?_
    simp only [slicePotential_flat, isRescaledTransport_flat_iff, ih, norm_extendByZero]
    refine exists_congr fun L' => exists_congr fun c => exists_congr fun σ => exists_congr fun U =>
      exists_congr fun s₀ => exists_congr fun V => exists_congr fun c' => exists_congr fun σ' =>
      exists_congr fun U' => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun h₀ => and_congr_left fun _ =>
      isRelativeVanishingCycle_collision_iff h h₀

end KahlerPotential
