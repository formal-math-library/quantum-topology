/-
Strictly local evolutions of commuting interactions.
-/
import Canon.Lemmas.LatticeDynamics.Generator
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.Lattice.LimitGroundState

/-!
# Strictly local dynamics of commuting terms

When the terms of an interaction commute, the evolution of a local element by the Hamiltonian of
a volume is its evolution by the terms that meet its sites.  So it does not depend on a large
volume.

* `CommutingProjector.heisenberg_sum_eq_of_commute`: only the terms near the element act.
* `Quantum.Lattice.IsQuasiLocalAlgebra.heisenberg_volumeHamiltonian_eq`: the volume does not
  matter.
* `CommutingProjector.near_origin_of_overlap`: neighbourhoods of sets crossing two perpendicular
  lines overlap only near the origin.
-/

open Finset LatticeDynamics Filter Topology

namespace CommutingProjector

variable {A : Type*} [CStarAlgebra A]

/-- Terms that commute with the others and with the element can be dropped from the sum that
evolves the element. -/
theorem heisenberg_sum_eq_of_commute {κ : Type*} [DecidableEq κ] {h : κ → A}
    (hc : ∀ i j, Commute (h i) (h j)) {s s' : Finset κ} (hsub : s' ⊆ s) {a : A}
    (ha : ∀ i ∈ s, i ∉ s' → Commute (h i) a) (t : ℝ) :
    heisenberg (∑ i ∈ s, h i) t a = heisenberg (∑ i ∈ s', h i) t a := by
  rw [← sum_sdiff hsub, add_comm, heisenberg_add_charge (Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ => hc i j), heisenberg_eq_self (Commute.sum_left _ _ _ fun i hi =>
      ha i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2)]

section Geometry

variable {V : Type*} (c : V → ℤ) {r : ℤ}

/-- A set of diameter at most `r` with sites on both sides of a line lies within `r` of it. -/
theorem abs_le_of_crossing {Z : Finset V} (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, |c x - c y| ≤ r)
    (hpos : ∃ x ∈ Z, 0 ≤ c x) (hneg : ∃ x ∈ Z, c x < 0) : ∀ x ∈ Z, |c x| ≤ r := by
  obtain ⟨u, hu, hu'⟩ := hpos
  obtain ⟨w, hw, hw'⟩ := hneg
  intro x hx
  have h1 := abs_le.1 (hdiam x hx u hu)
  have h2 := abs_le.1 (hdiam x hx w hw)
  exact abs_le.2 ⟨by omega, by omega⟩

/-- **Only the origin.** If `Z` crosses the line `c₁ = 0` and `W` the line `c₂ = 0`, both of
diameter at most `r`, and a site is within `r` of both, then both lie in the box of radius
`4 r` about the origin. -/
theorem near_origin_of_overlap (c₁ c₂ : V → ℤ) (hr : 0 ≤ r) {Z W : Finset V}
    (hZ₁ : ∀ x ∈ Z, ∀ y ∈ Z, |c₁ x - c₁ y| ≤ r) (hZ₂ : ∀ x ∈ Z, ∀ y ∈ Z, |c₂ x - c₂ y| ≤ r)
    (hW₁ : ∀ x ∈ W, ∀ y ∈ W, |c₁ x - c₁ y| ≤ r) (hW₂ : ∀ x ∈ W, ∀ y ∈ W, |c₂ x - c₂ y| ≤ r)
    (hZpos : ∃ x ∈ Z, 0 ≤ c₁ x) (hZneg : ∃ x ∈ Z, c₁ x < 0)
    (hWpos : ∃ x ∈ W, 0 ≤ c₂ x) (hWneg : ∃ x ∈ W, c₂ x < 0) {u : V}
    (huZ : ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r)
    (huW : ∃ w ∈ W, |c₁ u - c₁ w| ≤ r ∧ |c₂ u - c₂ w| ≤ r) :
    (∀ x ∈ Z, |c₁ x| ≤ 4 * r ∧ |c₂ x| ≤ 4 * r) ∧ ∀ x ∈ W, |c₁ x| ≤ 4 * r ∧ |c₂ x| ≤ 4 * r := by
  have hZ := abs_le_of_crossing c₁ hZ₁ hZpos hZneg
  have hW := abs_le_of_crossing c₂ hW₂ hWpos hWneg
  obtain ⟨z, hz, hz₁, hz₂⟩ := huZ
  obtain ⟨w, hw, hw₁, hw₂⟩ := huW
  rw [abs_le] at hz₁ hz₂ hw₁ hw₂
  have h1 := abs_le.1 (hZ z hz)
  have h2 := abs_le.1 (hW w hw)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h3 := abs_le.1 (hZ₂ x hx z hz)
    exact ⟨(hZ x hx).trans (by omega), abs_le.2 ⟨by omega, by omega⟩⟩
  · have h3 := abs_le.1 (hW₁ x hx w hw)
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, (hW x hx).trans (by omega)⟩

end Geometry

end CommutingProjector

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X}
  (hc : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y)))
include hι hc

/-- **The volume does not matter.** For commuting terms the evolution of a local element by a
volume containing the terms that meet it is that by any of these volumes. -/
theorem heisenberg_volumeHamiltonian_eq {Z N Λ : Finset V}
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) (hΛ : N ⊆ Λ)
    (a : VolumeOp d Z) (t : ℝ) :
    heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t (ι Z a) =
      heisenberg (ι N (volumeHamiltonian Φ N)) t (ι Z a) := by
  rw [hι.apply_volumeHamiltonian, hι.apply_volumeHamiltonian]
  refine CommutingProjector.heisenberg_sum_eq_of_commute hc (powerset_mono.2 hΛ)
    (fun Y _ hY => ?_) t
  by_cases hd : Disjoint Y Z
  · exact hι.commute_apply hd _ _
  · rw [hN Y hd fun h => hY (mem_powerset.2 h), map_zero]
    exact Commute.zero_left _

/-- The evolutions of a local element by growing volumes converge, being eventually constant. -/
theorem tendsto_heisenberg_volumeHamiltonian {Z N : Finset V}
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) (a : VolumeOp d Z) (t : ℝ) :
    Tendsto (fun Λ => heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t (ι Z a)) atTop
      (𝓝 (heisenberg (ι N (volumeHamiltonian Φ N)) t (ι Z a))) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun _ hΛ =>
    (hι.heisenberg_volumeHamiltonian_eq hc hN hΛ a t).symm)

end Quantum.Lattice.IsQuasiLocalAlgebra
