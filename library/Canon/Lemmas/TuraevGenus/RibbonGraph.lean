/-
The all-A ribbon graph of a diagram code, counted through the states of the code.
-/
import Canon.Diagram.TuraevGenus.Genus
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.AllARibbonGraph
import Canon.Lemmas.StateCircles.ComponentsUniv

/-!
# The all-A ribbon graph and the Turaev genus

The whole all-`A` ribbon graph, read through the all-`B` state.

* `Diagram.PD.genus_allARibbonGraph`: the genus is the Turaev genus, for every code.
* `Diagram.PD.two_mul_turaevGenus`, `Diagram.PD.turaevGenus_nonneg`: the Turaev genus is an
  integer `≥ 0`, half of `2 k + c - s_A - s_B`.
-/

namespace Diagram

namespace PD

variable (D : PD) {χ : D.Dart → Bool}

/-- Every code has a checkerboard colouring. -/
theorem exists_isCheckerboardColouring : ∃ χ : D.Dart → Bool, D.IsCheckerboardColouring χ := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  exact ⟨χ, h1, h2⟩

/-- The all-`A` ribbon graph has one component for each piece of the diagram. -/
theorem numComponentsOn_univ_allARibbonGraph (hχ : D.IsCheckerboardColouring χ) :
    (D.allARibbonGraph χ hχ).numComponentsOn Set.univ = D.numPieces + D.loops := by
  rw [numComponentsOn_allARibbonGraph hχ Set.univ Finset.univ (by simp),
    StateCircles.numComponentsB_univ, StateCircles.connSetoid_comm, D.card_connSetoid]

/-- The all-`A` ribbon graph of a connected diagram is connected. -/
theorem IsConnected.numComponentsB_allARibbonGraph {D : PD} {χ : D.Dart → Bool}
    (hC : D.IsConnected) (hχ : D.IsCheckerboardColouring χ) :
    (D.allARibbonGraph χ hχ).underlyingGraph.numComponentsB = 1 := by
  rw [numComponentsB_underlyingGraph_allARibbonGraph, ← numComponentsOn_allARibbonGraph hχ
      Set.univ Finset.univ (by simp), D.numComponentsOn_univ_allARibbonGraph hχ,
    D.isConnected_iff_numPieces_add_loops.1 hC]

/-- The all-`A` and all-`B` circles together are as many as the crossings, up to an even
number. -/
theorem exists_numCircles_add_eq :
    ∃ g : ℕ, D.numCircles (fun _ => false) + D.numCircles (fun _ => true) + 2 * g =
      D.numCrossings + 2 * (D.numPieces + D.loops) := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  set TA := Finset.univ.filter fun c => D.checkerState χ c = true
  set TB := Finset.univ.filter fun c => D.checkerState χ c = false
  have eA := numCircles_checkerFlip h1 h2 TA
  have eB := numCircles_checkerFlip h1 h2 TB
  have fa : D.checkerFlip χ TA = fun _ => false := by
    funext c; cases h : D.checkerState χ c <;> simp [checkerFlip, TA, h]
  have fb : D.checkerFlip χ TB = fun _ => true := by
    funext c; cases h : D.checkerState χ c <;> simp [checkerFlip, TB, h]
  rw [fa] at eA
  rw [fb] at eB
  have hsum : TA.card + TB.card = D.numCrossings := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
      (fun c => D.checkerState χ c = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [TA, TB] using h
  have hle := D.numCircles_add_numCircles_le
  exact ⟨(D.numCrossings + 2 * (D.numPieces + D.loops) -
    (D.numCircles (fun _ => false) + D.numCircles (fun _ => true))) / 2, by omega⟩

/-- Twice the Turaev genus is `2 k + c - s_A - s_B`. -/
theorem two_mul_turaevGenus :
    2 * D.turaevGenus = 2 * ((D.numPieces : ℤ) + D.loops) + D.numCrossings -
      D.numCircles (fun _ => false) - D.numCircles (fun _ => true) := by
  obtain ⟨g, hg⟩ := D.exists_numCircles_add_eq
  unfold turaevGenus
  omega

/-- For a connected diagram twice the Turaev genus is `2 + c - s_A - s_B`. -/
theorem IsConnected.two_mul_turaevGenus {D : PD} (hC : D.IsConnected) :
    2 * D.turaevGenus = 2 + (D.numCrossings : ℤ) - D.numCircles (fun _ => false) -
      D.numCircles (fun _ => true) := by
  have h := D.two_mul_turaevGenus
  have h1 := D.isConnected_iff_numPieces_add_loops.1 hC
  omega

/-- The Turaev genus is not negative. -/
theorem turaevGenus_nonneg : 0 ≤ D.turaevGenus := by
  have h := D.two_mul_turaevGenus
  have hle := D.numCircles_add_numCircles_le
  omega

/-- For a connected diagram the Turaev genus vanishes exactly when `s_A + s_B = c + 2`. -/
theorem IsConnected.turaevGenus_eq_zero_iff_numCircles {D : PD} (hC : D.IsConnected) :
    D.turaevGenus = 0 ↔
      D.numCircles (fun _ => false) + D.numCircles (fun _ => true) = D.numCrossings + 2 := by
  have h := hC.two_mul_turaevGenus
  omega

/-- **The genus of the all-`A` ribbon graph is the Turaev genus.** -/
theorem genus_allARibbonGraph (hχ : D.IsCheckerboardColouring χ) :
    ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus := by
  obtain ⟨e, -⟩ := exists_allARibbonGraph_edgeEquiv hχ
  have hE : Nat.card (D.allARibbonGraph χ hχ).Edge = D.numCrossings := by
    rw [Nat.card_congr e, Nat.card_fin]
  have hb : (D.allARibbonGraph χ hχ).numBoundary Set.univ = D.numCircles fun _ => true := by
    rw [numBoundary_allARibbonGraph hχ Set.univ Finset.univ (by simp)]
    simp
  have hV : Nat.card (D.Circle fun _ => false) = D.numCircles fun _ => false := by
    rw [Nat.card_eq_fintype_card, card_circle]
  unfold Combinatorics.RibbonGraph.genus
  rw [D.numComponentsOn_univ_allARibbonGraph hχ, hE, hb, hV]
  obtain ⟨g, hg⟩ := D.exists_numCircles_add_eq
  have h := D.two_mul_turaevGenus
  omega

end PD

end Diagram
