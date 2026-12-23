import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Gauge

/-!
# Closed braids: heights and independence of the label of the cut

The positions are a height function on the edges of a closed braid, and its coloured Jones
polynomial in colour `N` is the quantum integer times the state sum cut at any label below `N`.

## Main results

* `Canon.MelvinMorton.isHeight_closureDiagram`
* `Canon.MelvinMorton.exists_diagram_height_cut`
* `Canon.MelvinMorton.exists_diagram_spec_cutSeries`
-/

noncomputable section

open Finset

namespace Canon.MelvinMorton

open BraidWord

variable {n : ℕ}

/-- The positions are a height function on the edges of a closed braid. -/
theorem isHeight_closureDiagram (w : BraidWord n) :
    IsHeight w.closureDiagram fun v => ((visitPos w v : ℕ) : ℤ) := by
  intro (c : Fin w.length)
  have hnext : ∀ o, visitPos w (w.closureDiagram.nextVisit (c, o)) = visitPos w (c, !o) := fun o =>
    (congrArg (visitPos w) (nextVisit_closureDiagram w (c, o))).trans
      (visitPos_visitAt w (w.touches_nextCrossing (touches_visitPos w (c, !o))))
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun p : Fin n => ((p : ℕ) : ℤ)) (hnext true)
  · exact congrArg (fun p : Fin n => ((p : ℕ) : ℤ)) (hnext false)
  · show ((visitPos w (c, true) : ℕ) : ℤ) - ((visitPos w (c, false) : ℕ) : ℤ) =
      if (w.get c).2 then 1 else -1
    simp only [visitPos]
    cases (w.get c).2 <;> simp [BraidGroup.left, BraidGroup.right]

/-- Every knot has a diagram with a height function whose coloured Jones polynomials are quantum
integers times the state sums cut at any label below the colour. -/
theorem exists_diagram_height_cut (K : Knot) :
    ∃ (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)
      (p : Fin D.numCrossings × Bool → ℤ), D.Represents K.1 ∧ IsHeight D p ∧
        Even (D.writhe + ∑ v ∈ univ.erase v₀, s v) ∧
        ∀ N a : ℕ, a < N → D.coloredJones N = bracketQInt N *
          ∑ l ∈ labelBox D v₀ a N,
            colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l := by
  obtain ⟨n, w, hn, hasc, hw⟩ := exists_isAscending_represents K
  have hK : w.closureDiagram.IsKnotDiagram := hw.isKnotDiagram_iff.2 K.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht := isTouched_of_isKnotDiagram hn hK
  refine ⟨w.closureDiagram, axisTurning w, edgeAt ht 0 ⟨0, Nat.succ_pos m⟩, _, hw,
    isHeight_closureDiagram w, ?_, fun N a ha => ?_⟩
  · have h := sum_erase_axisTurning w ht
    exact h ▸ even_writhe_sub hK
  · exact coloredJones_closureDiagram hn hK
      (fun j => kauffmanBracket_cable_closureDiagram ht (Nat.succ_pos m) hasc j) ⟨a, ha⟩

/-- Every knot has a diagram whose coloured Jones polynomials are quantum integers times cut
state sums. -/
theorem exists_diagram_coloredJones_eq (K : Knot) :
    ∃ (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool),
      D.Represents K.1 ∧ ∀ N : ℕ, 1 ≤ N → D.coloredJones N = bracketQInt N *
        ∑ l ∈ cutBox D v₀ N,
          colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l := by
  obtain ⟨D, s, v₀, -, hD, -, -, h⟩ := exists_diagram_height_cut K
  exact ⟨D, s, v₀, hD, fun N hN => h N 0 hN⟩

/-- Every knot has a diagram whose reduced series are the specialisations of its cut state sum. -/
theorem exists_diagram_spec_cutSeries (K : Knot) :
    ∃ (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool),
      D.Represents K.1 ∧
        ∀ N : ℕ, 1 ≤ N → D.reducedColoredJonesSeries N = spec N (cutSeries D s v₀) := by
  obtain ⟨D, s, v₀, hD, h⟩ := exists_diagram_coloredJones_eq K
  exact ⟨D, s, v₀, hD, fun N hN =>
    reducedColoredJonesSeries_eq_spec (hD.isKnotDiagram_iff.2 K.2) hN (h N hN)⟩

end Canon.MelvinMorton

end
