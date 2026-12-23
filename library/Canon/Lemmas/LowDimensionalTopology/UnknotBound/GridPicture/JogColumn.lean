/-
A jog between neighbouring columns does not change the picture.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Jog
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.PictureTransposed

/-!
# Jogs between columns

* `LowDimensionalTopology.transposed_transposed`: transposing twice gives back the diagram.
* `LowDimensionalTopology.GridPicture.IsJogColumn`: a short horizontal part between neighbouring columns.
* `LowDimensionalTopology.GridPicture.IsJogColumn.planeIsotopic`: it does not change the picture.
-/

open Real Set Grid.RoundStair

namespace LowDimensionalTopology

open Diagram Diagram.PlaneDiagram in
/-- Transposing twice gives back the diagram. -/
theorem transposed_transposed {n : ℕ} (D : PlaneDiagram n) : transposed (transposed D) = D := by
  refine PlaneDiagram.ext (fun i t => ?_) fun i s => ?_
  · rw [transposed_apply, transposed_apply, planeSwap_apply, planeSwap_apply]
    ext k
    fin_cases k <;> simp
  · rw [transposed_isOver_iff, transposed_isOver_iff]
    constructor
    · rintro ⟨⟨j, t, h, hne⟩, ho⟩
      by_contra hn
      exact ho ⟨⟨j, t, (transposed_apply_eq_iff D).1 h, hne⟩, hn⟩
    · intro ho
      obtain ⟨j, t, h, hne⟩ := D.isOver_crossing ho
      exact ⟨⟨j, t, (transposed_apply_eq_iff D).2 h, hne⟩, fun g => g.2 ho⟩

namespace GridPicture

variable {n : ℕ} {K Ko : ℝ} {a b lev a' b' lev' : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- The horizontal part `n - 1` of the data of period `n + 1` is a jog: its two columns are
neighbours and its row is between the rows at the other ends of the parts before and after it. -/
structure IsJogColumn (n : ℕ) (K : ℝ) (a' b' : ℤ → ℝ) : Prop where
  two_le : 2 ≤ n
  corners : IsCorners (n + 1) K a' b'
  between : Strictly (b' n) (b' (n - 1)) (b' 0)
  no_col : ∀ q : ℤ, 0 ≤ q → q + 1 < n → ¬ Strictly (a' q) (a' (n - 1)) (a' n)

namespace IsJogColumn

/-- **A jog between columns does not change the picture.**  The merged vertical part keeps the
column of the part after the jog. -/
theorem planeIsotopic (h : IsJogColumn n K a' b') (ho : IsCorners n Ko a b)
    (ha : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n →
      (a q < a q' ↔ a' (if q + 1 = n then n else q) < a' (if q' + 1 = n then n else q')))
    (hb : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n → (b q < b q' ↔ b' q < b' q'))
    (hD : IsPicture n a b lev D) (hD' : IsPicture (n + 1) a' b' lev' D')
    (hlev : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * n - 2 → lev' m = lev m)
    (hlev₁ : lev' (2 * n) = lev (2 * n - 2)) (hlev₂ : lev' (2 * n + 1) = lev (2 * n - 1)) :
    D.PlaneIsotopic D' := by
  obtain ⟨E, hE, hiso⟩ := hD.exists_transposed
  obtain ⟨E', hE', hiso'⟩ := hD'.exists_transposed
  obtain ⟨-, -, -, -, -, -, -, hl, -, -⟩ := id hD
  obtain ⟨-, -, -, -, -, -, -, hl', -, -⟩ := id hD'
  have h2 := h.two_le
  have wrap : a (-1) = a (n - 1) ∧ a' (-1) = a' n ∧ lev (-1) = lev (2 * n - 1) ∧
      lev' (-1) = lev' (2 * n + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ho.periodic_fst (-1)]; congr 1
    · rw [← h.corners.periodic_fst (-1)]; congr 1; omega
    · rw [← hl.periodic (-1)]; congr 1
    · rw [← hl'.periodic (-1)]; congr 1; omega
  have hJ : IsJog n K b' fun q => a' (q - 1) := by
    refine ⟨h2, h.corners.symm, h.between, fun q q0 q1 => ?_⟩
    rw [show (0 : ℤ) - 1 = -1 by norm_num, wrap.2.1]
    exact h.no_col (q - 1) (by omega) (by omega)
  have key := hJ.planeIsotopic ho.symm hb (fun q q' q0 q1 q0' q1' => ?_) hE hE'
    (fun m m0 m1 => ?_) ?_
  · have := planeIsotopic_transposed ((hiso.trans key).trans hiso'.symm)
    rwa [transposed_transposed, transposed_transposed] at this
  · have red : ∀ r : ℤ, 0 ≤ r → r < n → ∃ r' : ℤ, 0 ≤ r' ∧ r' < n ∧ a (r - 1) = a r' ∧
        a' (r - 1) = a' (if r' + 1 = n then n else r') := by
      intro r r0 r1
      rcases eq_or_ne r 0 with rfl | g
      · refine ⟨n - 1, by omega, by omega, wrap.1, ?_⟩
        rw [if_pos (by ring)]
        exact wrap.2.1
      · exact ⟨r - 1, by omega, by omega, rfl, by rw [if_neg (by omega)]⟩
    obtain ⟨r, r0, r1, e, e'⟩ := red q q0 q1
    obtain ⟨r', r0', r1', f, f'⟩ := red q' q0' q1'
    rw [e, e', f, f']
    exact ha r r' r0 r1 r0' r1'
  · simp only [transposedLevels, neg_inj]
    rcases eq_or_ne m 0 with rfl | g
    · rw [show (0 : ℤ) - 1 = -1 by norm_num, wrap.2.2.1, wrap.2.2.2, hlev₂]
    · exact hlev (m - 1) (by omega) (by omega)
  · simp only [transposedLevels, neg_inj, add_sub_cancel_right]
    rw [hlev₁, show 2 * (n : ℤ) - 1 - 1 = 2 * n - 2 by ring]

end IsJogColumn

end GridPicture

end LowDimensionalTopology
