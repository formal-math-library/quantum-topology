/-
The diagram on one strand with a given word.
-/
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.Monoid
import Canon.Published3.ChordDiagram.StrandWord

/-!
# The diagram on one strand with a given word

* `cutDiagram_eq_strandWordDiagram`: for a word in which every letter occurs twice the diagram
  cut from a circle is the chord diagram of the word.
-/

namespace Published3.Links.CutWord

open StrandChord

/-- For a word in which every letter that occurs, occurs exactly twice, the diagram cut from a
circle is the chord diagram of the word on the single strand. -/
theorem cutDiagram_eq_strandWordDiagram (W : List ℕ) (hW : ∀ a ∈ W, W.count a = 2) :
    cutDiagram W = strandWordDiagram (0 : Fin 1) W hW := by
  have h : (StrandChord.wordChords W).image
      (Sym2.map (Raw.reheight fun _ i => W.length - 1 - i)) =
      (strandWordDiagram (0 : Fin 1) W hW).chords := by
    ext c
    simp only [Finset.mem_image, mem_wordChords, strandWordDiagram, Published3.wordChords,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_reverse, Prod.exists]
    constructor
    · rintro ⟨_, ⟨i, j, hij, hj, he, rfl⟩, rfl⟩
      refine ⟨W.length - 1 - j, W.length - 1 - i, ⟨⟨by omega, by omega⟩, by omega, ?_⟩,
        Sym2.eq_swap⟩
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
        show W.length - 1 - (W.length - 1 - j) = j by omega,
        show W.length - 1 - (W.length - 1 - i) = i by omega, he]
    · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij, he⟩, rfl⟩
      rw [List.getElem?_reverse hi, List.getElem?_reverse hj] at he
      refine ⟨_, ⟨W.length - 1 - j, W.length - 1 - i, by omega, by omega, he.symm, rfl⟩, ?_⟩
      show s(((0 : Fin 1), W.length - 1 - (W.length - 1 - j)),
        ((0 : Fin 1), W.length - 1 - (W.length - 1 - i))) = _
      rw [show W.length - 1 - (W.length - 1 - j) = j by omega,
        show W.length - 1 - (W.length - 1 - i) = i by omega]
      exact Sym2.eq_swap
  rw [cutDiagram, h, Diagram.ofRaw_chords]

end Published3.Links.CutWord
