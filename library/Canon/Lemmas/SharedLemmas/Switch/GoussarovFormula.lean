import Canon.GaussDiagram.Formula.Pairing
import Canon.Lemmas.SharedLemmas.Switch.DescendingDrawing.Value
import Canon.Lemmas.GaussDiagram.Goussarov.Formula
import Canon.Lemmas.GaussDiagram.Goussarov.Singular

/-!
# Goussarov's theorem

Finite type invariants of long knots are given by Gauss diagram formulas.  A drawing with more
chords than the order of an invariant is a diagram of a singular long knot
(`Knot.SingularLongKnot`), on which the invariant vanishes.  Descending drawings with one chord
diagram have one value, since the long knots that resolve them are isotopic.

## Main results

* `GaussDiagramFormula.exists_pairing_eq_of_isVassilievOfOrderLE_switched`.
-/

open Knot

namespace GaussDiagramFormula

/-- **Goussarov's theorem.** For every integer-valued invariant `v` of long knots of order at
most `n` there is a finite integer combination `A` of based Gauss diagrams with at most `n`
arrows each such that, for every long knot `K` and every generic diagram of it, with Gauss
diagram `G`, one has `v K = ⟨A, G⟩`. -/
theorem exists_pairing_eq_of_isVassilievOfOrderLE_switched (n : ℕ) (v : LongKnot → ℤ)
    (hv : LongKnot.IsVassilievOfOrderLE n v) :
    ∃ A : BasedGaussDiagram.ZGD, (∀ B ∈ A.support, B.arrows ≤ n) ∧
      ∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        v K = BasedGaussDiagram.pairing A G := by
  let θ : GaussWord.Theory ℤ :=
    { n := n
      Realization := GaussWord.Drawing
      word := GaussWord.Drawing.word
      value := fun d => d.value v
      exists_skein := fun d _ _ _ e _ hk hn => d.exists_skein hv.1 e hk hn
      exists_finger := fun d _ _ _ _ _ _ _ _ h h₁ h₂ hb =>
        d.exists_finger hv.1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h₁ h₂ hb
      value_descending := fun _ _ _ _ h h' hr =>
        SharedLemmas.DescendingDrawing.value_eq hv.1 h h' hr
      value_eq_zero := fun d _ hn => d.value_eq_zero hv hn }
  obtain ⟨A, hA, hf⟩ := θ.exists_formula
  refine ⟨A, hA, fun K K' G hK hG => ?_⟩
  obtain ⟨d, hw, hd⟩ := GaussWord.Drawing.exists_ofKnot hv.1 hG
  rw [hv.1 K K' hK, ← hd]
  exact hf d G hw

end GaussDiagramFormula
