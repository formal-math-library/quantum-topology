import Canon.GaussDiagram.Formula.Pairing
import Canon.Lemmas.SharedLemmas.Switch.LongKnot.GaussDiagram
import Canon.Lemmas.SharedLemmas.Switch.LongKnot.GeneralPosition
import Canon.Lemmas.GaussDiagram.Formula.ArrowDiagram
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy

/-!
# The Gauss diagram pairing for long knots

The proof reads the Gauss diagram of a regular long knot off the Gauss diagram of the plane diagram
of its closure.

## Main results

* `GaussDiagramFormula.gaussDiagram_pairing_longKnot_switched`.
-/

open Knot SharedLemmas.LongKnot

namespace GaussDiagramFormula

/-- **The Gauss diagram pairing for long knots.** Two based Gauss diagrams have the same arrow
diagram exactly when an order isomorphism of their ends keeps the arrows and their heads, and
there is then only one. For an arrow diagram `A` the pairing `⟨A, G⟩` is the coefficient of `A`
in the subdiagram sum of `G`, each signed version of `A` counted with the product of its signs,
and for a finite combination `∑ i, c i A i` it is `∑ i, c i ⟨A i, G⟩`. Every regular diagram
of a long knot has exactly one Gauss diagram, every long knot has a
diagram, and a pairing that does not depend on the diagram defines exactly one invariant.

Route: `BasedGaussDiagram.toArrowDiagram_eq_iff` and `BasedGaussDiagram.arrowPairing_single_eq_sum`
for the algebra; general position is `SharedLemmas.LongKnot.exists_isotopic_isRegular`, a shear along
a regular direction; the Gauss diagram of a regular long knot is that of the closed plane diagram,
cut open (`SharedLemmas.LongKnot.existsUnique_hasGaussDiagram`). -/
theorem gaussDiagram_pairing_longKnot_switched :
    (∀ D D' : BasedGaussDiagram, D.toArrowDiagram = D'.toArrowDiagram ↔
      ∃! σ : Fin (2 * D.arrows) ≃o Fin (2 * D'.arrows),
        (∀ i, σ (D.partner i) = D'.partner (σ i)) ∧ ∀ i, D'.isHead (σ i) = D.isHead i) ∧
    (∀ (A : WKnot.ArrowDiagram) (G : BasedGaussDiagram),
      BasedGaussDiagram.arrowPairing (Finsupp.single A 1) G =
        (BasedGaussDiagram.subdiagramMap (Finsupp.single G 1)).sum fun B c =>
          if B.toArrowDiagram = A then
            (∏ i ∈ Finset.univ.filter (fun i => B.isHead i = true), (B.sign i : ℤ)) * c
          else 0) ∧
    (∀ (m : ℕ) (c : Fin m → ℤ) (A : Fin m → WKnot.ArrowDiagram) (G : BasedGaussDiagram),
      BasedGaussDiagram.arrowPairing (∑ i, Finsupp.single (A i) (c i)) G =
        ∑ i, c i * BasedGaussDiagram.arrowPairing (Finsupp.single (A i) 1) G) ∧
    (∀ K : LongKnot, K.IsRegular → ∃! G : BasedGaussDiagram, K.HasGaussDiagram G) ∧
    (∀ K : LongKnot, ∃ K', K.Isotopic K' ∧ K'.IsRegular) ∧
    ∀ A : WKnot.ArrowDiagram →₀ ℤ,
      (∀ (K K' : LongKnot) (G G' : BasedGaussDiagram), K.Isotopic K' →
        K.HasGaussDiagram G → K'.HasGaussDiagram G' →
          BasedGaussDiagram.arrowPairing A G = BasedGaussDiagram.arrowPairing A G') →
      ∃! F : LongKnot → ℤ, (∀ K K', K.Isotopic K' → F K = F K') ∧
        ∀ K G, K.HasGaussDiagram G → F K = BasedGaussDiagram.arrowPairing A G := by
  refine ⟨BasedGaussDiagram.toArrowDiagram_eq_iff, BasedGaussDiagram.arrowPairing_single_eq_sum,
    fun m c A G => BasedGaussDiagram.arrowPairing_sum_single Finset.univ c A G,
    fun K hK => existsUnique_hasGaussDiagram hK, exists_isotopic_isRegular, fun A hA => ?_⟩
  choose D hD hreg using exists_isotopic_isRegular
  choose G hG using fun K => (existsUnique_hasGaussDiagram (hreg K)).exists
  refine ⟨fun K => BasedGaussDiagram.arrowPairing A (G K), ⟨fun K K' h => ?_, fun K G' hG' => ?_⟩,
    fun F ⟨hF, hFG⟩ => funext fun K => (hF _ _ (hD K)).trans (hFG _ _ (hG K))⟩
  · exact hA _ _ _ _ (((hD K).symm.trans h).trans (hD K')) (hG K) (hG K')
  · exact (hA _ _ _ _ (hD K) hG' (hG K)).symm

end GaussDiagramFormula
