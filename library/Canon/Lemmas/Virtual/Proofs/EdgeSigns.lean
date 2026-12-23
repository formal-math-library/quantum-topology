import Canon.Lemmas.RibbonGraph.OppositeSigns
import Canon.Virtual.ChmutovPak.Proofs

/-!
# The signs of the edges of the ribbon graph of a virtual link diagram

The formula of Chmutov and Pak determines the sign rule: with the opposite signs of all edges it
gives the bracket with `A` and `B` exchanged.

## Main result

* `Virtual.LinkDiagram.bracketABd_swap_eq_signedBollobasRiordan_compl`
-/

namespace Virtual.LinkDiagram

/-- **The sign rule of the edges is the one of the theorem of Chmutov and Pak.**  With the opposite
signs the right side of their formula is the bracket `[D](B, A, d)`, in which `A` and `B` are
exchanged. -/
theorem bracketABd_swap_eq_signedBollobasRiordan_compl (D : LinkDiagram) {χ : D.code.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    (D.bracketABd.coeff.sum fun e m =>
        (m : K) * ((b ^ 2) ^ e.1.1 * (a ^ 2) ^ e.1.2 * (c ^ 2) ^ e.2)) =
      (a ^ 2) ^ (D.ribbonGraph χ hχ).underlyingGraph.rank Set.univ *
        (b ^ 2) ^ (D.ribbonGraph χ hχ).underlyingGraph.nullity Set.univ *
        (c ^ 2) ^ (((D.ribbonGraph χ hχ).underlyingGraph.numComponentsB : ℤ) - 1) *
        (((D.ribbonGraph χ hχ).signedBollobasRiordan (D.negativeEdges χ hχ)ᶜ).coeff.sum fun e m =>
          (m : K) * ((b * c / a) ^ e.1.1 * (a * c / b) ^ e.1.2 * (1 / c ^ 2) ^ e.2)) := by
  rw [mul_right_comm, (D.ribbonGraph χ hχ).signedBollobasRiordan_compl _ ha hb hc,
    ← mul_right_comm]
  exact bracketABd_eq_signedBollobasRiordan_proved D χ hχ K b a c hb ha hc

end Virtual.LinkDiagram
