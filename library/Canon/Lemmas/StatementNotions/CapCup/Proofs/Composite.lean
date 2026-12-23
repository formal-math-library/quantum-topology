/-
The cobordism that caps a pair off and bears it anew is a composite of two annuli.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BornFactor

/-!
# The cobordism `⌣ ∘ ⌢` as a composite

In every lasagna theory the cobordism `⌣ ∘ ⌢` of a pair of parallels acts as the annulus `⌢` that
ends on the pair, followed by the annulus `⌣` that the pair begins with.

## Main results

* `StatementNotions.exists_totalMap_capCup_eq_comp`
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.Shape Metric Set

noncomputable section

namespace StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {R : Type} [CommRing R] {N : ℕ}

/-- **`⌣ ∘ ⌢` is the composite of `⌢` and `⌣`.**  There are cobordisms `C` and `B` between the cable
with the pair and the cable without it: `C` is the annulus over an arc from one parallel of the pair
to the other, and `B` is such an annulus in the other direction, each with the cylinders of the
other parallels.  In every theory the cobordism acts as `C` and then `B`. -/
theorem exists_totalMap_capCup_eq_comp (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (i : Fin m) :
    ∃ (C : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T k))
      (B : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i))),
      C.surface.HasShape T
        (strands k (constPath k) (Icc (8 / 11) 1) ∪ arc i (cappedCurve k i) (Icc 0 1)) ∧
      B.surface.HasShape T
        (strands k (constPath k) (Icc (11 / 16) 1) ∪ arc i (bornBack k i) (Icc 0 1)) ∧
      ∀ (A : Theory.{0} R N) (E : Diagram (fun _ : Unit => cable T (addPair k i))
        (cable T (addPair k i))), IsCapCup T i E → A.totalMap E = A.totalMap B ∘ₗ A.totalMap C := by
  obtain ⟨C, hCb, hC⟩ := exists_cappedDiagram k i T
  obtain ⟨B, hBb, hB⟩ := exists_bornDiagram k i T
  obtain ⟨E₀, -, -, -, ⟨hE₀, hE₀b, sE₀⟩, -⟩ := exists_capCupLayers T k i
  refine ⟨C, B, hC, hB, fun A E h => (h.totalMap_eq A hE₀).trans ?_⟩
  refine A.totalMap_comp C B E₀ hCb hBb (fun x => by rw [hE₀b]; norm_num) hC hB sE₀ ?_
  have e : capCupCurve k i (.inr false) =
      fun u => (11 / 16 * (cappedCurve k i u).1, (cappedCurve k i u).2) := funext fun u =>
    Prod.ext (by simp only [cappedCurve, capCupCurve]; ring) rfl
  rw [ofCurves_capCup, e, scale_union, scale_strands_const k (by norm_num),
    scale_arc _ _ _ _ (differentiable_curves k i).1, ← strands_Icc_union k (w := constPath k)
      (show (1 / 2 : ℝ) ≤ 11 / 16 by norm_num) (show (11 / 16 : ℝ) ≤ 1 by norm_num)]
  norm_num
  ac_rfl

end StatementNotions

end
