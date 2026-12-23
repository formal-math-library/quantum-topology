/-
The short-circuit closure of pure braids with its blackboard framing: the closure of the trivial
braid, and the stabilization.
-/
import Canon.Tangle.ShortCircuit
import Canon.Lemmas.Tangle.ColouredBraidStab
import Canon.Lemmas.Braid.StablePure

/-!
# The framed short-circuit closure and the stabilization

The closure of the trivial braid, with its blackboard framing, is the trivial framed string link:
the zigzag of each component is pulled straight. Adding `2m` straight strands after the last
strand of a pure braid on `(2k + 1)m` strands, which makes one more bend in each component, does
not change its closure. The same holds for the iterated stabilizations, so that the closures of
the pure braids on `m`, `3m`, `5m`, … strands are one map on their union.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The short-circuit closure of a pure braid is the braid, drawn on the word of a zigzag,
between the lower and the upper arcs of the zigzag. -/
theorem framedShortCircuitClosure_eq (m k : ℕ) (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    framedShortCircuitClosure m k β =
      Pivotal.zigzagCups (of (List.replicate m true)) (of (List.replicate m true))ᘁ k ≫
        colouredBraid (shortCircuitWord m k) (length_shortCircuitWord m k) β ≫
        Pivotal.zigzagCaps (of (List.replicate m true)) (of (List.replicate m true))ᘁ k :=
  rfl

/-- The short-circuit closure of the trivial braid is the trivial string link: the zigzag of
each component is pulled straight. -/
theorem framedShortCircuitClosure_one (m k : ℕ) :
    framedShortCircuitClosure m k 1 = 𝟙 (of (List.replicate m true)) := by
  rw [framedShortCircuitClosure_eq, colouredBraid_one]
  exact (congrArg (fun f => Pivotal.zigzagCups (of (List.replicate m true))
    (of (List.replicate m true))ᘁ k ≫ f) (Category.id_comp _)).trans
    (Pivotal.zigzagCups_comp_zigzagCaps _ _ k)

/-- The short-circuit closure is compatible with the stabilization: adding `2m` straight strands
after the last strand of a pure braid on `(2k + 1)m` strands does not change its closure. -/
theorem framedShortCircuitClosure_stabilization (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    framedShortCircuitClosure m (k + 1) (Braid.PureBraidGroup.stabilization m k β) =
      framedShortCircuitClosure m k β := by
  rw [framedShortCircuitClosure_eq, framedShortCircuitClosure_eq]
  exact (congrArg (fun f => Pivotal.zigzagCups (of (List.replicate m true))
      (of (List.replicate m true))ᘁ (k + 1) ≫ f ≫
      Pivotal.zigzagCaps (of (List.replicate m true)) (of (List.replicate m true))ᘁ (k + 1))
    (colouredBraid_stabilization m k (shortCircuitWord m k) _
      (length_shortCircuitWord m k) (length_shortCircuitWord m (k + 1)) β)).trans
    (Pivotal.zigzagCups_succ_comp_zigzagCaps_succ _ _ k _)

/-- The short-circuit closure is compatible with the iterated stabilizations: for `i ≤ j`, adding
`2(j - i)m` straight strands after the last strand of a pure braid on `(2i + 1)m` strands does
not change its closure. -/
theorem framedShortCircuitClosure_stabilizationLE (m : ℕ) {i j : ℕ} (h : i ≤ j)
    (β : ↥(Braid.PureBraidGroup ((2 * i + 1) * m))) :
    framedShortCircuitClosure m j (Braid.PureBraidGroup.stabilizationLE m h β) =
      framedShortCircuitClosure m i β :=
  Braid.StablePureBraidGroup.apply_stabilizationLE (fun k => framedShortCircuitClosure m k)
    (framedShortCircuitClosure_stabilization m) h β

end FT

end TangleB
