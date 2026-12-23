/-
Kirby tangles that present relative cobordisms are admissible.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnArcs
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.StandardArcs
import Canon.Lemmas.StatementNotions.RelativeCobordism.StandardEnds

/-!
# Admissible Kirby tangles

A diagram of a Kirby tangle that presents a relative cobordism is admissible: its arcs join the two
ends of every pair.

## Main results

* `StatementNotions.PresentsCobordism.isAdmissible`.
-/

open FiniteTypeFoundations Kirby TangleB
open FurtherTheory.KirbyArcs (IsAdmissible isAdmissible_iff_paired)

namespace StatementNotions

variable {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}

/-- A diagram that presents a relative cobordism is admissible. -/
theorem PresentsCobordism.isAdmissible {x : CobordismClass t s} (h : PresentsCobordism D x) :
    IsAdmissible D := by
  obtain ⟨v, w, F, hF, k, S, B, M, hS, hB, -⟩ := presentsCobordism_iff.1 h
  exact isAdmissible_iff_paired.2 fun x y => hF.admits_iff.symm.trans
    ((FramedHom.IsClassOf.admits_iff hS).trans (admits_iff_of_hasStandardEnds hB.hasStandardEnds))

end StatementNotions
