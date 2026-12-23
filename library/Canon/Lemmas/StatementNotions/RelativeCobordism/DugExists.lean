/-
The Kirby tangles that present relative cobordisms.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.Admissible
import Canon.Lemmas.StatementNotions.RelativeCobordism.Digging
import Canon.Lemmas.StatementNotions.RelativeCobordism.Directions

/-!
# Admissible Kirby tangles present relative cobordisms

Something is dug from every class of framed tangles with standard ends.  So an admissible diagram
presents a relative cobordism, and only admissible diagrams do.

## Main results

* `StatementNotions.exists_dugClass`: something is dug from every class with standard ends.
* `StatementNotions.exists_presentsCobordism_iff`: the diagrams that present something.
-/

open FiniteTypeFoundations Kirby TangleB
open FurtherTheory.KirbyArcs (IsAdmissible isAdmissible_iff_paired)

namespace StatementNotions

/-- **Something is dug** from a class with a member with standard ends. -/
theorem exists_dugClass {g f : ℕ} {v w : FT} {F : v ⟶ w} {k : ℕ} {S : FramedTangleB (g + f) k}
    (hF : FT.IsMember F S) (hS : HasStandardEnds S) : ∃ x : CobordismClass g f, DugClass F x := by
  obtain ⟨S', -, -, hiso, B, -, hB, -⟩ := exists_freeEndIsotopic_isPresentedClass hS
  obtain ⟨M, hM⟩ := exists_digging B
  exact ⟨_, k, S', B, M, hF.of_freeEndIsotopic hiso, hB, hM, rfl⟩

variable {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}

/-- **Admissible diagrams present relative cobordisms**, and only those do. -/
theorem exists_presentsCobordism_iff : (∃ x, PresentsCobordism D x) ↔ IsAdmissible D := by
  refine ⟨fun ⟨x, hx⟩ => hx.isAdmissible, fun hD => ?_⟩
  obtain ⟨F, hF⟩ := drawsBetween_of_isAdmissible hD
  obtain ⟨k, S, hS, hend⟩ := exists_isClassOf_hasStandardEnds (F := F) fun x y h =>
    (isAdmissible_iff_paired.1 hD x y).1 (hF.admits_iff.1 h)
  obtain ⟨x, hx⟩ := exists_dugClass hS hend
  exact ⟨x, presentsCobordism_iff.2 ⟨_, _, F, hF, hx⟩⟩

end StatementNotions
