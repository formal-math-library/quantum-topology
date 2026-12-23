/-
Kirby tangles without dotted unknots in the classes of framed tangles.
-/
import Canon.Lemmas.StatementNotions.KirbyEnds
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Tangle.FramedCategory

/-!
# Kirby tangles without dotted unknots

## Main results

* `StatementNotions.exists_isMember_kirbyTangle`: every class of framed tangles contains one.
-/

open CategoryTheory TangleB

namespace StatementNotions

/-- Every class of framed tangles has a Kirby tangle without dotted unknots as a member. -/
theorem exists_isMember_kirbyTangle {v w : FT} (F : v ⟶ w) :
    ∃ (a c : ℕ) (K : KirbyTangle a c 0), FT.IsMember F K.toFramedTangleB ∧
      K.toTangleB.HasVerticalEnds := by
  obtain ⟨W, hW, rfl⟩ := FramedHom.stacking.exists_wordClass_eq F
  obtain ⟨a, c, T, hb, hv, hT, hm⟩ := exists_isMorseWord_of_isPath W hW
  obtain ⟨rfl, rfl⟩ := hT
  exact ⟨a, c, .ofDisks T (fun i => i.elim0) hb ⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩,
    FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hb hv hm, hv⟩

end StatementNotions
