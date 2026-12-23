/-
The cobordisms presented by diagrams without ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.EmptyTangle
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass

/-!
# Diagrams without ends

A diagram without ends presents the result of surgery on the framed links that it draws, and so the
empty diagram presents the cube.

## Main results

* `StatementNotions.presentsCobordism_of_isSurgeryOn`
* `StatementNotions.presentsCobordism_id_zero`
-/

open Autonomous.WordCat CategoryTheory FiniteTypeFoundations Kirby Set TangleB Topology

noncomputable section

namespace StatementNotions

/-- The box without components is a member of the identity of the empty word. -/
theorem isMember_emptyFramedTangle : FT.IsMember (𝟙 (FT.of [])) emptyFramedTangle := by
  have hW : emptyFramedTangle.toTangleB.IsMorseWord [] :=
    emptyFramedTangle.toTangleB.isMorseWord_nil_of_alone fun j hj => by
      rcases hj with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0
  have h := FramedHom.isClassOf_strands_of_isMorseWord_nil (T := emptyFramedTangle)
    ⟨fun i => i.elim0, fun j => j.elim0⟩ hW
  rwa [show emptyFramedTangle.botWord = [] from
    List.eq_nil_of_length_eq_zero hW.arcs_eq_of_nil.1.symm] at h

/-- Without arcs nothing is dug. -/
theorem isDugFrom_self (B : BottomTopTangle 0 0) :
    IsDugFrom (s := 0) (t := 0) B.toCobordism B := by
  refine ⟨ContinuousMap.id _, IsEmbedding.id, ?_, fun _ => rfl, fun q q' e => ?_, fun q q' e => ?_,
    fun i => i.elim0, fun i => i.elim0⟩
  · rw [BottomTopTangle.exterior, iUnion_of_empty, compl_empty]
    exact Set.range_id
  · rw [show q' = q from Subtype.ext e]; rfl
  · rw [show q' = q from Subtype.ext e]; rfl

/-- **A diagram without ends presents the result of surgery** on the framed links that it draws. -/
theorem presentsCobordism_of_isSurgeryOn {D : KirbyDiagram 0 0} {F : FT.of [] ⟶ FT.of []} {k : ℕ}
    {S : FramedTangleB (0 + 0) k} {B : BottomTopTangle 0 0} (hD : DrawsClass D F)
    (hS : FT.IsMember F S) (hB : IsSurgeryOn S B) :
    PresentsCobordism (s := 0) (t := 0) D (CobordismClass.mk B.toCobordism) :=
  presentsCobordism_iff.2 ⟨_, _, F, hD, k, S, B, _, hS, hB, isDugFrom_self B, rfl⟩

/-- The cube is the identity of genus zero. -/
theorem mk_emptyTangle :
    CobordismClass.mk emptyTangle.toCobordism = CobordismClass.mk (Cobordism.identity 0) :=
  (Quot.sound identity_zero_equivalent_cube).symm

/-- **The empty diagram presents the cube**, the identity of genus zero. -/
theorem presentsCobordism_id_zero : PresentsCobordism (s := 0) (t := 0) (KirbyDiagram.id 0)
    (CobordismClass.mk (Cobordism.identity 0)) :=
  mk_emptyTangle ▸ presentsCobordism_of_isSurgeryOn (DrawsClass.id []) isMember_emptyFramedTangle
    LMOExamples.isSurgeryPresentation_emptyTangle

end StatementNotions
