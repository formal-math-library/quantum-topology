/-
The elementary diagrams without dotted unknots.
-/
import Canon.Lemmas.StatementNotions.DiagramDots
import Canon.Lemmas.StatementNotions.KirbyDrawing.WordCrossings
import Canon.Lemmas.StatementNotions.RelativeCobordism.DiagramCrossings
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.ErasedDots
import Canon.Lemmas.Tangle.ColouredBraidColours
import Canon.StatementNotions.DrawnTangle

/-!
# The pieces of a planar diagram without dotted unknots

Parallel strands, a crossing of two strands, a minimum and a maximum are projected to planar
diagrams with the crossings of the elementary diagrams, and belong to the classes of framed tangles
which these draw.

## Main results

* `StatementNotions.IsPiece D K`: what is needed of the elementary diagrams without dotted unknots.
* `StatementNotions.isPiece_strands`, `StatementNotions.isPiece_crossing`, `StatementNotions.isPiece_cup`,
  `StatementNotions.isPiece_cap`.
-/

open CategoryTheory Kirby TangleB Autonomous.WordCat

namespace StatementNotions

variable {a c : ℕ} {K : KirbyTangle a c 0}

/-- The diagram `D` without dotted unknots draws a class with the member `K`, and the planar diagram
of `K` has as many crossings as `D`. -/
def IsPiece {p q : ℕ} (D : KirbyDiagram p q) (K : KirbyTangle a c 0) : Prop :=
  numDots D = 0 ∧ K.HasRegularProjection ∧ K.eraseDots.crossings.encard = numCrossings D ∧
    ∃ (v w : FT) (F : v ⟶ w), DrawsClass D F ∧ FT.IsMember F K.toFramedTangleB

theorem IsPiece.of_isMorseWord {p q : ℕ} {D : KirbyDiagram p q} {T : FramedTangleB a c}
    (h : K.toFramedTangleB = T) {W : List (Slab RibbonCat.sig)} (hW : T.toTangleB.IsMorseWord W)
    (hD : numDots D = 0) (hn : W.countP KirbyDrawing.isCrossing = numCrossings D) {v w : FT}
    {F : v ⟶ w} (hF : DrawsClass D F) (hT : FT.IsMember F T) : IsPiece D K := by
  subst h
  have e := K.isReparam_eraseDots.toTangleB.orientedCarrier_eq
  refine ⟨hD, ⟨(hasGenericProjection_congr_orientedCarrier e).2 hW.hasGenericProjection,
    fun i => i.elim0⟩, ?_, _, _, _, hF, hT⟩
  rw [crossings_eq_of_orientedCarrier_eq e, KirbyDrawing.encard_crossings_of_isMorseWord hW, hn]

theorem isPiece_strands {v : List Bool} {K : KirbyTangle v.length 0 0}
    (h : K.toFramedTangleB = FramedTangleB.strands v) : IsPiece (KirbyDiagram.id v.length) K :=
  .of_isMorseWord h (isMorseWord_strands v) rfl rfl (.id v)
    (FramedHom.isClassOf_mk _ (FramedTangleB.strands_hasEnds v))

theorem isPiece_crossing {o s t : Bool} {K : KirbyTangle 2 0 0}
    (h : K.toFramedTangleB = FramedTangleB.crossing o s t) :
    IsPiece (KirbyDiagram.bundleCrossing o 1 1) K := by
  obtain ⟨s, rfl⟩ := Bool.not_surjective s
  obtain ⟨t, rfl⟩ := Bool.not_surjective t
  have hF : DrawsClass (KirbyDiagram.bundleCrossing o 1 1) (FT.braid o [s] [t]) := by
    cases o
    exacts [.crossingInv [t] [s], .crossing [s] [t]]
  rw [FT.braid_singleton] at hF
  exact .of_isMorseWord h (isMorseWord_crossing o s t) (by cases o <;> rfl) (by cases o <;> rfl) hF
    (FramedHom.isClassOf_mk _ _)

theorem isPiece_cup {s : Bool} {K : KirbyTangle 1 0 0} (h : K.toFramedTangleB = FramedTangleB.cup s) :
    IsPiece KirbyDiagram.cup K :=
  .of_isMorseWord h (isMorseWord_cup s) rfl rfl (.cup s) (FramedHom.isClassOf_mk _ _)

theorem isPiece_cap {s : Bool} {K : KirbyTangle 1 0 0} (h : K.toFramedTangleB = FramedTangleB.cap s) :
    IsPiece KirbyDiagram.cap K :=
  .of_isMorseWord h (isMorseWord_cap s) rfl rfl (.cap s) (FramedHom.isClassOf_mk _ _)

end StatementNotions
