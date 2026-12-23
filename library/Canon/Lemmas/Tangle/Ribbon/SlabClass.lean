/-
The class of a framed tangle with the blackboard framing whose diagram reads as one slab.
-/
import Canon.Lemmas.Tangle.MorseOneIsotopy
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.Ribbon.Stacking
import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses

/-!
# The class of a one-slab tangle

A framed tangle with the blackboard framing whose diagram reads as the word of one slab has the
class of the slab: the class of the generator of the slab between vertical strands
(`TangleB.FramedHom.Stacking.isClassOf_slabClass`).  The standard tangle of the slab, a tensor
product of vertical strands, the generator and vertical strands, reads the same word, and a
one-slab word determines the tangle up to isotopy with free ends.  In the same way a framed
tangle with the blackboard framing whose diagram reads as the empty word has the class of
vertical strands (`TangleB.FramedHom.isClassOf_strands_of_isMorseWord_nil`).
-/

open Autonomous Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- Every generator is read by a tangle of height `1` with one node, on which the blackboard
framing has the class of the generator. -/
theorem exists_genTangle (g : Gen sig) :
    ∃ (a c : ℕ) (S : TangleB a c), S.height = 1 ∧ S.IsMorseWord [⟨[], g, []⟩] ∧
      (genClass g).IsBlackboardOn S :=
  match g with
  | .box (p, s, t) =>
    ⟨2, 0, TangleB.crossing p (!s) (!t), rfl, isMorseWord_crossing p s t,
      FramedHom.isBlackboardOn_crossing p s t⟩
  | .cup s => ⟨1, 0, TangleB.cup s, rfl, isMorseWord_cup s, FramedHom.isBlackboardOn_cup s⟩
  | .cap s => ⟨1, 0, TangleB.cap s, rfl, isMorseWord_cap s, FramedHom.isBlackboardOn_cap s⟩

end RibbonCat

namespace FramedHom

/-- **The class of a tangle with the empty word.**  A framed tangle with the blackboard framing
whose diagram reads as the empty word has the class of the vertical strands of its word on the
bottom line. -/
theorem isClassOf_strands_of_isMorseWord_nil {a c : ℕ} {T : FramedTangleB a c}
    (hT : T.IsBlackboard) (hW : T.toTangleB.IsMorseWord []) : (strands T.botWord).IsClassOf T := by
  have hp : T.toTangleB.botWord = T.toTangleB.topWord := hW.isPath
  have hTe : T.HasEnds T.botWord T.botWord := ⟨rfl, hp.symm⟩
  obtain ⟨U, hU, bU, hUe, hcl⟩ := isBlackboardOn_strands T.botWord
  have hUW : U.toTangleB.IsMorseWord [] := hU ▸ isMorseWord_strands T.botWord
  exact ⟨hTe, hcl.trans (FramedTangleB.mk_eq_mk_of_isMorseWord bU hT (w := [])
    (Nat.zero_le 1) hUW hW (fun _ => hUe.1) hUe hTe)⟩

end FramedHom

namespace FramedHom.Stacking

variable (G : Stacking)

/-- **The standard tangle of a slab.**  Every slab is read by a tangle on which the blackboard
framing has the class of the slab. -/
theorem exists_slabTangle (s : Slab RibbonCat.sig) :
    ∃ (a c : ℕ) (S : TangleB a c), S.IsMorseWord [s] ∧ (G.slabClass s).IsBlackboardOn S := by
  obtain ⟨a₁, c₁, S₁, h1, hw, hcl⟩ := RibbonCat.exists_genTangle s.gen
  obtain ⟨V₁, hV₁⟩ := TangleB.exists_isTensor S₁ (TangleB.strands s.right) h1
  obtain ⟨V, hV⟩ := TangleB.exists_isTensor (TangleB.strands s.left) V₁
    (hV₁.height_left.trans h1).symm
  have ht : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
      (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h → h = G.tensor f g :=
    fun f g h hh => (G.isTensor_iff f g h).1 hh
  refine ⟨_, _, V, ?_, ?_⟩
  · have w1 := hV₁.isMorseWord_of_right hw (isMorseWord_strands s.right)
    have w2 := hV.isMorseWord_of_left (isMorseWord_strands s.left) w1
    simpa [strands_botWord, Slab.addLeft, Slab.addRight] using w2
  · exact IsBlackboardOn.of_isTensor ht (isBlackboardOn_strands s.left)
      (IsBlackboardOn.of_isTensor ht hcl (isBlackboardOn_strands s.right) hV₁) hV

/-- **The class of a one-slab tangle.**  A framed tangle with the blackboard framing whose
diagram reads as the word of one slab has the class of the slab. -/
theorem isClassOf_slabClass {a c : ℕ} {T : FramedTangleB a c} (hT : T.IsBlackboard)
    {s : Slab RibbonCat.sig} (hW : T.toTangleB.IsMorseWord [s]) :
    (G.slabClass s).IsClassOf T := by
  obtain ⟨a', c', S, hS, hcl⟩ := G.exists_slabTangle s
  have hnil : ([s] : List (Slab RibbonCat.sig)) = [] → S.botWord = T.toTangleB.botWord :=
    fun h => absurd h (List.cons_ne_nil _ _)
  obtain ⟨rfl, rfl⟩ := IsMorseWord.components_eq le_rfl hS hW hnil
  exact hcl.isClassOf fun U hU bU =>
    FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one bU hT le_rfl (hU ▸ hS) hW
      (fun h => absurd h (List.cons_ne_nil _ _))

end FramedHom.Stacking

end TangleB
