/-
A crossing of a ribbon graph turned by a quarter turn.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.RibbonPairing

/-!
# Crossings turned by quarter turns

In the category of coloured ribbon graphs a crossing is a morphism between rows with two ends. When
its four strands are bent upwards and one of them is carried round, it is again a crossing, in which
the other strand runs from the lower left to the upper right.

## Main definition and result

* `RefinedNotions.TrivalentIsotopy.crossHom`: the crossing of two strands.
* `RefinedNotions.TrivalentIsotopy.turn_crossHom`: a crossing turned by a quarter turn.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Autonomous BordismPresentation.StringNets
open Published3 Diagram.Layered Published3.RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

variable (bot top) in
/-- The crossing of two strands as a morphism. -/
def crossHom (a b : TangleEnd I) (o : Bool) :
    listObj (strandObj bot top) [a, b] ⟶ listObj (strandObj bot top) [b, a] :=
  wordHom ⟨[([], .cross a b o, [])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross]⟩

theorem hasWord_crossHom (a b : TangleEnd I) (o : Bool) :
    HasWord (crossHom bot top a b o) [([], .cross a b o, [])] :=
  hasWord_wordHom _

theorem hasWord_cup₁ (a : TangleEnd I) :
    HasWord ((ribbonPairing bot top).cup [a]) [([], .cup a.flip, [])] := by
  rw [LetterPairing.cup_singleton]
  exact hasWord_unit a

theorem hasWord_cup₂ (a b : TangleEnd I) : HasWord ((ribbonPairing bot top).cup [a, b])
    [([], .cup b.flip, []), ([b.flip], .cup a.flip, [b])] := by
  refine ((hasWord_cup₁ b).comp ((hasWord_unit a).inWord (L := [b.flip, b])
    (L' := [b.flip, a.flip, a, b]) [b.flip] [b] rfl rfl)).copy ?_
  simp [Layer.whisker]

/-- A diagram whose first strand is carried round. -/
theorem HasWord.turn_singleton {a : TangleEnd I} {V L L' : List (TangleEnd I)} (h : L = [a] ++ V)
    (h' : L' = V ++ [a]) {f : listObj (strandObj bot top) [] ⟶ listObj (strandObj bot top) L}
    {w : List (SimpleTangle I K)} (hf : HasWord f w) :
    HasWord ((ribbonPairing bot top).turn [a] V h h' f)
      (([], .cup a.flip, []) :: w.map (Layer.whisker [a.flip] [a]) ++
        [([], .cap a, V ++ [a])]) := by
  have h1 := (hf.inWord [a.flip] [] (L := [a.flip]) rfl rfl).comp
    ((hasWord_counit (bot := bot) (top := top) a.flip).inWord [] V (L' := V)
      (L := [a.flip] ++ (L ++ [])) (by simp [h]) rfl)
  have h2 := (hasWord_cup₁ (bot := bot) (top := top) a).comp
    (h1.inWord [] [a] (L := [a.flip, a]) (L' := L') rfl h')
  rw [← LetterPairing.cap_singleton] at h2
  exact h2.copy (by simp [Layer.whisker])

section

attribute [local simp] IsPath Layer.dom Layer.cod Piece.dom Piece.cod Layer.whisker Piece.cup
  Piece.cap Piece.cross ElementaryTangle.bottom ElementaryTangle.top TangleEnd.flip_flip

open Piece in
/-- A crossing with one strand carried round on its left is a crossing. -/
theorem wordEquivalent_turn_crossing (a b : TangleEnd I) (o : Bool) :
    WordEquivalent (FramedMove bot top) bot top []
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([b, b.flip], cup a.flip, [b, b.flip]),
        ([b, b.flip, a.flip], cross a b o, [b.flip]), ([], cap b.flip, [a.flip, b, a, b.flip])]
      [([], cup a.flip, []), ([a.flip], cup b, [a]), ([a.flip, b], cross b.flip a (!o), [])]
      [a.flip, b, a, b.flip] := by
  have h1 : WordEquivalent (FramedMove bot top) bot top []
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([b, b.flip], cup a.flip, [b, b.flip]),
        ([], cap b.flip, [a.flip, a, b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([b, b.flip], cup a.flip, [b, b.flip]),
        ([b, b.flip, a.flip], cross a b o, [b.flip]), ([], cap b.flip, [a.flip, b, a, b.flip])]
      [a.flip, b, a, b.flip] :=
    .replace (.interchange (cap b.flip) (cross a b o) [a.flip]) [([], cup b, []),
      ([b], cup b.flip, [b.flip]), ([b, b.flip], cup a.flip, [b, b.flip])] [] [] [b.flip] (by simp)
        (by simp) (by simp) (by simp)
  have h2 : WordEquivalent (FramedMove bot top) bot top []
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([], cap b.flip, [b, b.flip]),
        ([], cup a.flip, [b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([b, b.flip], cup a.flip, [b, b.flip]),
        ([], cap b.flip, [a.flip, a, b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [a.flip, b, a, b.flip] :=
    .replace (.interchange (cap b.flip) (cup a.flip) []) [([], cup b, []),
      ([b], cup b.flip, [b.flip])] [([a.flip], cross a b o, [b.flip])] [] [b, b.flip] (by simp)
        (by simp) (by simp) (by simp)
  have h3 : WordEquivalent (FramedMove bot top) bot top []
      [([], cup b, []), ([b], cup b.flip, [b.flip]), ([], cap b.flip, [b, b.flip]),
        ([], cup a.flip, [b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [([], cup b, []), ([], cup a.flip, [b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [a.flip, b, a, b.flip] :=
    .replace (.zigzag_left b.flip) [([], cup b, [])] [([], cup a.flip, [b, b.flip]),
      ([a.flip], cross a b o, [b.flip])] [] [b.flip] (by simp) (by simp) (by simp) (by simp)
  have h4 : WordEquivalent (FramedMove bot top) bot top []
      [([], cup a.flip, []), ([a.flip, a], cup b, []), ([a.flip], cross a b o, [b.flip])]
      [([], cup b, []), ([], cup a.flip, [b, b.flip]), ([a.flip], cross a b o, [b.flip])]
      [a.flip, b, a, b.flip] :=
    .replace (.interchange (cup a.flip) (cup b) []) [] [([a.flip], cross a b o, [b.flip])] [] []
      (by simp) (by simp) (by simp) (by simp)
  have h5 : WordEquivalent (FramedMove bot top) bot top []
      [([], cup a.flip, []), ([a.flip, a], cup b, []), ([a.flip], cross a b o, [b.flip])]
      [([], cup a.flip, []), ([a.flip], cup b, [a]), ([a.flip, b], cross b.flip a (!o), [])]
      [a.flip, b, a, b.flip] :=
    .replace (.slide_cup a b o) [([], cup a.flip, [])] [] [a.flip] [] (by simp) (by simp) (by simp)
      (by simp)
  exact h1.symm.trans (h2.symm.trans (h3.trans (h4.symm.trans h5)))

/-- A minimum with one strand carried round is a minimum. -/
theorem turn_unit (i : I) : (ribbonPairing bot top).turn [(i, false)] [(i, true)]
    (L' := [(i, true), (i, false)]) rfl rfl ((ribbonPairing bot top).unit (i, true)) =
      (ribbonPairing bot top).unit (i, false) := by
  refine ((hasWord_unit (i, true)).turn_singleton rfl rfl).eq_of_wordEquivalent
    (hasWord_unit (i, false)) (s := []) (t := [(i, true), (i, false)]) ?_ rfl rfl
  exact .replace (.inl (.zigzag_left (i, false))) [([], .cup (i, true), [])] [] [] [(i, false)]
    (by simp [TangleEnd.flip]) (by simp [TangleEnd.flip]) (by simp [TangleEnd.flip])
      (by simp [TangleEnd.flip])

/-- A minimum joined to two strands makes a maximum of them. -/
theorem bend_unit (a : TangleEnd I)
    (g : [a.flip, a] = revFlip TangleEnd.flip [a.flip, a] ++ []) :
    (ribbonPairing bot top).bend [a.flip, a] g ((ribbonPairing bot top).unit a) =
      wordHom ⟨[([], .cap a, [])], by simp⟩ := by
  have h := ((hasWord_unit (bot := bot) (top := top) a).inWord [a.flip, a] []
    (L := [a.flip, a]) rfl rfl).comp ((hasWord_cap [a.flip, a]).inWord [] []
      (L := [a.flip, a] ++ ([a.flip, a] ++ [])) (L' := []) (by simp [revFlip]) rfl)
  refine h.eq_of_wordEquivalent (hasWord_wordHom _) (s := [a.flip, a]) (t := []) ?_ rfl rfl
  refine .replace (.inl (.zigzag_left a.flip)) [] [([], .cap a, [])] [a.flip] [] ?_ ?_ ?_ ?_
  all_goals simp [SlicedTangle.capsWord, dualEnds]

end

theorem hasWord_unbend_crossHom (a b : TangleEnd I) (o : Bool) :
    HasWord ((ribbonPairing bot top).unbend (crossHom bot top a b o))
      [([], .cup b.flip, []), ([b.flip], .cup a.flip, [b]),
        ([b.flip, a.flip], .cross a b o, [])] :=
  (hasWord_cup₂ a b).comp ((hasWord_crossHom a b o).inWord [b.flip, a.flip] [] rfl rfl)

/-- A crossing turned by a quarter turn is a crossing. -/
theorem turn_crossHom (a b : TangleEnd I) (o : Bool) :
    (ribbonPairing bot top).turn [b.flip] [a.flip, b, a] (L' := [a.flip, b, a, b.flip]) rfl rfl
        ((ribbonPairing bot top).unbend (crossHom bot top a b o)) =
      (ribbonPairing bot top).unbend (crossHom bot top b.flip a !o) ≫
        (castIso (strandObj bot top) (by simp [revFlip, TangleEnd.flip_flip])).hom := by
  refine (((hasWord_unbend_crossHom a b o).turn_singleton rfl rfl).copy ?_).eq_of_wordEquivalent
    ((((hasWord_unbend_crossHom b.flip a !o).comp (.castIso _))).copy ?_)
      ((wordEquivalent_turn_crossing a b o).mono fun _ _ h => .inl h) rfl rfl <;>
    simp [Layer.whisker, TangleEnd.flip_flip]

/-- A crossing of two strands that are directed upwards, turned by a quarter turn. -/
theorem turn_crossHom₁ (i j : I) (o : Bool) :
    (ribbonPairing bot top).turn [(j, false)] [(i, false), (j, true), (i, true)]
        (L' := [(i, false), (j, true), (i, true), (j, false)]) rfl rfl
        ((ribbonPairing bot top).unbend (crossHom bot top (i, true) (j, true) o)) =
      (ribbonPairing bot top).unbend (crossHom bot top (j, false) (i, true) !o) :=
  (turn_crossHom (i, true) (j, true) o).trans (Category.comp_id _)

/-- A crossing of two strands that are directed upwards, turned by half a turn. -/
theorem turn_crossHom₂ (i j : I) (o : Bool) :
    (ribbonPairing bot top).turn [(j, false), (i, false)] [(j, true), (i, true)]
        (L' := [(j, true), (i, true), (j, false), (i, false)]) rfl rfl
        ((ribbonPairing bot top).unbend (crossHom bot top (i, true) (j, true) o)) =
      (ribbonPairing bot top).unbend (crossHom bot top (i, false) (j, false) o) := by
  have h := LetterPairing.turn_append (P := ribbonPairing bot top) (U := [(j, false)])
    (V := [(i, false)]) (W := [(j, true), (i, true)]) rfl rfl rfl rfl rfl rfl
      ((ribbonPairing bot top).unbend (crossHom bot top (i, true) (j, true) o))
  refine h.symm.trans ?_
  have h1 := (turn_crossHom (bot := bot) (top := top) (j, false) (i, true) !o).trans
    (Category.comp_id _)
  rw [Bool.not_not] at h1
  exact (congrArg _ (turn_crossHom₁ i j o)).trans h1

/-- A crossing of two strands that are directed upwards, turned back by a quarter turn. -/
theorem turn_crossHom₃ (i j : I) (o : Bool) :
    (ribbonPairing bot top).turn [(j, false), (i, false), (j, true)] [(i, true)]
        (L' := [(i, true), (j, false), (i, false), (j, true)]) rfl rfl
        ((ribbonPairing bot top).unbend (crossHom bot top (i, true) (j, true) o)) =
      (ribbonPairing bot top).unbend (crossHom bot top (j, true) (i, false) !o) := by
  have h := LetterPairing.turn_append (P := ribbonPairing bot top) (U := [(j, false), (i, false)])
    (V := [(j, true)]) (W := [(i, true)]) rfl rfl rfl rfl rfl rfl
      ((ribbonPairing bot top).unbend (crossHom bot top (i, true) (j, true) o))
  exact h.symm.trans ((congrArg _ (turn_crossHom₂ i j o)).trans
    ((turn_crossHom (bot := bot) (top := top) (i, false) (j, false) o).trans (Category.comp_id _)))

end RefinedNotions.TrivalentIsotopy
