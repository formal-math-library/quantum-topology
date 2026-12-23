/-
Words of slabs in which only strands of opposite directions cross.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq
import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lemmas.Tangle.Ribbon.EventRelations

/-!
# Turning crossings

A crossing of the strands `s`, `t` turned by a quarter is a crossing of the strands `!t`, `s`
between a minimum and a maximum.  So every word of slabs has the morphism of one in which the
strands of every crossing have opposite directions.

## Main definitions

* `SkeinStructure.LoopExpansion.HasOppositeCrossings W`: at every crossing of the word the strands
  have opposite directions.

## Main results

* `SkeinStructure.LoopExpansion.wordEq_turnedCrossing`: a crossing and the turned crossing.
* `SkeinStructure.LoopExpansion.exists_wordEq_hasOppositeCrossings`.
-/

open Autonomous.WordCat TangleB TangleB.RibbonCat Kontsevich.Plat

namespace SkeinStructure.LoopExpansion

/-- At every crossing of the word the two strands have opposite directions. -/
def HasOppositeCrossings (W : List (Slab RibbonCat.sig)) : Prop :=
  ∀ sl ∈ W, ∀ p s t : Bool, sl.gen = Gen.box (p, s, t) → t = !s

/-- A crossing turned by a quarter, between a minimum and a maximum. -/
def turnedCrossing (p s t : Bool) : List (Slab RibbonCat.sig) :=
  [⟨[], .cup t, [s, t]⟩, ⟨[t], .box (!p, !t, s), [t]⟩, ⟨[t, s], .cap t, []⟩]

/-- A crossing has the morphism of the turned crossing. -/
theorem wordEq_turnedCrossing (p s t : Bool) :
    WordEq [s, t] [t, s] [⟨[], .box (p, s, t), []⟩] (turnedCrossing p s t) := by
  have hX : IsPath (S := sig) [s, t] [⟨[], .box (p, s, t), []⟩] [t, s] := ⟨rfl, rfl⟩
  have hcup : IsPath (S := sig) [] [⟨[], .cup t, []⟩] [t, !t] := ⟨rfl, rfl⟩
  have hcap : IsPath (S := sig) [t, !t, t, s] [⟨[t], .cap t, [s]⟩] [t, s] := ⟨rfl, rfl⟩
  have hcup' : IsPath (S := sig) [s, t] [⟨[], .cup t, [s, t]⟩] [t, !t, s, t] := ⟨rfl, rfl⟩
  -- a zig-zag on the left outgoing strand
  have hzig : IsPath (S := sig) [t] [⟨[], .cup t, [t]⟩, ⟨[t], .cap t, []⟩] [t] :=
    ⟨rfl, rfl, rfl⟩
  have e1 : WordEq [s, t] [t, s]
      [⟨[], .box (p, s, t), []⟩, ⟨[], .cup t, [t, s]⟩, ⟨[t], .cap t, [s]⟩]
      [⟨[], .box (p, s, t), []⟩] := by
    have z : WordEq [t] [t] [⟨[], .cup t, [t]⟩, ⟨[t], .cap t, []⟩] [] :=
      .of_forall hzig rfl fun h h' => ofWord_zig t h h'
    simpa [Slab.addRight] using WordEq.append_left hX (z.addRight [s])
  -- the minimum passes the crossing
  have e2 : WordEq [s, t] [t, s]
      [⟨[], .cup t, [s, t]⟩, ⟨[t, !t], .box (p, s, t), []⟩, ⟨[t], .cap t, [s]⟩]
      [⟨[], .box (p, s, t), []⟩, ⟨[], .cup t, [t, s]⟩, ⟨[t], .cap t, [s]⟩] := by
    simpa [Slab.addLeft, Slab.addRight] using
      WordEq.append_right (WordEq.exchange hcup hX) hcap
  -- the crossing passes the maximum
  have e3 : WordEq [s, t] [t, s]
      [⟨[], .cup t, [s, t]⟩, ⟨[t, !t], .box (p, s, t), []⟩, ⟨[t], .cap t, [s]⟩]
      (turnedCrossing p s t) := by
    have h1 : IsPath (S := sig) [!t, s, t] [⟨[!t], .box (p, s, t), []⟩, ⟨[], .cap t, [s]⟩] [s] :=
      ⟨rfl, rfl, rfl⟩
    have h2 : IsPath (S := sig) [!t, s, t] [⟨[], .box (!p, !t, s), [t]⟩, ⟨[s], .cap t, []⟩] [s] :=
      ⟨rfl, rfl, rfl⟩
    have c : WordEq [!t, s, t] [s] [⟨[!t], .box (p, s, t), []⟩, ⟨[], .cap t, [s]⟩]
        [⟨[], .box (!p, !t, s), [t]⟩, ⟨[s], .cap t, []⟩] :=
      .of_forall h1 h2 fun h h' => by
        cases p <;> exact (ofWord_cross_cap _ t s h' h).symm
    simpa [turnedCrossing, Slab.addLeft] using WordEq.append_left hcup' (c.addLeft [t])
  exact e1.symm.trans (e2.symm.trans e3)

/-- Every word of slabs has the morphism of a word in which only strands of opposite directions
cross. -/
theorem exists_wordEq_hasOppositeCrossings {v w : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) : ∃ W', WordEq v w W W' ∧ HasOppositeCrossings W' := by
  induction W generalizing v with
  | nil => exact ⟨[], .refl h, by simp [HasOppositeCrossings]⟩
  | cons sl W ih =>
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨W', e, hW'⟩ := ih h'
    have hsl : IsPath (S := sig) sl.src [sl] sl.tgt := ⟨rfl, rfl⟩
    obtain ⟨l, g, r⟩ := sl
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      by_cases hst : t = !s
      · refine ⟨_, WordEq.append_left hsl e, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · intro p' s' t' he
          cases he
          exact hst
        · exact hW' x hx
      · obtain rfl : t = s := by cases s <;> cases t <;> simp_all
        have key := ((wordEq_turnedCrossing p t t).addRight r).addLeft l
        simp only [turnedCrossing, List.map_cons, List.map_nil, Slab.addLeft, Slab.addRight,
          List.nil_append, List.append_nil] at key
        refine ⟨_, WordEq.append (by simpa [Slab.src, Slab.tgt, Gen.dom, Gen.cod] using key) e,
          fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · intro p' s' t' he
          rcases hx with _ | ⟨_, hx⟩
          · cases he
          · rcases hx with _ | ⟨_, hx⟩
            · cases he
              exact (Bool.not_not t).symm
            · rcases hx with _ | ⟨_, hx⟩
              · cases he
              · cases hx
        · exact hW' x hx
    | cup s | cap s =>
      refine ⟨_, WordEq.append_left hsl e, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · intro p' s' t' he
        cases he
      · exact hW' x hx

end SkeinStructure.LoopExpansion
