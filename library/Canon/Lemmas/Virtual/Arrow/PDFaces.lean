/-
The small faces of the Reidemeister moves on oriented diagram codes, read on Gauss codes.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Reidemeister.GaussOfPD

/-!
# The faces of the moves on Gauss codes

An arc of an oriented code makes the passages at its two ends follow each other, so the sides of a
curl, a bigon or a triangle give neighbouring passages, and the exchange of darts at a triangle is
the exchange of neighbouring passages.  Over and under crossings are not asked for, so virtual
crossings may take part.

* `Reidemeister.gaussOfPD_adjacent_of_edge`: the two passages at the ends of an arc are neighbours.
* `Reidemeister.pdPassage_trianglePerm`: the passages exchanged by a triangle.
* `Reidemeister.adjacent_of_bigon`: the neighbours at a bigon, sorted by levels.
-/

namespace Reidemeister

open Diagram

variable (P : PD) (o : P.Orientation)

/-- The opposite dart lies on the same passage. -/
theorem pdPassage_opp' (d : P.Dart) : pdPassage P (P.opp d) = pdPassage P d := by
  have key : ∀ (i : ZMod 4) (w : Bool),
      (decide (i + 2 = 1 ∨ i + 2 = 3) == w) = (decide (i = 1 ∨ i = 3) == w) := by decide
  obtain ⟨c, i⟩ := d
  exact Prod.ext rfl (((P.isOver_eq c _).trans (key i _)).trans (P.isOver_eq c i).symm)

/-- The passage after the one at the end of an arc from which the strand leaves is the one at its
other end. -/
theorem gaussOfPD_nxt_of_edge {x y : P.Dart} (h : P.edge x = y) :
    if o.out x then (gaussOfPD P o).nxt (pdPassage P x) = pdPassage P y
    else (gaussOfPD P o).nxt (pdPassage P y) = pdPassage P x := by
  split_ifs with hx
  · rw [gaussOfPD_nxt_pdPassage P o x hx, h]
  · have hy : o.out y = true := by rw [← h, o.out_edge]; simp [hx]
    rw [gaussOfPD_nxt_pdPassage P o y hy, ← h, P.edge_edge]

/-- The passages at the two ends of an arc are neighbours on their component. -/
theorem gaussOfPD_adjacent_of_edge {x y : P.Dart} (h : P.edge x = y) :
    (gaussOfPD P o).nxt (pdPassage P x) = pdPassage P y ∨
      (gaussOfPD P o).nxt (pdPassage P y) = pdPassage P x := by
  have h' := gaussOfPD_nxt_of_edge P o h
  split_ifs at h' <;> simp [h']

/-- At a curl the two passages of its crossing are neighbours. -/
theorem adjacent_of_curl {d : P.Dart} (h : P.edge d = P.rot d) :
    (gaussOfPD P o).nxt (d.1, false) = (d.1, true) ∨
      (gaussOfPD P o).nxt (d.1, true) = (d.1, false) := by
  have h' := gaussOfPD_adjacent_of_edge P o h
  have hr : pdPassage P (P.rot d) = (d.1, !P.isOver d) := Prod.ext rfl (P.isOver_rot d.1 d.2)
  rw [hr] at h'
  cases hd : P.isOver d <;> simp only [pdPassage, hd, Bool.not_false, Bool.not_true] at h'
  · exact h'
  · exact h'.symm

/-- At a bigon between an over and an under strand, named from the dart on the over strand, the two
upper passages are neighbours and so are the two lower ones. -/
theorem adjacent_of_bigon {a b : P.Dart} (hab : P.edge (P.rot a) = b)
    (hba : P.edge (P.rot b) = a) (ha : P.isOver a = true) (hb : P.isOver b = false) :
    ((gaussOfPD P o).nxt (b.1, true) = (a.1, true) ∨
        (gaussOfPD P o).nxt (a.1, true) = (b.1, true)) ∧
      ((gaussOfPD P o).nxt (a.1, false) = (b.1, false) ∨
        (gaussOfPD P o).nxt (b.1, false) = (a.1, false)) := by
  have h₁ := gaussOfPD_adjacent_of_edge P o hab
  have h₂ := gaussOfPD_adjacent_of_edge P o hba
  have pa : pdPassage P (P.rot a) = (a.1, false) :=
    Prod.ext rfl ((P.isOver_rot a.1 a.2).trans (congrArg not ha))
  have pb : pdPassage P (P.rot b) = (b.1, true) :=
    Prod.ext rfl ((P.isOver_rot b.1 b.2).trans (congrArg not hb))
  rw [pa, show pdPassage P b = (b.1, false) from Prod.ext rfl hb] at h₁
  rw [pb, show pdPassage P a = (a.1, true) from Prod.ext rfl ha] at h₂
  exact ⟨h₂, h₁⟩

/-- Exchanging `x` with the dart opposite to `y` and `y` with the dart opposite to `x` exchanges
the passages of `x` and `y`. -/
theorem pdPassage_swap_swap {x y : P.Dart} (hxy : x.1 ≠ y.1) (d : P.Dart) :
    pdPassage P ((Equiv.swap x (P.opp y) * Equiv.swap (P.opp x) y) d) =
      Equiv.swap (pdPassage P x) (pdPassage P y) (pdPassage P d) := by
  have hne : ∀ u v : P.Dart, u.1 = x.1 → v.1 = y.1 → u ≠ v :=
    fun u v hu hv h => hxy (by rw [← hu, ← hv, h])
  have hox : P.opp x ≠ x := fun h => by
    have h2 : ∀ i : ZMod 4, i + 2 ≠ i := by decide
    exact h2 x.2 (congrArg Prod.snd h)
  have hoy : P.opp y ≠ y := fun h => by
    have h2 : ∀ i : ZMod 4, i + 2 ≠ i := by decide
    exact h2 y.2 (congrArg Prod.snd h)
  rw [Equiv.Perm.mul_apply]
  by_cases h1 : d = P.opp x
  · subst h1
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hne x y rfl rfl).symm hoy.symm, pdPassage_opp',
      Equiv.swap_apply_left]
  by_cases h2 : d = y
  · subst h2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hox
      (hne (P.opp x) (P.opp d) rfl rfl), pdPassage_opp', Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases h3 : d = x
  · subst h3
    rw [Equiv.swap_apply_left, pdPassage_opp', Equiv.swap_apply_left]
  by_cases h4 : d = P.opp y
  · subst h4
    rw [Equiv.swap_apply_right, pdPassage_opp', Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hpass : ∀ u, pdPassage P d = pdPassage P u → d = u ∨ d = P.opp u := by
    intro u hu
    have key : ∀ (i j : ZMod 4) (w : Bool),
        (decide (i = 1 ∨ i = 3) == w) = (decide (j = 1 ∨ j = 3) == w) → i = j ∨ i = j + 2 := by
      decide
    obtain ⟨c, i⟩ := d
    obtain ⟨c', j⟩ := u
    obtain ⟨hc, hi⟩ := Prod.ext_iff.1 hu
    have hc' : c = c' := hc
    subst hc'
    have hi' := ((P.isOver_eq c i).symm.trans hi).trans (P.isOver_eq c j)
    rcases key i j _ hi' with h | h
    · exact Or.inl (Prod.ext rfl h)
    · exact Or.inr (Prod.ext rfl h)
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => (hpass x h).elim h3 h1)
    (fun h => (hpass y h).elim h2 h4)]

/-- The exchange of darts at a triangle exchanges, on each of its three sides, the passages at the
two ends. -/
theorem pdPassage_trianglePerm {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (d : P.Dart) :
    pdPassage P (P.trianglePerm a b c d) =
      (Equiv.swap (pdPassage P (P.rot a)) (pdPassage P b) *
        Equiv.swap (pdPassage P (P.rot b)) (pdPassage P c) *
        Equiv.swap (pdPassage P (P.rot c)) (pdPassage P a)) (pdPassage P d) := by
  have h : P.trianglePerm a b c d =
      (Equiv.swap (P.rot a) (P.opp b) * Equiv.swap (P.opp (P.rot a)) b)
        ((Equiv.swap (P.rot b) (P.opp c) * Equiv.swap (P.opp (P.rot b)) c)
          ((Equiv.swap (P.rot c) (P.opp a) * Equiv.swap (P.opp (P.rot c)) a) d)) := by
    simp only [PD.trianglePerm, Equiv.Perm.mul_apply]
  have ha : (P.rot a).1 = a.1 := rfl
  have hb : (P.rot b).1 = b.1 := rfl
  have hc : (P.rot c).1 = c.1 := rfl
  rw [h, pdPassage_swap_swap P (ha.trans_ne hab), pdPassage_swap_swap P (hb.trans_ne hbc),
    pdPassage_swap_swap P (hc.trans_ne hac.symm)]
  simp only [Equiv.Perm.mul_apply]

end Reidemeister
