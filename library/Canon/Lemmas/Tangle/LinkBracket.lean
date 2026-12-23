/-
The bracket of a tangle diagram code without end points and the Kauffman bracket of its link
diagram code.
-/
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Canon.Lemmas.Tangle.LinkDiagram
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.LinkPoly.UnnormalizedJones
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic

/-!
# The bracket of a diagram without end points

A planar tangle diagram code without end points is the code of a link diagram
(`TangleB.RawPD.toLinkCode`).  Its bracket, an element of the free module on the single pairing of
no points, is the Kauffman bracket of the link diagram code with `q` replaced by `q⁻¹`, and its
normalised bracket is the unnormalised Jones polynomial of the link diagram code with `q` replaced
by `q⁻¹`.

## Main results

* `TangleB.RawPD.numCircles_eq_numCircles_toLinkCode`: the resolutions have the same numbers of
  closed curves.
* `TangleB.RawPD.bracket_eq_single_invert_qBracket`: the brackets agree.
* `TangleB.RawPD.normalizedBracket_eq_single_invert_unnormalizedJones`: the normalised bracket is
  the unnormalised Jones polynomial.
-/

namespace TangleB

namespace RawPD

open LaurentPolynomial

/-- A resolution of a diagram without end points has as many closed curves as the same state of
its link diagram code has circles. -/
theorem numCircles_eq_numCircles_toLinkCode (D : RawPD 0 0) (hD : D.IsPlanar) (s : D.State) :
    D.numCircles s = (D.toLinkCode hD).numCircles s := by
  have h := D.two_mul_foldl_joinStep_snd ((D.toLinkCode hD).smoothPerm s)
    ((D.toLinkCode hD).smooth_involutive s) ((D.toLinkCode hD).smooth_zero_two s)
  have h' := (D.toLinkCode hD).numCycles_smoothPerm_mul s
  rw [D.edgePerm_toLinkCode hD] at h'
  have e : D.numCircles s = (((List.finRange D.numCrossings).flatMap fun c =>
      [((Sum.inl (c, 0) : D.Dart), (Sum.inl ((D.toLinkCode hD).smoothPerm s (c, 0)) : D.Dart)),
        (Sum.inl (c, 2), Sum.inl ((D.toLinkCode hD).smoothPerm s (c, 2)))]).foldl
      TemperleyLiebB.joinStep (D.edge, D.loops)).2 := rfl
  have e' : (D.toLinkCode hD).loops = D.loops := rfl
  omega

/-- The bracket of a diagram without end points is the Kauffman bracket of its link diagram code
with `q` replaced by `q⁻¹`, as the coefficient of the empty pairing `e`, the only pairing of no
points: a `1`-resolution has the weight `-q⁻¹` here and the weight `-q` there. -/
theorem bracket_eq_single_invert_qBracket (D : RawPD 0 0) (hD : D.IsPlanar)
    (e : TemperleyLiebB.Diagram 0 0) :
    D.bracket = Finsupp.single e (invert (LinkPoly.qBracket (D.toLinkCode hD))) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu' : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have hd : ∀ s : D.State, TemperleyLiebB.IsDiagram (D.partner s) := fun s =>
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have hp : ∀ (s : D.State) (h : TemperleyLiebB.IsDiagram (D.partner s)), D.pairing s h = e :=
    fun s h => Subtype.ext (funext fun x => isEmptyElim x)
  unfold bracket LinkPoly.qBracket LinkPoly.qBracketAt
  rw [map_sum, Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dif_pos (hd s), hp s (hd s), hu, hu', map_mul, map_pow, map_pow, map_neg, map_add, invert_T,
    invert_T, neg_neg, D.numCircles_eq_numCircles_toLinkCode hD s, add_comm (T (-1)) (T 1)]

/-- The local writhe of a crossing of the link diagram code, in terms of the tangle diagram. -/
theorem sign_toLinkCode_eq (D : RawPD 0 0) (hD : D.IsPlanar) (o : D.Orientation) (c : D.Crossing) :
    (D.toLinkCode hD).sign (o.toLinkCode hD) c =
      if (o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != D.oddOver c then 1 else -1 := by
  have h : ∀ t : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) = t := by decide
  have e : (D.toLinkCode hD).oddOver c = D.oddOver c := h (D.oddOver c)
  unfold Diagram.PD.sign
  rw [e]
  rfl

/-- In a diagram without end points, `y(D)` is the number of positive crossings of the link
diagram code and `x(D)` the number of its negative crossings. -/
theorem yCount_xCount_eq_card_sign_toLinkCode (D : RawPD 0 0) (hD : D.IsPlanar)
    (o : D.Orientation) :
    D.yCount o =
        (Finset.univ.filter fun c => (D.toLinkCode hD).sign (o.toLinkCode hD) c = 1).card ∧
      D.xCount o =
        (Finset.univ.filter fun c => (D.toLinkCode hD).sign (o.toLinkCode hD) c = -1).card := by
  have key : ∀ (f : ZMod 4 → Bool) (v t : Bool), (∀ i, f (i + 2) = !f i) →
      ((∀ i, f (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) = !f i) ↔
        ((f 0 == f 1) != v) = !t) := by decide
  have hsm : ∀ (t : Bool) (c : D.Crossing) (i : ZMod 4),
      o.out (Sum.inl (D.smooth (fun _ => t) (c, i))) =
        (fun j => o.out (Sum.inl (c, j)))
          (if (decide (i = 1 ∨ i = 3) == D.oddOver c) = t then i + 1 else i - 1) := by
    intro t c i
    have e : D.smooth (fun _ => t) (c, i) =
        if (decide (i = 1 ∨ i = 3) == D.oddOver c) = t then (c, i + 1) else (c, i - 1) := rfl
    rw [e]
    by_cases h : (decide (i = 1 ∨ i = 3) == D.oddOver c) = t
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hpos : ∀ c : D.Crossing, (∀ i : ZMod 4,
      o.out (Sum.inl (D.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        (D.toLinkCode hD).sign (o.toLinkCode hD) c = 1 := by
    intro c
    simp only [hsm]
    rw [key (fun j => o.out (Sum.inl (c, j))) (D.oddOver c) false (fun i => o.out_opp (c, i)),
      sign_toLinkCode_eq]
    cases ((o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != D.oddOver c) <;> simp
  have hneg : ∀ c : D.Crossing, (∀ i : ZMod 4,
      o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        (D.toLinkCode hD).sign (o.toLinkCode hD) c = -1 := by
    intro c
    simp only [hsm]
    rw [key (fun j => o.out (Sum.inl (c, j))) (D.oddOver c) true (fun i => o.out_opp (c, i)),
      sign_toLinkCode_eq]
    cases ((o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != D.oddOver c) <;> simp
  exact ⟨congrArg Finset.card (Finset.filter_congr fun c _ => hpos c),
    congrArg Finset.card (Finset.filter_congr fun c _ => hneg c)⟩

/-- The normalised bracket of an oriented diagram without end points is the unnormalised Jones
polynomial of its link diagram code with `q` replaced by `q⁻¹`, as the coefficient of the empty
pairing `e`, the only pairing of no points. -/
theorem normalizedBracket_eq_single_invert_unnormalizedJones (D : RawPD 0 0) (hD : D.IsPlanar)
    (o : D.Orientation) (e : TemperleyLiebB.Diagram 0 0) :
    D.normalizedBracket o =
      Finsupp.single e
        (invert (LinkPoly.unnormalizedJones (D.toLinkCode hD) (o.toLinkCode hD))) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu' : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have hK : LinkPoly.unnormalizedJones (D.toLinkCode hD) (o.toLinkCode hD) =
      (-1) ^ D.xCount o * T 1 ^ D.yCount o * T (-1) ^ (2 * D.xCount o) *
        LinkPoly.qBracket (D.toLinkCode hD) := by
    unfold LinkPoly.unnormalizedJones LinkPoly.unnormalizedJonesAt
    rw [← (D.yCount_xCount_eq_card_sign_toLinkCode hD o).1,
      ← (D.yCount_xCount_eq_card_sign_toLinkCode hD o).2, hu, hu']
    rfl
  have hT : (T (2 * (D.xCount o : ℤ) - D.yCount o) : ℤ[T;T⁻¹]) =
      T (-1) ^ D.yCount o * T 1 ^ (2 * D.xCount o) := by
    rw [T_pow, T_pow, ← T_add]
    congr 1
    push_cast
    ring
  rw [hK]
  unfold normalizedBracket
  rw [bracket_eq_single_invert_qBracket D hD e, Finsupp.smul_single, smul_eq_mul, map_mul, map_mul,
    map_mul, map_pow, map_pow, map_pow, map_neg, map_one, invert_T, invert_T, neg_neg, hT]
  exact congrArg (Finsupp.single e) (by ring)

end RawPD

end TangleB
