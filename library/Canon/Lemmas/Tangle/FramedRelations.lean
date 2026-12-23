import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.FramedRound

/-!
# Relations between elementary framed tangles for all directions of the strands

The isotopies of `Canon.Lemmas.Tangle.FramedRound` are proved for one choice of directions of
the strands.  Here they are transferred to all directions with
`FramedTangleB.IsotopicB.transfer`: reversing strands of both sides of a relation gives the
relation for the reversed strands, since the blackboard framing does not see directions.

## Main results

* `TangleB.crossing_eq_reverse`: every crossing is the crossing of two upward strands with the
  downward strands reversed.
* `FramedTangleB.isotopic_of_isProduct_crossing_crossing`: a crossing followed by the opposite
  crossing is isotopic to two vertical strands, for all letters of the two strands.
-/

open Set

namespace TangleB

/-- The crossing with any directions of its two strands is the crossing of two upward strands
with the downward strands reversed. -/
theorem crossing_eq_reverse (pos up₀ up₁ : Bool) (r : Fin 0 → Bool) :
    crossing pos up₀ up₁ = (crossing pos true true).reverse ![!up₀, !up₁] r := by
  refine ext_of rfl rfl (fun i t => ?_) (fun j => j.elim0)
  fin_cases i
  · cases up₀ <;> rfl
  · cases up₁ <;> rfl

/-- The image of a cap does not depend on its direction. -/
theorem carrier_cap (rightward : Bool) : (cap rightward).carrier = (cap true).carrier := by
  have e : cap rightward = (cap true).reverse (fun _ => !rightward) fun j => j.elim0 :=
    ext_of rfl rfl (fun i t => by cases rightward <;> rfl) (fun j => j.elim0)
  rw [e, carrier_reverse]

/-- The image of a cup does not depend on its direction. -/
theorem carrier_cup (rightward : Bool) : (cup rightward).carrier = (cup true).carrier := by
  have e : cup rightward = (cup true).reverse (fun _ => !rightward) fun j => j.elim0 :=
    ext_of rfl rfl (fun i t => by cases rightward <;> rfl) (fun j => j.elim0)
  rw [e, carrier_reverse]

/-- The image of one vertical strand does not depend on its direction. -/
theorem carrier_strands_singleton (s : Bool) :
    (strands [s]).carrier = (strands [false]).carrier := by
  have e : strands [s] = (strands [false]).reverse (fun _ => s) fun j => j.elim0 := by
    refine ext_of rfl rfl (fun i τ => ?_) (fun j => j.elim0)
    obtain ⟨i, hi⟩ := i
    have h0 : i = 0 := by simpa using hi
    subst h0
    cases s
    · rfl
    · show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true τ =
        Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false (1 - τ)
      simp [Curve.strand]
  rw [e, carrier_reverse]

section Carrier

variable {a c a₁ c₁ a₂ c₂ b d b₁ d₁ b₂ d₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
  {T : TangleB a c} {T₁' : TangleB b₁ d₁} {T₂' : TangleB b₂ d₂} {T' : TangleB b d}

/-- Tensor products of tangles with the same images have the same image. -/
theorem IsTensor.carrier_congr (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T')
    (h₁ : T₁.carrier = T₁'.carrier) (hw : T₁.width = T₁'.width)
    (h₂ : T₂.carrier = T₂'.carrier) : T.carrier = T'.carrier := by
  rw [h.carrier_eq, h'.carrier_eq, h₁, hw, h₂]

/-- Products of tangles with the same images have the same image. -/
theorem IsProduct.carrier_congr (h : IsProduct T₁ T₂ T) (h' : IsProduct T₁' T₂' T')
    (h₁ : T₁.carrier = T₁'.carrier) (h₂ : T₂.carrier = T₂'.carrier)
    (hh : T₂.height = T₂'.height) : T.carrier = T'.carrier := by
  rw [h.carrier_eq, h'.carrier_eq, h₁, hh, h₂]

end Carrier

/-- Two vertical strands with their downward strands reversed are two upward strands. -/
theorem strands_pair_reverse (s t : Bool) (r : Fin 0 → Bool) :
    (strands [s, t]).reverse ![s, t] r = strands [false, false] := by
  refine ext_of rfl rfl (fun i τ => ?_) (fun j => j.elim0)
  fin_cases i
  · cases s
    · rfl
    · show Curve.strand _ 1 true (1 - τ) = Curve.strand _ 1 false τ
      simp [Curve.strand]
  · cases t
    · rfl
    · show Curve.strand _ 1 true (1 - τ) = Curve.strand _ 1 false τ
      simp [Curve.strand]

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- A framed tangle with the blackboard framing keeps it when components are reversed. -/
theorem IsBlackboard.reverse {T : FramedTangleB a c} (h : T.IsBlackboard) (s : Fin a → Bool)
    (r : Fin c → Bool) : (T.reverse s r).IsBlackboard :=
  ⟨fun i _ ht => h.1 i _ (TangleB.revParam_mem_Icc (s i) ht), fun j _ => h.2 j _⟩

/-- Two framed tangles with the blackboard framing and the same image have the same pairs of a
point and the framing vector there. -/
theorem pairs_eq_of_isBlackboard_of_carrier_eq {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (hc : T.carrier = T'.carrier) :
    ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T'.arc i t, T'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T'.circle j t, T'.circleFrame j t)} := by
  rw [pairs_eq_of_isBlackboard T hT, pairs_eq_of_isBlackboard T' hT', hc]

/-- **The second Reidemeister move for blackboard framings, for all directions of the strands.**
A framed tangle with the blackboard framing over a product of the crossing `X₊` or `X₋` of two
strands with the letters `s` and `t` and, on top of it, the opposite crossing of the strands
with the letters `t` and `s`, is isotopic to the two vertical strands of the word `[s, t]` with
the blackboard framing. -/
theorem isotopic_of_isProduct_crossing_crossing (pos s t : Bool) {U S : FramedTangleB 2 0}
    (hU : U.IsBlackboard)
    (hP : (TangleB.crossing (!pos) (!t) (!s)).IsProduct (TangleB.crossing pos (!s) (!t)) U.toTangleB)
    (hS : S.IsBlackboard) (hSt : S.toTangleB = TangleB.strands [s, t]) : U.IsotopicB S := by
  have hV : (S.reverse ![s, t] fun j => j.elim0).toTangleB = TangleB.strands [false, false] := by
    rw [reverse_toTangle, hSt]
    exact TangleB.strands_pair_reverse s t _
  have h₀ := isotopic_doubleCrossing (!pos) (hS.reverse _ _) hV
  have hP₀ := TangleB.isProduct_doubleCrossing (!pos)
  rw [Bool.not_not] at hP₀
  refine h₀.transfer (hP₀.width_right.trans hP.width_right.symm)
    (hP₀.height_eq.trans hP.height_eq.symm) ?_ rfl rfl (pairs_reverse S _ _) ?_ ?_
  · refine pairs_eq_of_isBlackboard_of_carrier_eq (doubleCrossing_isBlackboard _) hU ?_
    show (TangleB.doubleCrossing (!pos)).carrier = U.toTangleB.carrier
    rw [hP₀.carrier_eq, hP.carrier_eq, TangleB.crossing_carrier pos (!s) (!t),
      TangleB.crossing_carrier (!pos) (!t) (!s)]
    rfl
  · show U.toTangleB.botWord = S.toTangleB.botWord
    rw [hSt, TangleB.strands_botWord, hP.botWord_eq, TangleB.crossing_botWord]
    simp
  · show U.toTangleB.topWord = S.toTangleB.topWord
    rw [hSt, TangleB.strands_topWord, hP.topWord_eq, TangleB.crossing_topWord]
    simp

end FramedTangleB
