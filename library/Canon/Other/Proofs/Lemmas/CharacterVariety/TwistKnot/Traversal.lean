import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Labelling
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube

/-!
# The lower turns along the diagram of a twist knot

Along the traversal of the oriented diagram `J(2, l)` the meridians of the two passes through the
band, the products of the lower turns and the sums of their exponents are those of the band, and
the two last crossings give the clasp relations.
-/

noncomputable section

namespace Canon.CharacterVariety.TwistKnot

open Canon.TwistKnot LinkDiagram

/-- At a visit the arc is conjugated by the upper arc with the exponent of the visit, and at an
upper visit it is the upper arc. -/
theorem arcGen_step {D : LinkDiagram} {v v' : Fin D.numCrossings × Bool}
    (h : D.edge (v.1, D.outSlot v.1 v.2) = (v'.1, D.inSlot v'.1 v'.2)) :
    D.arcGen (v'.1, D.outSlot v'.1 v'.2) =
        D.arcGen (v'.1, 1) ^ D.longitudeExponent v' * D.arcGen (v.1, D.outSlot v.1 v.2) *
          (D.arcGen (v'.1, 1) ^ D.longitudeExponent v')⁻¹ ∧
      (v'.2 = true → D.arcGen (v.1, D.outSlot v.1 v.2) = D.arcGen (v'.1, 1)) := by
  have hW := D.isWirtingerLabelling_arcGen
  rw [← hW.edge (v.1, D.outSlot v.1 v.2), h]
  obtain ⟨c, b⟩ := v'
  cases b <;> cases hp : D.isPositive c <;>
    simp [outSlot, inSlot, hp, longitudeExponent, sign, hW.lower, hW.upper]

variable {l : ℤ} {D : UnorientedDiagram} (hl : l ≠ 0) (hD : HasTwistCode l D)

/-- The generator of the arc by which the traversal leaves a visit. -/
def segment (j : ℕ) : (orientedDiagram hl hD).WirtingerGroup :=
  (orientedDiagram hl hD).arcGen ((traversal hl hD j).1,
    (orientedDiagram hl hD).outSlot (traversal hl hD j).1 (traversal hl hD j).2)

/-- The upper arc at a visit, to the exponent of the visit. -/
def turn (j : ℕ) : (orientedDiagram hl hD).WirtingerGroup :=
  (orientedDiagram hl hD).arcGen ((traversal hl hD j).1, 1) ^
    (orientedDiagram hl hD).longitudeExponent (traversal hl hD j)

/-- The product of the turns of the first visits, later ones on the left. -/
def turnProduct (j : ℕ) : (orientedDiagram hl hD).WirtingerGroup :=
  ((List.range j).map fun i => turn hl hD (i + 1)).reverse.prod

/-- The sum of the exponents of the first visits. -/
def turnCount (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, (orientedDiagram hl hD).longitudeExponent (traversal hl hD (i + 1))

/-- One more visit. -/
theorem turnProduct_succ (j : ℕ) :
    turnProduct hl hD (j + 1) = turn hl hD (j + 1) * turnProduct hl hD j ∧
      turnCount hl hD (j + 1) = turnCount hl hD j +
        (orientedDiagram hl hD).longitudeExponent (traversal hl hD (j + 1)) := by
  simp [turnProduct, turnCount, List.range_succ, Finset.sum_range_succ]

/-- The visits of the traversal change the meridian by the turns. -/
theorem segment_succ {j c : ℕ} {b : Bool} (hj : j < 2 * l.natAbs + 4)
    (hc : c < l.natAbs + 2) (hv : visit l (j + 1) = (c, b)) :
    turn hl hD (j + 1) = (if b then 1 else
        (orientedDiagram hl hD).arcGen (crossing (D := D) hD c hc, 1) ^
          (if crossingPositive l c then (1 : ℤ) else -1)) ∧
      segment hl hD (j + 1) = turn hl hD (j + 1) * segment hl hD j * (turn hl hD (j + 1))⁻¹ ∧
      (b = true → segment hl hD j = (orientedDiagram hl hD).arcGen (crossing (D := D) hD c hc, 1) ∧
        segment hl hD (j + 1) = segment hl hD j) ∧
      (orientedDiagram hl hD).longitudeExponent (traversal hl hD (j + 1)) =
        if b then 0 else if crossingPositive l c then 1 else -1 := by
  have ht : traversal hl hD (j + 1) = (crossing (D := D) hD c hc, b) :=
    Prod.ext (Fin.ext (congrArg Prod.fst hv :)) (congrArg Prod.snd hv :)
  obtain ⟨h1, h2⟩ := arcGen_step (edge_traversal hl hD hj)
  have he : (orientedDiagram hl hD).longitudeExponent (traversal hl hD (j + 1)) =
      if b then 0 else if crossingPositive l c then 1 else -1 := by
    rw [ht]
    rfl
  have hT : turn hl hD (j + 1) = (if b then 1 else
      (orientedDiagram hl hD).arcGen (crossing (D := D) hD c hc, 1) ^
        (if crossingPositive l c then (1 : ℤ) else -1)) := by
    rw [turn, he, ht]
    cases b <;> simp
  refine ⟨hT, h1, fun hb => ?_, he⟩
  subst hb
  refine ⟨(h2 (congrArg Prod.snd ht)).trans (congrArg _ (Prod.ext (congrArg Prod.fst ht :) rfl)),
    ?_⟩
  show _ = _
  rw [show segment hl hD (j + 1) = turn hl hD (j + 1) * segment hl hD j *
    (turn hl hD (j + 1))⁻¹ from h1, hT, if_pos rfl, one_mul, inv_one, mul_one]

/-- The meridians, the turns and their exponents along the band. -/
theorem band_turns {c : ℕ} (hc : c ≤ l.natAbs) :
    let x := segment hl hD 0
    let y := segment hl hD (2 * l.natAbs + 2)
    let d := signedTurns l c
    let j := 2 * l.natAbs + 2 - c
    segment hl hD c = bandFst x y d ∧ segment hl hD j = bandSnd x y d ∧
      turnProduct hl hD c = bandTurnFst x y d ∧
      turnProduct hl hD (2 * l.natAbs + 2) = bandTurnSnd x y d * turnProduct hl hD j ∧
      turnCount hl hD c = -(d / 2) ∧
      turnCount hl hD (2 * l.natAbs + 2) = -((d + 1) / 2) + turnCount hl hD j := by
  induction c with
  | zero => simp [signedTurns, bandFst, bandSnd, bandTurnFst, bandTurnSnd, turnProduct, turnCount]
  | succ c ih =>
    dsimp only at ih ⊢
    obtain ⟨iX, iY, iT, iS, ip, iq⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, 2 * l.natAbs + 2 - (c + 1) = k := ⟨_, rfl⟩
    have hk1 : 2 * l.natAbs + 2 - c = k + 1 := by omega
    rw [hk1] at iY iS iq
    have hv1 : visit l (c + 1) = (c, firstPassOver l c) := by
      simp [visit, show c + 1 ≤ l.natAbs by omega]
    have hv2 : visit l (k + 1) = (c, !firstPassOver l c) := by
      simp [visit, show ¬ k + 1 ≤ l.natAbs by omega, show k ≠ l.natAbs by omega,
        show k ≠ l.natAbs + 1 by omega, show k + 1 ≤ 2 * l.natAbs + 2 by omega,
        show 2 * l.natAbs + 2 - (k + 1) = c by omega]
    obtain ⟨hT, hs, hover, he⟩ := segment_succ hl hD (j := c) (by omega) (by omega) hv1
    obtain ⟨hT', hs', hover', he'⟩ := segment_succ hl hD (j := k) (by omega) (by omega) hv2
    have hp := turnProduct_succ hl hD c
    have hp' := turnProduct_succ hl hD k
    have hε : crossingPositive l c = decide (l < 0) := by
      simp [crossingPositive, show c < l.natAbs by omega]
    obtain ⟨ho, hu⟩ := band_step (segment hl hD 0) (segment hl hD (2 * l.natAbs + 2)) l c
    rw [hp'.1] at iS
    rw [hp'.2] at iq
    rw [hk]
    by_cases hb : firstPassOver l c = true
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ho hb
      simp only [hb, Bool.not_true, if_true, Bool.false_eq_true, if_false, hε] at hT hT' he he'
      obtain ⟨ha, hb'⟩ := hover hb
      rw [← ha] at hT'
      rw [hT', iX] at hs' iS
      rw [he'] at iq
      refine ⟨hb'.trans (iX.trans e1.symm), ?_, ?_, ?_, ?_, ?_⟩
      · rw [e2, ← iY, hs']
        by_cases h : l < 0 <;> simp [h, mul_assoc]
      · rw [hp.1, hT, one_mul, iT, e3]
      · rw [iS, e4]
        by_cases h : l < 0 <;> simp [h, mul_assoc]
      · rw [hp.2, he, add_zero, ip, e5]
      · rw [iq, e6]
        by_cases h : l < 0 <;> simp [h] <;> ring
    · rw [Bool.not_eq_true] at hb
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hu hb
      simp only [hb, Bool.not_false, if_true, Bool.false_eq_true, if_false, hε] at hT hT' he he'
      obtain ⟨ha, hb'⟩ := hover' (by simp [hb])
      rw [← ha, ← hb', iY] at hT
      rw [hT', one_mul] at iS
      rw [he', add_zero] at iq
      refine ⟨?_, hb'.symm.trans (iY.trans e1.symm), ?_, ?_, ?_, ?_⟩
      · rw [e2, hs, hT, iX]
        by_cases h : l < 0 <;> simp [h]
      · rw [hp.1, hT, iT, e4]
        by_cases h : l < 0 <;> simp [h]
      · rw [iS, e3]
      · rw [hp.2, he, ip, e5]
        by_cases h : l < 0 <;> simp [h] <;> ring
      · rw [iq, e6]

/-- The meridian at the start and the one before the band satisfy the clasp relations, and the
whole product of the turns and the sum of their exponents are as at the clasp. -/
theorem clasp_turns :
    let x := segment hl hD 0
    let y := segment hl hD (2 * l.natAbs + 2)
    ClaspRelations l x y ∧
      (Even l → turnCount hl hD (2 * l.natAbs + 4) = -(l / 2) - (l + 1) / 2 - 2 ∧
        turnProduct hl hD (2 * l.natAbs + 4) = (bandSnd x y l)⁻¹ *
          (bandTurnSnd x y l * (x⁻¹ * bandTurnFst x y l))) ∧
      (Odd l → turnCount hl hD (2 * l.natAbs + 4) = -(l / 2) - (l + 1) / 2 + 2 ∧
        turnProduct hl hD (2 * l.natAbs + 4) = bandFst x y l *
          (bandTurnSnd x y l * (x * bandTurnFst x y l))) := by
  intro x y
  obtain ⟨iX, iY, iT, iS, ip, iq⟩ := band_turns hl hD (c := l.natAbs) le_rfl
  simp only [signedTurns_natAbs] at iX iY iT iS ip iq
  have hvA : visit l (2 * l.natAbs + 3 + 1) = (l.natAbs, true) := by
    simp only [visit]
    split_ifs <;> first | rfl | omega
  have hvB : visit l (2 * l.natAbs + 2 + 1) = (l.natAbs + 1, false) := by
    simp [visit, show ¬ 2 * l.natAbs + 3 ≤ l.natAbs by omega,
      show 2 * l.natAbs + 1 ≠ l.natAbs by omega, show 2 * l.natAbs + 2 ≠ l.natAbs by omega]
  rw [show 2 * l.natAbs + 2 - l.natAbs = l.natAbs + 2 by omega] at iY iS iq
  obtain ⟨hA, -, hAo, heA⟩ := segment_succ hl hD (by omega) (by omega) hvA
  obtain ⟨hB, hsB, -, heB⟩ := segment_succ hl hD (by omega) (by omega) hvB
  obtain ⟨hAo', hx'⟩ := hAo rfl
  have hx : segment hl hD (2 * l.natAbs + 3) = x := by
    rw [← hx', show x = segment hl hD 0 from rfl]
    simp only [segment, (traversal_period hl hD).1]
  rw [hx] at hAo'
  have hp3 := turnProduct_succ hl hD (2 * l.natAbs + 3)
  have hp2 := turnProduct_succ hl hD (2 * l.natAbs + 2)
  have hp1 := turnProduct_succ hl hD (l.natAbs + 1)
  have hp0 := turnProduct_succ hl hD l.natAbs
  rw [hp1.1, hp0.1] at iS
  rw [hp1.2, hp0.2] at iq
  constructor
  · constructor <;> intro he
    · have he' : ¬ Odd l.natAbs := Nat.not_odd_iff_even.2 (Int.natAbs_even.2 he)
      have hv1 : visit l (l.natAbs + 1) = (l.natAbs, false) := by simp [visit, he']
      have hv2 : visit l (l.natAbs + 1 + 1) = (l.natAbs + 1, true) := by simp [visit, he']
      obtain ⟨h1, hs1, -, -⟩ := segment_succ hl hD (by omega) (by omega) hv1
      obtain ⟨-, -, ho2, -⟩ := segment_succ hl hD (by omega) (by omega) hv2
      obtain ⟨ha, hb⟩ := ho2 rfl
      rw [show l.natAbs + 1 + 1 = l.natAbs + 2 from rfl, iY] at hb
      rw [← hb] at ha
      simp [crossingPositive, he', ← hAo', ← ha] at h1 hB
      refine ⟨?_, ?_⟩
      · rw [hb, hs1, h1, iX, inv_inv]
      · exact hx.symm.trans (hsB.trans (by rw [hB, inv_inv]))
    · have he' : Odd l.natAbs := Int.natAbs_odd.2 he
      have hv1 : visit l (l.natAbs + 1) = (l.natAbs + 1, true) := by simp [visit, he']
      have hv2 : visit l (l.natAbs + 1 + 1) = (l.natAbs, false) := by simp [visit, he']
      obtain ⟨-, -, ho1, -⟩ := segment_succ hl hD (by omega) (by omega) hv1
      obtain ⟨h2, hs2, -, -⟩ := segment_succ hl hD (by omega) (by omega) hv2
      obtain ⟨ha, hb⟩ := ho1 rfl
      rw [iX] at ha hb
      simp [crossingPositive, he', ← hAo', ← ha] at h2 hB
      refine ⟨?_, ?_⟩
      · rw [← iY, show l.natAbs + 2 = l.natAbs + 1 + 1 from rfl, hs2, h2, hb]
      · exact hx.symm.trans (hsB.trans (by rw [hB]))
  constructor <;> intro he
  · have he' : ¬ Odd l.natAbs := Nat.not_odd_iff_even.2 (Int.natAbs_even.2 he)
    have hv1 : visit l (l.natAbs + 1) = (l.natAbs, false) := by simp [visit, he']
    have hv2 : visit l (l.natAbs + 1 + 1) = (l.natAbs + 1, true) := by simp [visit, he']
    obtain ⟨h1, -, -, e1⟩ := segment_succ hl hD (by omega) (by omega) hv1
    obtain ⟨h2, -, ho2, e2⟩ := segment_succ hl hD (by omega) (by omega) hv2
    obtain ⟨ha, hb⟩ := ho2 rfl
    rw [show l.natAbs + 1 + 1 = l.natAbs + 2 from rfl, iY] at hb
    rw [← hb] at ha
    simp [crossingPositive, he', ← hAo', ← ha] at h1 hB heB e1 heA e2 h2 hA
    refine ⟨?_, ?_⟩
    · rw [hp3.2, hp2.2, iq, heB, heA, e1, e2, ip]
      ring
    · rw [hp3.1, hp2.1, iS, hB, hA, h1, h2, iT]
      simp only [x, y, one_mul]
  · have he' : Odd l.natAbs := Int.natAbs_odd.2 he
    have hv1 : visit l (l.natAbs + 1) = (l.natAbs + 1, true) := by simp [visit, he']
    have hv2 : visit l (l.natAbs + 1 + 1) = (l.natAbs, false) := by simp [visit, he']
    obtain ⟨h1, -, ho1, e1⟩ := segment_succ hl hD (by omega) (by omega) hv1
    obtain ⟨h2, -, -, e2⟩ := segment_succ hl hD (by omega) (by omega) hv2
    obtain ⟨ha, hb⟩ := ho1 rfl
    rw [iX] at ha
    simp [crossingPositive, he', ← hAo', ← ha] at h2 hB heB e1 heA e2 h1 hA
    refine ⟨?_, ?_⟩
    · rw [hp3.2, hp2.2, iq, heB, heA, e1, e2, ip]
      ring
    · rw [hp3.1, hp2.1, iS, hB, hA, h1, h2, iT]
      simp only [x, y, one_mul]

end Canon.CharacterVariety.TwistKnot

end
