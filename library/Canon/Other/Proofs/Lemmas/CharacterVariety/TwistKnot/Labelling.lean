import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Clasp
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group

/-!
# Labellings of the diagram of a twist knot

Two elements `x`, `y` that satisfy the clasp relations label the arcs of the oriented diagram
`J(2, l)` by the meridians along its band.
-/

noncomputable section

namespace Canon.CharacterVariety.TwistKnot

open Canon.TwistKnot

variable {G : Type*} [Group G] {l : ℤ} {D : UnorientedDiagram}

/-- The band ends with `l` signed turns. -/
theorem signedTurns_natAbs (l : ℤ) : signedTurns l l.natAbs = l := by
  simp only [signedTurns]
  split_ifs <;> omega

/-- The label at a slot of `J(2, l)`. -/
def slotLabel (l : ℤ) (x y : G) (c : ℕ) (s : Fin 4) : G :=
  if c < l.natAbs then
    let d := signedTurns l c
    let d' := signedTurns l (c + 1)
    if firstPassOver l c then ![bandSnd x y d', bandFst x y d, bandSnd x y d, bandFst x y d] s
    else ![bandFst x y d, bandSnd x y d, bandFst x y d', bandSnd x y d] s
  else if c = l.natAbs then ![bandFst x y l, x, bandSnd x y l, x] s
  else
    let o := if Odd l.natAbs then bandFst x y l else bandSnd x y l
    ![y, o, x, o] s

/-- The labels where the two passes through the band enter and leave a crossing. -/
theorem slotLabel_band (x y : G) {c : ℕ} (hc : c < l.natAbs) :
    slotLabel l x y c (portIn l (c, firstPassOver l c)).2 = bandFst x y (signedTurns l c) ∧
    slotLabel l x y c (portOut l (c, firstPassOver l c)).2 =
      bandFst x y (signedTurns l (c + 1)) ∧
    slotLabel l x y c (portIn l (c, !firstPassOver l c)).2 =
      bandSnd x y (signedTurns l (c + 1)) ∧
    slotLabel l x y c (portOut l (c, !firstPassOver l c)).2 = bandSnd x y (signedTurns l c) := by
  have h := band_step x y l c
  cases ho : firstPassOver l c <;> cases hp : crossingPositive l c <;>
    simp [slotLabel, portIn, portOut, hc, ho, hp] at h ⊢ <;> simp [h]

/-- The labels at the clasp. -/
theorem slotLabel_clasp (l : ℤ) (x y : G) :
    let N := l.natAbs
    let o := if Odd N then bandFst x y l else bandSnd x y l
    (∀ f : ℤ → ℕ × Bool → ℕ × Fin 4, f = portIn ∨ f = portOut →
      slotLabel l x y N (f l (N, true)).2 = x ∧
        slotLabel l x y (N + 1) (f l (N + 1, true)).2 = o) ∧
    slotLabel l x y N (portIn l (N, false)).2 = bandFst x y l ∧
    slotLabel l x y N (portOut l (N, false)).2 = bandSnd x y l ∧
    slotLabel l x y (N + 1) (portIn l (N + 1, false)).2 = y ∧
    slotLabel l x y (N + 1) (portOut l (N + 1, false)).2 = x := by
  intro N o
  refine ⟨fun f hf => ?_, ?_, ?_, ?_, ?_⟩
  · rcases hf with rfl | rfl <;> cases hp : crossingPositive l N <;>
      cases hp' : crossingPositive l (N + 1) <;>
      simp [slotLabel, portIn, portOut, N, o, hp, hp']
  all_goals simp [slotLabel, portIn, portOut, N]

/-- The label where a visit leaves is the one where the next arrives. -/
theorem slotLabel_visit (hl : l ≠ 0) (x y : G) {j : ℕ} (hj : j < 2 * l.natAbs + 4) :
    slotLabel l x y (visit l j).1 (portOut l (visit l j)).2 =
      slotLabel l x y (visit l (j + 1)).1 (portIn l (visit l (j + 1))).2 := by
  obtain ⟨hover, hAi, hAo, hBi, hBo⟩ := slotLabel_clasp l x y
  obtain ⟨hA, hB⟩ := hover portOut (.inr rfl)
  obtain ⟨hA', hB'⟩ := hover portIn (.inl rfl)
  have hd : signedTurns l l.natAbs = l := signedTurns_natAbs l
  have h0 : signedTurns l 0 = 0 := by simp [signedTurns]
  have hN0 : 0 < l.natAbs := by omega
  generalize hN : l.natAbs = N at *
  have hband := fun c (hc : c < N) => slotLabel_band (l := l) x y (hN.symm ▸ hc)
  obtain rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨h3, h4⟩ | rfl | rfl :
      j = 0 ∨ (0 < j ∧ j < N) ∨ j = N ∨ j = N + 1 ∨ j = N + 2 ∨
        (N + 2 < j ∧ j < 2 * N + 2) ∨ j = 2 * N + 2 ∨ j = 2 * N + 3 := by omega
  · simp [visit, hN, hA, hband 0 hN0, h0, bandFst, show 1 ≤ N by omega]
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
    simp [visit, hN, hband c (by omega), hband (c + 1) h2, show c + 1 ≤ N by omega,
      show c + 2 ≤ N by omega]
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
    by_cases he : Odd (c + 1) <;>
      simp [visit, hN, hband c (by omega), hB', hAi, hd, he]
  · by_cases he : Odd N <;> simp [visit, hN, hB, hB', hAi, hAo, he]
  · have hm : 2 * N + 2 - (N + 3) = N - 1 := by omega
    have hm' : N - 1 + 1 = N := by omega
    by_cases he : Odd N <;>
      simp [visit, hN, hB, hAo, hband (N - 1) (by omega), he, hm, hm', hd,
        show N + 3 ≤ 2 * N + 2 by omega]
  · obtain ⟨c, hc⟩ : ∃ c, 2 * N + 2 - (j + 1) = c := ⟨_, rfl⟩
    simp [visit, hN, hband c (by omega), hband (c + 1) (by omega), hc,
      show 2 * N + 2 - j = c + 1 by omega, show ¬ j ≤ N by omega, show ¬ j + 1 ≤ N by omega,
      show j ≠ N by omega, show j ≠ N + 1 by omega, show j ≠ N + 2 by omega,
      show j ≤ 2 * N + 2 by omega, show j + 1 ≤ 2 * N + 2 by omega, show j ≠ 0 by omega]
  · simp [visit, hN, hband 0 hN0, hBi, h0, bandSnd, show ¬ 2 * N + 2 ≤ N by omega,
      show ¬ 2 * N + 3 ≤ N by omega, show 2 * N + 2 ≠ N by omega,
      show 2 * N + 2 ≠ N + 1 by omega, hN0.ne']
  · simp [visit, hN, hBo, hA', show ¬ 2 * N + 3 ≤ N by omega, show ¬ 2 * N + 4 ≤ N by omega,
      show 2 * N + 3 ≠ N + 1 by omega, show 2 * N + 3 ≠ N + 2 by omega,
      show 2 * N + 3 ≠ N by omega]

/-- A slot leaves some visit of the traversal or enters the next. -/
theorem exists_traversal_slot (hl : l ≠ 0) (hD : HasTwistCode l D)
    (x : Fin (orientedDiagram hl hD).numCrossings × Fin 4) :
    ∃ j < 2 * l.natAbs + 4,
      x = ((traversal hl hD j).1,
        (orientedDiagram hl hD).outSlot (traversal hl hD j).1 (traversal hl hD j).2) ∨
      x = ((traversal hl hD (j + 1)).1,
        (orientedDiagram hl hD).inSlot (traversal hl hD (j + 1)).1
          (traversal hl hD (j + 1)).2) := by
  obtain ⟨c, s⟩ := x
  have hc : (c : ℕ) < l.natAbs + 2 := lt_of_lt_of_eq c.isLt hD.1
  obtain ⟨b, hb⟩ := exists_port l c s
  obtain ⟨j, hj, hv⟩ := exists_visit l hc b
  have hfst : ∀ i, visit l i = ((c : ℕ), b) → traversal hl hD i = (c, b) := fun i hi =>
    Prod.ext (Fin.ext (congrArg Prod.fst hi :)) (congrArg Prod.snd hi :)
  rcases hb with hb | hb
  · obtain ⟨k, hk, hkv⟩ : ∃ k < 2 * l.natAbs + 4, visit l (k + 1) = visit l j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine ⟨2 * l.natAbs + 3, by omega, ?_⟩
        simp only [visit]
        split_ifs <;> first | rfl | omega
      · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj0]⟩
    refine ⟨k, hk, .inr ?_⟩
    rw [hfst _ (hkv.trans hv)]
    exact Prod.ext rfl (congrArg Prod.snd hb :)
  · refine ⟨j, hj, .inl ?_⟩
    rw [hfst _ hv]
    exact Prod.ext rfl (congrArg Prod.snd hb :)

/-- Elements with the clasp relations label the diagram. -/
theorem isWirtingerLabelling_slotLabel (hl : l ≠ 0) (hD : HasTwistCode l D) {x y : G}
    (h : ClaspRelations l x y) :
    (orientedDiagram hl hD).IsWirtingerLabelling fun z => slotLabel l x y z.1 z.2 where
  edge z := by
    obtain ⟨j, hj, hz | hz⟩ := exists_traversal_slot hl hD z
    · rw [hz, edge_traversal hl hD hj]
      exact (slotLabel_visit hl x y hj).symm
    · rw [hz, ← edge_traversal hl hD hj]
      erw [(orientedDiagram hl hD).edge_edge, edge_traversal hl hD hj]
      exact slotLabel_visit hl x y hj
  upper c := by
    simp only [slotLabel]
    split_ifs <;> rfl
  lower c := by
    have hc : (c : ℕ) < l.natAbs + 2 := lt_of_lt_of_eq c.isLt hD.1
    show _ = if crossingPositive l c = true then _ else _
    have hstep := band_step x y l c
    rcases Nat.even_or_odd l.natAbs with he | he
    · obtain ⟨h1, h2⟩ := h.1 (Int.natAbs_even.1 he)
      obtain hcN | hcN | hcN : (c : ℕ) < l.natAbs ∨ (c : ℕ) = l.natAbs ∨
          (c : ℕ) = l.natAbs + 1 := by omega
      · cases ho : firstPassOver l c <;> by_cases hneg : l < 0 <;>
          simp [slotLabel, crossingPositive, hcN, ho, hneg] at hstep ⊢ <;>
          simp [hstep, mul_assoc]
      · simp [slotLabel, crossingPositive, hcN, Nat.not_odd_iff_even.2 he, h1]
      · simpa [slotLabel, crossingPositive, hcN, Nat.not_odd_iff_even.2 he] using h2
    · obtain ⟨h1, h2⟩ := h.2 (Int.natAbs_odd.1 he)
      obtain hcN | hcN | hcN : (c : ℕ) < l.natAbs ∨ (c : ℕ) = l.natAbs ∨
          (c : ℕ) = l.natAbs + 1 := by omega
      · cases ho : firstPassOver l c <;> by_cases hneg : l < 0 <;>
          simp [slotLabel, crossingPositive, hcN, ho, hneg] at hstep ⊢ <;>
          simp [hstep, mul_assoc]
      · simp [slotLabel, crossingPositive, hcN, he, h1]
      · simpa [slotLabel, crossingPositive, hcN, he] using h2

end Canon.CharacterVariety.TwistKnot

end
