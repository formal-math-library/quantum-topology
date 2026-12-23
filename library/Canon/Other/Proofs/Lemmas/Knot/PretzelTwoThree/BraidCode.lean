import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Code
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges

/-!
# The `(-2, 3, 2n + 1)` pretzel as a closed braid

The pretzel diagram `(-2, 3, q)`, `q` odd, is the closed three-braid `σ₁^q σ₂ σ₁³ σ₂`: the band
of `q` half twists is the power, read backwards, and the crossings of the band of `-2` are the
two letters `σ₂`.

## Main definitions

* `Canon.PretzelTwoThree.braidWord`

## Main results

* `Canon.PretzelTwoThree.closureDiagram_braidWord_isIso`
-/

noncomputable section

namespace Canon

namespace UnorientedVirtualTangleDiagram

open Sum

/-- The code of a tangle with a vertical band of `|a|` crossings. -/
theorem hasSlotCode_verticalBand {a : ℤ} (ha : a ≠ 0) :
    (rationalTangle [0, a]).HasSlotCode a.natAbs
      (Sum.map id (· + 1) ∘ bandPort a.natAbs (if a < 0 then 1 else 0) ∘ Sum.map id (· + 3)) := by
  have hz : zeroTangle.HasSlotCode 0 (bandPort 0 0) := by
    simpa [integerTangle] using hasSlotCode_integerTangle 0
  have h0 : ((rationalTangleAux true []).quarterTurnBack).HasSlotCode 0 (bandPort 0 0) := by
    refine ((hz.renumberEnds (Equiv.addRight (1 : Fin 4))).renumberEnds
      (Equiv.addRight (-1 : Fin 4))).congr (fun c hc => absurd hc (Nat.not_lt_zero c)) fun i => ?_
    fin_cases i <;> decide
  have hb : (integerTangle (-a)).HasSlotCode a.natAbs
      (bandPort a.natAbs (if a < 0 then 1 else 0)) := by
    simpa using hasSlotCode_integerTangle (-a)
  set N := a.natAbs
  set o : Fin 4 := if a < 0 then 1 else 0
  have hN : N ≠ 0 := by omega
  have e3 : ⇑(Equiv.addRight (1 : Fin 4)).symm = (· + 3) := funext fun i => by revert i; decide
  have h1 := (h0.sum hb (by simp [bandPort]) (by simp [bandPort, hN])).renumberEnds
    (Equiv.addRight (1 : Fin 4))
  rw [e3, show ⇑(Equiv.addRight (1 : Fin 4)) = (· + 1) from rfl, Nat.zero_add] at h1
  have hi0 : (integerTangle 0).HasSlotCode 0 (bandPort 0 0) := by
    simpa using hasSlotCode_integerTangle 0
  refine (h1.sum hi0 (by simp [sumPort, bandPort, hN]) (by simp [bandPort])).congr
    (fun c hc s => ?_) fun i => ?_
  · obtain ⟨d, rfl⟩ : ∃ d, s = d - o := ⟨s + o, by simp⟩
    fin_cases d <;> rcases eq_or_ne (c + 1) N with h | h <;> rcases c with _ | c <;>
      simp [sumPort, bandPort, hN, h] <;> split_ifs <;> simp_all
  · fin_cases i <;> simp [sumPort, bandPort, hN]

/-- The numerator closure is the denominator closure of the tangle with renumbered ends. -/
theorem exists_renumberEnds_denominatorClosure :
    ∃ σ : Fin 4 ≃ Fin 4, ⇑σ = ![0, 3, 1, 2] ∧ ⇑σ.symm = ![0, 2, 3, 1] ∧
      ∀ T : UnorientedVirtualTangleDiagram 4,
        denominatorClosure (T.renumberEnds σ) = numeratorClosure T := by
  set σ : Fin 4 ≃ Fin 4 := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
  refine ⟨σ, rfl, rfl, fun T => ?_⟩
  set e : Fin 4 ≃ Fin 4 := σ.symm
  have h : (T.renumberEnds σ).renumberEnds e = T := by
    have key : ∀ z : (Fin T.numCrossings × Fin 4) ⊕ Fin 4,
        Equiv.sumCongr (Equiv.refl _) e (Equiv.sumCongr (Equiv.refl _) σ z) = z := by
      rintro (y | i)
      · rfl
      · simp [e]
    unfold renumberEnds
    congr 1
    refine Equiv.ext fun x => ?_
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
    rw [← key x]
    simp only [Equiv.symm_apply_apply]
    rw [key, key]
  exact congrArg (fun U => ((U.joinLastEnds (b := 2)).joinLastEnds).toUnorientedDiagram) h

/-- The edges of the pretzel diagram `(-2, 3, ±N)`: the bands take the crossings in order. -/
def pretzelPort (N : ℕ) (o : Fin 4) : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4 :=
  Sum.map id ![0, 3, 1, 2] ∘
    sumPort 5
      (sumPort 2
        (sumPort 0 (bandPort 0 0) (Sum.map id (· + 1) ∘ bandPort 2 1 ∘ Sum.map id (· + 3)))
        (Sum.map id (· + 1) ∘ bandPort 3 0 ∘ Sum.map id (· + 3)))
      (Sum.map id (· + 1) ∘ bandPort N o ∘ Sum.map id (· + 3)) ∘
    Sum.map id ![0, 2, 3, 1]

/-- The code of the pretzel diagram `(-2, 3, q)`. -/
theorem pretzelDiagram_slotCode {q : ℤ} (hq : q ≠ 0) :
    (pretzelDiagram [-2, 3, q]).numCrossings = 5 + q.natAbs ∧
      ∀ x, closurePort (pretzelPort q.natAbs (if q < 0 then 1 else 0)) ((x.1 : ℕ), x.2) =
        ((((pretzelDiagram [-2, 3, q]).edge x).1 : ℕ), ((pretzelDiagram [-2, 3, q]).edge x).2) := by
  obtain ⟨σ, hσ, hσ', hcl⟩ := exists_renumberEnds_denominatorClosure
  have hz : zeroTangle.HasSlotCode 0 (bandPort 0 0) := by
    simpa [integerTangle] using hasSlotCode_integerTangle 0
  have h1 := hasSlotCode_verticalBand (a := -2) (by norm_num)
  have h2 := hasSlotCode_verticalBand (a := 3) (by norm_num)
  have h3 := hasSlotCode_verticalBand hq
  have hN : q.natAbs ≠ 0 := by omega
  norm_num at h1 h2
  have H := ((((hz.sum h1 (by decide) (by decide)).sum h2 (by decide) (by decide)).sum h3
    (by decide) (by simp [bandPort, hN]))).renumberEnds σ
  rw [hσ, hσ'] at H
  have hd := H.denominatorClosure fun i => by
    fin_cases i <;> simp [sumPort, bandPort, hN]
  exact (congrArg (fun U : UnorientedDiagram => U.numCrossings = 5 + q.natAbs ∧
    ∀ x : Fin U.numCrossings × Fin 4,
      closurePort (pretzelPort q.natAbs (if q < 0 then 1 else 0)) ((x.1 : ℕ), x.2) =
        (((U.edge x).1 : ℕ), (U.edge x).2)) (hcl _)).mp hd

end UnorientedVirtualTangleDiagram

namespace PretzelTwoThree

open UnorientedVirtualTangleDiagram

/-- The word `σ₁^(2n+1) σ₂ σ₁³ σ₂` of three strands. -/
def braidWord (n : ℤ) : BraidWord 3 :=
  List.replicate (2 * n + 1).natAbs (0, decide (0 < 2 * n + 1)) ++
    [(1, true), (0, true), (0, true), (0, true), (1, true)]

/-- The crossing of the pretzel diagram `(-2, 3, ±N)` at a letter of the word. -/
def bandCrossing (N k : ℕ) : ℕ :=
  if k < N then N + 4 - k else if k = N then 0 else if k = N + 4 then 1 else k + 1 - N

/-- The position right of the `k`-th letter: the letters `N` and `N + 4` are the two `σ₂`. -/
def rightPos (N k : ℕ) : Fin 3 := if k = N ∨ k = N + 4 then 2 else 1

/-- The sign of the `k`-th letter, `pos` being that of the power. -/
def letterSign (N : ℕ) (pos : Bool) (k : ℕ) : Bool := if k < N then pos else true

/-- Whether the slots of the crossing at the `k`-th letter are turned in the pretzel diagram. -/
def isTurned (N : ℕ) (pos : Bool) (k : ℕ) : Bool := if k < N then pos else k == N

/-- The letter that follows the `k`-th in a position. -/
def nextLetter (N : ℕ) (p : Fin 3) (k : ℕ) : ℕ :=
  if p = 0 then
    if k + 1 < N then k + 1 else if k + 1 = N then N + 1 else if k < N + 3 then k + 1 else 0
  else if p = 1 then (if k + 1 < N + 5 then k + 1 else 0)
  else if k = N then N + 4 else N

/-- The next letter in a position touches that position. -/
theorem nextLetter_touches {N : ℕ} (hN : N ≠ 0) (p : Fin 3) (k : ℕ)
    (hp : if k = N ∨ k = N + 4 then p ≠ 0 else p ≠ 2) :
    if nextLetter N p k = N ∨ nextLetter N p k = N + 4 then p ≠ 0 else p ≠ 2 := by
  fin_cases p <;> simp [nextLetter] at hp ⊢
  · refine ⟨?_, ?_⟩ <;> split_ifs <;> first | omega | simp
  · omega

/-- At a crossing of the long band, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_band {N k : ℕ} (hk : k < N) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (N + 4 - k, BraidWord.slotAt pos true (decide (p = 1)) + if pos then 2 else 0) =
      (bandCrossing N (nextLetter N p k),
        BraidWord.slotAt (letterSign N pos (nextLetter N p k)) false
          (decide (p = rightPos N (nextLetter N p k))) +
            if isTurned N pos (nextLetter N p k) then 2 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := Nat.exists_eq_add_of_le hk
  have e : k + 1 + d + 4 - k = 5 + d := by omega
  rw [e]
  rcases d with _ | d
  · fin_cases p
    · cases pos <;> simp [bandCrossing, nextLetter, rightPos, letterSign, isTurned, closurePort,
        pretzelPort, sumPort, bandPort, BraidWord.slotAt]
    · cases pos <;> simp [bandCrossing, nextLetter, rightPos, letterSign, isTurned, closurePort,
        pretzelPort, sumPort, bandPort, BraidWord.slotAt]
    · exact absurd rfl hp
  · have h1 : k + 1 < k + 1 + (d + 1) := by omega
    have h2 : k + 1 < k + 1 + (d + 1) + 5 := by omega
    have h4 : k + 1 + (d + 1) + 4 - (k + 1) = 5 + d := by omega
    have h5 : k ≠ k + 1 + (d + 1) + 3 := by omega
    fin_cases p
    · cases pos <;> simp [bandCrossing, nextLetter, rightPos, letterSign, isTurned, closurePort,
        pretzelPort, sumPort, bandPort, BraidWord.slotAt, h1, h4, h5]
    · cases pos <;> simp [bandCrossing, nextLetter, rightPos, letterSign, isTurned, closurePort,
        pretzelPort, sumPort, bandPort, BraidWord.slotAt, h1, h2, h4, h5]
    · exact absurd rfl hp

/-- The data of the first and of the last five letters of the word. -/
theorem letterData {N : ℕ} (hN : N ≠ 0) (pos : Bool) :
    (∀ j : Fin 5, bandCrossing N (N + j) = ![0, 2, 3, 4, 1] j ∧
      rightPos N (N + j) = ![2, 1, 1, 1, 2] j ∧ letterSign N pos (N + j) = true ∧
      isTurned N pos (N + j) = decide (j = 0)) ∧
    (bandCrossing N 0 = 5 + (N - 1) ∧ rightPos N 0 = 1 ∧ letterSign N pos 0 = pos ∧
      isTurned N pos 0 = pos) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [bandCrossing, rightPos, letterSign, isTurned] <;> omega
  · simp [bandCrossing, rightPos, letterSign, isTurned, Nat.pos_of_ne_zero hN, hN.symm]
    omega

/-- At the letter `N`, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail0 {N : ℕ} (hN : N ≠ 0) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 0) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N N, BraidWord.slotAt (letterSign N pos N) true (decide (p = rightPos N N)) +
          if isTurned N pos N then 2 else 0) =
      (bandCrossing N (nextLetter N p N),
        BraidWord.slotAt (letterSign N pos (nextLetter N p N)) false
          (decide (p = rightPos N (nextLetter N p N))) +
            if isTurned N pos (nextLetter N p N) then 2 else 0) := by
  obtain ⟨hT, z0, z1, z2, z3⟩ := letterData hN pos
  obtain ⟨a0, a1, a2, a3⟩ := hT 0
  obtain ⟨b0, b1, b2, b3⟩ := hT 1
  obtain ⟨e0, e1, e2, e3⟩ := hT 4
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3 e0 e1 e2 e3
  obtain rfl | rfl : p = 1 ∨ p = 2 := by revert hp; revert p; decide
  · rw [show nextLetter N 1 (N) = N + 1 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [a0, a1, a2, a3, b0, b1, b2, b3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]
  · rw [show nextLetter N 2 (N) = N + 4 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [a0, a1, a2, a3, e0, e1, e2, e3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN] <;> decide

/-- At the letter `N + 1`, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail1 {N : ℕ} (hN : N ≠ 0) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N (N + 1), BraidWord.slotAt (letterSign N pos (N + 1)) true
            (decide (p = rightPos N (N + 1))) +
          if isTurned N pos (N + 1) then 2 else 0) =
      (bandCrossing N (nextLetter N p (N + 1)),
        BraidWord.slotAt (letterSign N pos (nextLetter N p (N + 1))) false
          (decide (p = rightPos N (nextLetter N p (N + 1)))) +
            if isTurned N pos (nextLetter N p (N + 1)) then 2 else 0) := by
  obtain ⟨hT, z0, z1, z2, z3⟩ := letterData hN pos
  obtain ⟨b0, b1, b2, b3⟩ := hT 1
  obtain ⟨c0, c1, c2, c3⟩ := hT 2
  norm_num at b0 b1 b2 b3 c0 c1 c2 c3
  obtain rfl | rfl : p = 0 ∨ p = 1 := by revert hp; revert p; decide
  · rw [show nextLetter N 0 (N + 1) = N + 2 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [b0, b1, b2, b3, c0, c1, c2, c3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]
  · rw [show nextLetter N 1 (N + 1) = N + 2 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [b0, b1, b2, b3, c0, c1, c2, c3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]

/-- At the letter `N + 2`, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail2 {N : ℕ} (hN : N ≠ 0) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N (N + 2), BraidWord.slotAt (letterSign N pos (N + 2)) true
            (decide (p = rightPos N (N + 2))) +
          if isTurned N pos (N + 2) then 2 else 0) =
      (bandCrossing N (nextLetter N p (N + 2)),
        BraidWord.slotAt (letterSign N pos (nextLetter N p (N + 2))) false
          (decide (p = rightPos N (nextLetter N p (N + 2)))) +
            if isTurned N pos (nextLetter N p (N + 2)) then 2 else 0) := by
  obtain ⟨hT, z0, z1, z2, z3⟩ := letterData hN pos
  obtain ⟨c0, c1, c2, c3⟩ := hT 2
  obtain ⟨d0, d1, d2, d3⟩ := hT 3
  norm_num at c0 c1 c2 c3 d0 d1 d2 d3
  obtain rfl | rfl : p = 0 ∨ p = 1 := by revert hp; revert p; decide
  · rw [show nextLetter N 0 (N + 2) = N + 3 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [c0, c1, c2, c3, d0, d1, d2, d3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]
  · rw [show nextLetter N 1 (N + 2) = N + 3 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [c0, c1, c2, c3, d0, d1, d2, d3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]

/-- At the letter `N + 3`, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail3 {N : ℕ} (hN : N ≠ 0) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N (N + 3), BraidWord.slotAt (letterSign N pos (N + 3)) true
            (decide (p = rightPos N (N + 3))) +
          if isTurned N pos (N + 3) then 2 else 0) =
      (bandCrossing N (nextLetter N p (N + 3)),
        BraidWord.slotAt (letterSign N pos (nextLetter N p (N + 3))) false
          (decide (p = rightPos N (nextLetter N p (N + 3)))) +
            if isTurned N pos (nextLetter N p (N + 3)) then 2 else 0) := by
  obtain ⟨hT, z0, z1, z2, z3⟩ := letterData hN pos
  obtain ⟨d0, d1, d2, d3⟩ := hT 3
  obtain ⟨e0, e1, e2, e3⟩ := hT 4
  norm_num at d0 d1 d2 d3 e0 e1 e2 e3
  obtain rfl | rfl : p = 0 ∨ p = 1 := by revert hp; revert p; decide
  · rw [show nextLetter N 0 (N + 3) = 0 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [d0, d1, d2, d3, z0, z1, z2, z3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]
  · rw [show nextLetter N 1 (N + 3) = N + 4 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [d0, d1, d2, d3, e0, e1, e2, e3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]

/-- At the letter `N + 4`, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail4 {N : ℕ} (hN : N ≠ 0) (pos : Bool) {p : Fin 3}
    (hp : p ≠ 0) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N (N + 4), BraidWord.slotAt (letterSign N pos (N + 4)) true
            (decide (p = rightPos N (N + 4))) +
          if isTurned N pos (N + 4) then 2 else 0) =
      (bandCrossing N (nextLetter N p (N + 4)),
        BraidWord.slotAt (letterSign N pos (nextLetter N p (N + 4))) false
          (decide (p = rightPos N (nextLetter N p (N + 4)))) +
            if isTurned N pos (nextLetter N p (N + 4)) then 2 else 0) := by
  obtain ⟨hT, z0, z1, z2, z3⟩ := letterData hN pos
  obtain ⟨a0, a1, a2, a3⟩ := hT 0
  obtain ⟨e0, e1, e2, e3⟩ := hT 4
  norm_num at a0 a1 a2 a3 e0 e1 e2 e3
  obtain rfl | rfl : p = 1 ∨ p = 2 := by revert hp; revert p; decide
  · rw [show nextLetter N 1 (N + 4) = 0 by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [e0, e1, e2, e3, z0, z1, z2, z3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]
  · rw [show nextLetter N 2 (N + 4) = N by
        unfold nextLetter
        split_ifs <;> omega]
    cases pos <;> simp [e0, e1, e2, e3, a0, a1, a2, a3, closurePort,
      pretzelPort, sumPort, bandPort, BraidWord.slotAt, hN]

/-- At the last five letters, the edge at a bottom slot runs to the next letter. -/
theorem closurePort_pretzelPort_tail {N k : ℕ} (hN : N ≠ 0) (hk : N ≤ k) (hk' : k < N + 5)
    (pos : Bool) {p : Fin 3} (hp : if k = N ∨ k = N + 4 then p ≠ 0 else p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N k, BraidWord.slotAt (letterSign N pos k) true (decide (p = rightPos N k)) +
          if isTurned N pos k then 2 else 0) =
      (bandCrossing N (nextLetter N p k),
        BraidWord.slotAt (letterSign N pos (nextLetter N p k)) false
          (decide (p = rightPos N (nextLetter N p k))) +
            if isTurned N pos (nextLetter N p k) then 2 else 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact closurePort_pretzelPort_tail0 hN pos (by simpa using hp)
  · exact closurePort_pretzelPort_tail1 hN pos (by simpa using hp)
  · exact closurePort_pretzelPort_tail2 hN pos (by simpa using hp)
  · exact closurePort_pretzelPort_tail3 hN pos (by simpa using hp)
  · exact closurePort_pretzelPort_tail4 hN pos (by simpa using hp)

/-- In a position a letter touches, the edge of the pretzel diagram at the bottom slot runs to
the top slot at the next letter. -/
theorem closurePort_pretzelPort {N k : ℕ} (hN : N ≠ 0) (hk : k < N + 5) (pos : Bool) {p : Fin 3}
    (hp : if k = N ∨ k = N + 4 then p ≠ 0 else p ≠ 2) :
    closurePort (pretzelPort N (if pos then 0 else 1))
        (bandCrossing N k, BraidWord.slotAt (letterSign N pos k) true (decide (p = rightPos N k)) +
          if isTurned N pos k then 2 else 0) =
      (bandCrossing N (nextLetter N p k),
        BraidWord.slotAt (letterSign N pos (nextLetter N p k)) false
          (decide (p = rightPos N (nextLetter N p k))) +
            if isTurned N pos (nextLetter N p k) then 2 else 0) := by
  rcases lt_or_ge k N with h | h
  · have hp2 : p ≠ 2 := by
      simpa [h.ne, show k ≠ N + 4 by omega] using hp
    have hr : rightPos N k = 1 := by simp [rightPos, h.ne, show k ≠ N + 4 by omega]
    simpa [bandCrossing, letterSign, isTurned, h, hr] using closurePort_pretzelPort_band h pos hp2
  · exact closurePort_pretzelPort_tail hN h hk pos hp

/-- The letters of the word. -/
theorem get_braidWord (n : ℤ) (k : Fin (braidWord n).length) :
    (braidWord n).get k =
      ((if (k : ℕ) = (2 * n + 1).natAbs ∨ (k : ℕ) = (2 * n + 1).natAbs + 4 then 1 else 0),
        letterSign (2 * n + 1).natAbs (decide (0 < 2 * n + 1)) k) := by
  obtain ⟨k, hk⟩ := k
  have hk' : k < (2 * n + 1).natAbs + 5 := by simpa [braidWord] using hk
  set N := (2 * n + 1).natAbs
  simp only [List.get_eq_getElem, braidWord]
  rcases lt_or_ge k N with h | h
  · rw [List.getElem_append_left (by simpa using h)]
    simp [letterSign, h, h.ne, show k ≠ N + 4 by omega]
  · rw [List.getElem_append_right (by simpa using h)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals simp [letterSign, N]

/-- The positions touched by a letter of the word. -/
theorem touches_iff (n : ℤ) (k : Fin (braidWord n).length) (p : Fin 3) :
    (braidWord n).Touches k p ↔
      if (k : ℕ) = (2 * n + 1).natAbs ∨ (k : ℕ) = (2 * n + 1).natAbs + 4 then p ≠ 0 else p ≠ 2 := by
  unfold BraidWord.Touches
  rw [get_braidWord]
  split_ifs <;> fin_cases p <;> simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]

/-- The pretzel diagram, if it has no free circle, is isomorphic to the closed braid as a code. -/
theorem closureDiagram_braidWord_isIso (n : ℤ)
    (hfree : (pretzelDiagram [-2, 3, 2 * n + 1]).numFreeCircles = 0) :
    (braidWord n).closureDiagram.toUnorientedDiagram.IsIso (pretzelDiagram [-2, 3, 2 * n + 1]) := by
  set N := (2 * n + 1).natAbs with hN
  set pos := decide (0 < 2 * n + 1) with hpos
  have hN0 : N ≠ 0 := by omega
  obtain ⟨hnum, hport⟩ := pretzelDiagram_slotCode (q := 2 * n + 1) (by omega)
  have ho : (if (2 * n + 1 : ℤ) < 0 then 1 else 0 : Fin 4) = if pos then 0 else 1 := by
    simp only [hpos, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  have hlen : (braidWord n).length = N + 5 := by simp [braidWord, hN]
  have hmem : ∀ k, k < N + 5 → bandCrossing N k < 5 + N := fun k hk => by
    unfold bandCrossing; split_ifs <;> omega
  let e : Fin (braidWord n).length ≃ Fin (pretzelDiagram [-2, 3, 2 * n + 1]).numCrossings :=
    Equiv.ofBijective (fun k => ⟨bandCrossing N k, hnum ▸ hmem k (hlen ▸ k.isLt)⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun k j h => Fin.ext <| by
        have hk : (k : ℕ) < N + 5 := hlen ▸ k.isLt
        have hj : (j : ℕ) < N + 5 := hlen ▸ j.isLt
        simp only [Fin.mk.injEq, bandCrossing] at h
        split_ifs at h <;> omega, by simp [hnum, hlen, hN, Nat.add_comm]⟩)
  refine ⟨?_, e, fun k => isTurned N pos k, ?_⟩
  · rw [hfree]
    show (Finset.univ.filter fun p => ∀ c, ¬ (braidWord n).Touches c p).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    refine hp ⟨if p = 2 then N else 0, by rw [hlen]; split_ifs <;> omega⟩ ?_
    rw [touches_iff]
    split_ifs <;> simp_all
    omega
  intro φ
  -- an edge may be followed from its end at the bottom of a crossing
  suffices key : ∀ (k : Fin (braidWord n).length) (p : Fin 3), (braidWord n).Touches k p →
      φ (BraidWord.slotOf (braidWord n) ((braidWord n).nextCrossing p k) false p) =
        (pretzelDiagram [-2, 3, 2 * n + 1]).edge
          (φ (BraidWord.slotOf (braidWord n) k true p)) by
    intro x
    obtain ⟨k, p, o, hkp, rfl⟩ : ∃ k p o, (braidWord n).Touches k p ∧
        BraidWord.slotOf (braidWord n) k o p = x :=
      ⟨x.1, _, _, (braidWord n).touches_slotPos x, BraidWord.slotOf_slotPos x⟩
    cases o
    · set d := ((braidWord n).nextCrossing p).symm k
      have hd : (braidWord n).Touches d p := (braidWord n).touches_nextCrossing_symm hkp
      have he := BraidWord.edge_slotOf_out hd
      have hk := key d p hd
      rw [Equiv.apply_symm_apply] at he hk
      have he' : (braidWord n).closureDiagram.edge (BraidWord.slotOf (braidWord n) k false p) =
          BraidWord.slotOf (braidWord n) d true p := by
        rw [← he]; exact (braidWord n).closureDiagram.edge_edge _
      exact (congrArg φ he').trans (((pretzelDiagram [-2, 3, 2 * n + 1]).edge_edge _).symm.trans
        (congrArg _ hk.symm))
    · rw [BraidWord.edge_slotOf_out hkp]
      exact key k p hkp
  intro k p hkp
  have hk : (k : ℕ) < N + 5 := hlen ▸ k.isLt
  have htouch := (touches_iff n k p).1 hkp
  have hd : nextLetter N p k < (braidWord n).length := by
    refine lt_of_lt_of_eq ?_ hlen.symm
    unfold nextLetter; split_ifs <;> omega
  have hnext : (braidWord n).nextCrossing p k = ⟨nextLetter N p k, hd⟩ := by
    refine BraidWord.nextCrossing_eq hkp ((touches_iff n _ p).2 ?_) ?_
    · show if nextLetter N p k = N ∨ nextLetter N p k = N + 4 then p ≠ 0 else p ≠ 2
      exact nextLetter_touches hN0 p k htouch
    · have hbetween : ∀ j, (braidWord n).Touches j p →
          ((k : ℕ) < nextLetter N p k ∧ ((j : ℕ) ≤ k ∨ nextLetter N p k ≤ j)) ∨
            (nextLetter N p k ≤ k ∧ nextLetter N p k ≤ j ∧ (j : ℕ) ≤ k) := fun j hj => by
        have hj' := (touches_iff n j p).1 hj
        have hjlt : (j : ℕ) < N + 5 := hlen ▸ j.isLt
        fin_cases p <;> simp [nextLetter] at htouch hj' ⊢ <;> (try split_ifs) <;> omega
      rcases lt_or_ge (k : ℕ) (nextLetter N p k) with hlt | hge
      · refine .inl ⟨hlt, fun j h₁ h₂ hj => ?_⟩
        have := hbetween j hj
        rw [Fin.lt_def] at h₁ h₂
        simp only at h₁ h₂
        omega
      · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩
        · have := hbetween j hj
          rw [Fin.lt_def] at h₁
          omega
        · have := hbetween j hj
          rw [Fin.lt_def] at h₂
          simp only at h₂
          omega
  rw [hnext]
  refine Prod.ext (Fin.ext ?_) ?_
  all_goals
    have hport' := hport (φ (BraidWord.slotOf (braidWord n) k true p))
    have hr : ∀ j : Fin (braidWord n).length,
        BraidGroup.right ((braidWord n).get j).1 = rightPos N j := fun j => by
      rw [get_braidWord, rightPos]
      split_ifs <;> rfl
    have hb : ∀ j : Fin (braidWord n).length,
        ((braidWord n).get j).2 = letterSign N pos j := fun j => by rw [get_braidWord]
    simp only [φ, BraidWord.slotOf, hr, hb] at hport' ⊢
    rw [ho] at hport'
    erw [closurePort_pretzelPort hN0 hk pos htouch] at hport'
  · exact congrArg Prod.fst hport'
  · exact congrArg Prod.snd hport'

end PretzelTwoThree

end Canon
