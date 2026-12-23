import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Code

/-!
# An orientation of the double twist diagram `J(2, l)`

For `l ≠ 0` the diagram `J(2, l)` is a knot. A traversal runs to the right through the band,
through the clasp, back through the band and again through the clasp. In the band the two
strands are antiparallel; at the clasp the signs are positive for odd `l`, negative for even.

## Main definitions

* `Canon.TwistKnot.HasTwistCode`: a code with the edges of `J(2, l)`.
* `Canon.TwistKnot.orientedDiagram`: the oriented diagram of such a code.
* `Canon.TwistKnot.traversal`: its traversal.
-/

noncomputable section

namespace Canon.TwistKnot

open UnorientedVirtualTangleDiagram

variable (l : ℤ)

/-- The turn of the slots of the band of `J(2, l)` against its corners. -/
def bandOffset : Fin 4 := if l < 0 then 1 else 0

/-- Whether the crossing numbered `c` is turned by two slots to take the orientation. -/
def isTurned (c : ℕ) : Bool :=
  if c < l.natAbs then decide (Even c) else if c = l.natAbs then decide (Odd l.natAbs) else true

/-- The sign of the crossing numbered `c`. -/
def crossingPositive (c : ℕ) : Bool :=
  if c < l.natAbs then decide (l < 0) else decide (Odd l.natAbs)

/-- The edges of the oriented diagram, the crossings named by numbers. -/
def orientedPort (x : ℕ × Fin 4) : ℕ × Fin 4 :=
  let y := twistPort l.natAbs (bandOffset l) (x.1, x.2 + if isTurned l x.1 then 2 else 0)
  (y.1, y.2 - if isTurned l y.1 then 2 else 0)

/-- Whether the edge at a slot leaves the crossing. -/
def portLeaves (x : ℕ × Fin 4) : Bool :=
  ![false, crossingPositive l x.1, true, !crossingPositive l x.1] x.2

/-- Whether the first pass through the band is above at the crossing numbered `c`. -/
def firstPassOver (c : ℕ) : Bool := decide (Even c) != decide (l < 0)

/-- The visits along the traversal, from the last one, by numbers. -/
def visit (j : ℕ) : ℕ × Bool :=
  let N := l.natAbs
  if j = 0 then (N, true)
  else if j ≤ N then (j - 1, firstPassOver l (j - 1))
  else if j = N + 1 then (if Odd N then (N + 1, true) else (N, false))
  else if j = N + 2 then (if Odd N then (N, false) else (N + 1, true))
  else if j ≤ 2 * N + 2 then (2 * N + 2 - j, !firstPassOver l (2 * N + 2 - j))
  else if j = 2 * N + 3 then (N + 1, false)
  else (N, true)

/-- The slot by which a visit leaves its crossing. -/
def portOut (v : ℕ × Bool) : ℕ × Fin 4 :=
  (v.1, if v.2 then (if crossingPositive l v.1 then 1 else 3) else 2)

/-- The slot by which a visit enters its crossing. -/
def portIn (v : ℕ × Bool) : ℕ × Fin 4 :=
  (v.1, if v.2 then (if crossingPositive l v.1 then 3 else 1) else 0)

/-- The turn from slots of the oriented diagram to corners. -/
def cornerShift (c : ℕ) : Fin 4 :=
  (if isTurned l c then 2 else 0) + if c < l.natAbs then bandOffset l else 0

variable {l}

/-- The slot of the oriented diagram at a corner is carried along the edge of the code. -/
theorem orientedPort_corner {c c' : ℕ} {q q' : Fin 4}
    (h : twistPort l.natAbs (bandOffset l) (c, q - if c < l.natAbs then bandOffset l else 0) =
      (c', q' - if c' < l.natAbs then bandOffset l else 0)) :
    orientedPort l (c, q - cornerShift l c) = (c', q' - cornerShift l c') := by
  have e : ∀ a b d : Fin 4, a - (b + d) + b = a - d := by decide
  have e' : ∀ a b d : Fin 4, a - d - b = a - (b + d) := by decide
  simp only [orientedPort, cornerShift, e, h, e']

/-- The corners of a visit of the band. -/
theorem band_corners {c : ℕ} (hc : c < l.natAbs) :
    portIn l (c, firstPassOver l c) = (c, (if Even c then 3 else 0) - cornerShift l c) ∧
    portOut l (c, firstPassOver l c) = (c, (if Even c then 1 else 2) - cornerShift l c) ∧
    portIn l (c, !firstPassOver l c) = (c, (if Even c then 2 else 1) - cornerShift l c) ∧
    portOut l (c, !firstPassOver l c) = (c, (if Even c then 0 else 3) - cornerShift l c) := by
  by_cases he : Even c <;> by_cases hs : l < 0 <;>
    simp [portIn, portOut, firstPassOver, crossingPositive, cornerShift, bandOffset, isTurned,
      hc, he, hs] <;> decide

/-- The corners of the visits of the clasp. -/
theorem clasp_corners (l : ℤ) :
    let N := l.natAbs
    portIn l (N, true) = (N, 1 - cornerShift l N) ∧
    portOut l (N, true) = (N, 3 - cornerShift l N) ∧
    portIn l (N, false) = (N, (if Odd N then 2 else 0) - cornerShift l N) ∧
    portOut l (N, false) = (N, (if Odd N then 0 else 2) - cornerShift l N) ∧
    portIn l (N + 1, false) = (N + 1, 2 - cornerShift l (N + 1)) ∧
    portOut l (N + 1, false) = (N + 1, 0 - cornerShift l (N + 1)) ∧
    portIn l (N + 1, true) = (N + 1, (if Odd N then 1 else 3) - cornerShift l (N + 1)) ∧
    portOut l (N + 1, true) = (N + 1, (if Odd N then 3 else 1) - cornerShift l (N + 1)) := by
  intro N
  by_cases he : Odd N <;>
    simp [N, portIn, portOut, crossingPositive, cornerShift, isTurned, he] <;> decide

/-- Each visit up to the end of the first pass through the band leads to the next. -/
theorem orientedPort_portOut_of_le (hl : l ≠ 0) {j : ℕ} (hj : j ≤ l.natAbs) :
    orientedPort l (portOut l (visit l j)) = portIn l (visit l (j + 1)) := by
  obtain ⟨hAi, hAo, hAi', hAo', hBi', hBo', hBi, hBo⟩ := clasp_corners l
  have hN0 : 0 < l.natAbs := by omega
  generalize hN : l.natAbs = N at *
  obtain rfl | ⟨hj0, hj1⟩ | hjN : j = 0 ∨ (0 < j ∧ j < N) ∨ j = N := by omega
  · have h1 := band_corners (l := l) (c := 0) (by omega)
    simp [visit, -zero_sub, hN, hAo, h1, show (1 : ℕ) ≤ N by omega]
    refine orientedPort_corner ?_
    simp [twistPort, hN, hN0]
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
    have h1 := band_corners (l := l) (c := c) (by omega)
    have h2 := band_corners (l := l) (c := c + 1) (by omega)
    simp [visit, -zero_sub, hN, h1, h2, show c + 1 ≤ N by omega, show c + 2 ≤ N by omega]
    refine orientedPort_corner ?_
    by_cases he : Even c <;>
      simp [twistPort, hN, he, Nat.even_add_one, show c < N by omega, show c + 1 < N by omega,
        show c + 1 ≠ N by omega]
  · subst j
    have h1 := band_corners (l := l) (c := N - 1) (by omega)
    have hm : N - 1 + 1 = N := by omega
    rcases Nat.even_or_odd N with he | he
    · simp [visit, -zero_sub, hN, h1, hAi', hN0.ne', Nat.not_odd_iff_even.2 he]
      refine orientedPort_corner ?_
      simp [twistPort, hN, hN0, hm, Nat.even_sub (show 1 ≤ N by omega), he]
    · simp [visit, -zero_sub, hN, h1, hBi, hN0.ne', he]
      refine orientedPort_corner ?_
      simp [twistPort, hN, hN0, hm, Nat.even_sub (show 1 ≤ N by omega),
        Nat.not_even_iff_odd.2 he]

/-- Each visit leads to the next. -/
theorem orientedPort_portOut (hl : l ≠ 0) {j : ℕ} (hj : j < 2 * l.natAbs + 4) :
    orientedPort l (portOut l (visit l j)) = portIn l (visit l (j + 1)) := by
  by_cases hle : j ≤ l.natAbs
  · exact orientedPort_portOut_of_le hl hle
  obtain ⟨hAi, hAo, hAi', hAo', hBi', hBo', hBi, hBo⟩ := clasp_corners l
  have hN0 : 0 < l.natAbs := by omega
  generalize hN : l.natAbs = N at *
  obtain rfl | rfl | ⟨hj2, hj3⟩ | rfl | rfl :
      j = N + 1 ∨ j = N + 2 ∨
        (N + 2 < j ∧ j < 2 * N + 2) ∨ j = 2 * N + 2 ∨ j = 2 * N + 3 := by omega
  · by_cases he : Odd N
    · simp [visit, -zero_sub, hN, hBo, hAi', he]
      refine orientedPort_corner ?_
      simp [twistPort, hN]
    · simp [visit, -zero_sub, hN, hAo', hBi, he]
      refine orientedPort_corner ?_
      simp [twistPort, hN]
  · have h1 := band_corners (l := l) (c := N - 1) (by omega)
    have hm' : 2 * N + 2 - (N + 3) = N - 1 := by omega
    have hle : N + 3 ≤ 2 * N + 2 := by omega
    rcases Nat.even_or_odd N with he | he
    · simp [visit, -zero_sub, hN, hBo, h1, hm', hle, Nat.not_odd_iff_even.2 he]
      refine orientedPort_corner ?_
      simp [twistPort, hN, hN0, Nat.even_sub (show 1 ≤ N by omega), he]
    · simp [visit, -zero_sub, hN, hAo', h1, hm', hle, he]
      refine orientedPort_corner ?_
      simp [twistPort, hN, hN0, Nat.even_sub (show 1 ≤ N by omega),
        Nat.not_even_iff_odd.2 he]
  · obtain ⟨c, hc⟩ : ∃ c, 2 * N + 2 - (j + 1) = c := ⟨_, rfl⟩
    have h1 := band_corners (l := l) (c := c) (by omega)
    have h2 := band_corners (l := l) (c := c + 1) (by omega)
    simp [visit, -zero_sub, hN, h1, h2, hc, show 2 * N + 2 - j = c + 1 by omega,
      show ¬j ≤ N by omega,
      show ¬j + 1 ≤ N by omega, show j ≠ N + 1 by omega, show j ≠ N + 2 by omega,
      show j ≠ N by omega, show j ≤ 2 * N + 2 by omega,
      show j + 1 ≤ 2 * N + 2 by omega, show j ≠ 0 by omega]
    refine orientedPort_corner ?_
    by_cases he : Even c <;>
      simp [twistPort, hN, he, Nat.even_add_one, show c < N by omega, show c + 1 < N by omega]
  · have h1 := band_corners (l := l) (c := 0) (by omega)
    simp [visit, -zero_sub, hN, hBi', h1, show ¬2 * N + 2 ≤ N by omega,
      show ¬2 * N + 3 ≤ N by omega,
      show 2 * N + 2 ≠ N + 1 by omega, show 2 * N + 2 ≠ N by omega, hN0.ne']
    refine orientedPort_corner ?_
    simp [twistPort, hN, hN0]
  · simp [visit, -zero_sub, hN, hBo', hAi, show ¬2 * N + 3 ≤ N by omega,
      show ¬2 * N + 4 ≤ N by omega,
      show 2 * N + 3 ≠ N + 1 by omega, show 2 * N + 3 ≠ N + 2 by omega,
      show 2 * N + 3 ≠ N by omega]
    refine orientedPort_corner ?_
    simp [twistPort, hN]

/-- Every visit of a crossing of `J(2, l)` occurs along the traversal. -/
theorem exists_visit (l : ℤ) {c : ℕ} (hc : c < l.natAbs + 2) (b : Bool) :
    ∃ j < 2 * l.natAbs + 4, visit l j = (c, b) := by
  generalize hN : l.natAbs = N at *
  obtain hcN | rfl | rfl : c < N ∨ c = N ∨ c = N + 1 := by omega
  · by_cases hb : b = firstPassOver l c
    · exact ⟨c + 1, by omega, by simp [visit, hN, hb, show c + 1 ≤ N by omega]⟩
    · refine ⟨2 * N + 2 - c, by omega, ?_⟩
      have hb' : b = !firstPassOver l c := by
        cases b <;> cases h : firstPassOver l c <;> simp_all
      simp [visit, hN, hb', show ¬2 * N + 2 - c ≤ N by omega,
        show 2 * N + 2 - c ≠ N + 1 by omega, show 2 * N + 2 - c ≠ N + 2 by omega,
        show 2 * N + 2 - (2 * N + 2 - c) = c by omega, show 2 * N + 2 - c ≠ 0 by omega]
  · cases b
    · by_cases he : Odd c
      · exact ⟨c + 2, by omega, by simp [visit, hN, he]⟩
      · exact ⟨c + 1, by omega, by simp [visit, hN, he]⟩
    · exact ⟨0, by omega, by simp [visit, hN]⟩
  · cases b
    · exact ⟨2 * N + 3, by omega, by
        simp [visit, hN, show ¬2 * N + 3 ≤ N by omega, show 2 * N + 3 ≠ N + 1 by omega,
          show 2 * N + 3 ≠ N + 2 by omega]⟩
    · by_cases he : Odd N
      · exact ⟨N + 1, by omega, by simp [visit, hN, he]⟩
      · exact ⟨N + 2, by omega, by simp [visit, hN, he]⟩

/-- A visit enters by an incoming slot and leaves by an outgoing one. -/
theorem portLeaves_port (v : ℕ × Bool) :
    portLeaves l (portIn l v) = false ∧ portLeaves l (portOut l v) = true := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : crossingPositive l c <;> simp [portLeaves, portIn, portOut, h]

/-- A slot is the entry or the exit of a visit. -/
theorem exists_port (l : ℤ) (c : ℕ) (s : Fin 4) :
    ∃ b, (c, s) = portIn l (c, b) ∨ (c, s) = portOut l (c, b) := by
  refine ⟨decide (s = 1 ∨ s = 3), ?_⟩
  cases h : crossingPositive l c <;> fin_cases s <;> simp [portIn, portOut, h]

/-- A code with the crossings and edges of `J(2, l)`. -/
def HasTwistCode (l : ℤ) (D : UnorientedDiagram) : Prop :=
  D.numCrossings = l.natAbs + 2 ∧ ∀ x, twistPort l.natAbs (bandOffset l) ((x.1 : ℕ), x.2) =
    (((D.edge x).1 : ℕ), (D.edge x).2)

/-- The diagram `J(2, l)` has its code. -/
theorem hasTwistCode_doubleTwistDiagram (hl : l ≠ 0) :
    HasTwistCode l (doubleTwistDiagram 2 l) :=
  doubleTwistDiagram_slotCode hl

variable {D : UnorientedDiagram}

/-- The crossing named by a number. -/
def crossing (hD : HasTwistCode l D) (c : ℕ) (hc : c < l.natAbs + 2) : Fin D.numCrossings :=
  ⟨c, lt_of_lt_of_eq hc hD.1.symm⟩

/-- The edges of the turned code are given by `orientedPort`. -/
theorem rotate_slotCode (hD : HasTwistCode l D) (x : Fin D.numCrossings × Fin 4) :
    orientedPort l ((x.1 : ℕ), x.2) =
      ((((D.rotate fun c => if isTurned l c then 2 else 0).edge x).1 : ℕ),
        ((D.rotate fun c => if isTurned l c then 2 else 0).edge x).2) := by
  rw [UnorientedDiagram.rotate_edge]
  simp only [orientedPort, hD.2
    (x.1, x.2 + if isTurned l x.1 then 2 else 0)]

/-- A formula for the edges of a code by numbers of crossings is an involution on its slots. -/
theorem apply_apply_of_edge (D : UnorientedDiagram) (f : ℕ × Fin 4 → ℕ × Fin 4)
    (hf : ∀ x, f ((x.1 : ℕ), x.2) = (((D.edge x).1 : ℕ), (D.edge x).2))
    (x : Fin D.numCrossings × Fin 4) : f (f ((x.1 : ℕ), x.2)) = ((x.1 : ℕ), x.2) := by
  rw [hf, hf, D.edge_edge]

/-- The edges of the oriented diagram are inverse to themselves. -/
theorem orientedPort_orientedPort (hD : HasTwistCode l D) {c : ℕ} (hc : c < l.natAbs + 2)
    (s : Fin 4) :
    orientedPort l (orientedPort l (c, s)) = (c, s) := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin D.numCrossings, (i : ℕ) = c :=
    ⟨crossing hD c hc, rfl⟩
  exact apply_apply_of_edge (D.rotate fun c => if isTurned l c then 2 else 0) (orientedPort l)
    (fun x => rotate_slotCode hD x) (i, s)

/-- The crossing of a visit is one of the diagram. -/
theorem visit_fst_lt (l : ℤ) (j : ℕ) : (visit l j).1 < l.natAbs + 2 := by
  simp only [visit]
  split_ifs <;> simp only [] <;> omega

/-- Every edge runs from an outgoing slot to an incoming one. -/
theorem portLeaves_orientedPort (hl : l ≠ 0) (hD : HasTwistCode l D) {c : ℕ}
    (hc : c < l.natAbs + 2) (s : Fin 4) :
    portLeaves l (orientedPort l (c, s)) = !portLeaves l (c, s) := by
  obtain ⟨b, hb⟩ := exists_port l c s
  obtain ⟨j, hj, hv⟩ := exists_visit l hc b
  rcases hb with hb | hb
  · -- the edge into the entry comes from the exit before
    obtain ⟨k, hk, hkv⟩ : ∃ k < 2 * l.natAbs + 4, visit l (k + 1) = visit l j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine ⟨2 * l.natAbs + 3, by omega, ?_⟩
        simp only [visit]
        split_ifs <;> first | rfl | omega
      · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj0]⟩
    have h := orientedPort_portOut hl hk
    rw [hkv, hv, ← hb] at h
    have e := orientedPort_orientedPort hD (visit_fst_lt l k) (portOut l (visit l k)).2
    change orientedPort l (orientedPort l (portOut l (visit l k))) = portOut l (visit l k) at e
    rw [h] at e
    rw [e, hb, (portLeaves_port _).1, (portLeaves_port _).2]
    rfl
  · rw [hb, ← hv, orientedPort_portOut hl hj, (portLeaves_port _).1, (portLeaves_port _).2]
    rfl

/-- The diagram `J(2, l)` with an orientation. -/
def orientedDiagram (hl : l ≠ 0) (hD : HasTwistCode l D) : LinkDiagram where
  toUnorientedDiagram :=
    D.rotate fun c => if isTurned l c then 2 else 0
  isPositive c := crossingPositive l c
  edge_outgoing x :=
    (congrArg (portLeaves l) (rotate_slotCode hD x)).symm.trans
      (portLeaves_orientedPort hl hD (lt_of_lt_of_eq x.1.isLt hD.1) x.2)

/-- Turning crossings by two slots gives the same code. -/
theorem isIso_rotate (D : UnorientedDiagram) (r : Fin D.numCrossings → Bool) :
    (D.rotate fun c => if r c then 2 else 0).IsIso D :=
  ⟨rfl, Equiv.refl _, r, fun (x : Fin D.numCrossings × Fin 4) =>
    Prod.ext rfl (sub_add_cancel (D.edge (x.1, x.2 + if r x.1 then 2 else 0)).2 _)⟩

/-- The oriented diagram has the code that it orients. -/
theorem isIso_orientedDiagram (hl : l ≠ 0) (hD : HasTwistCode l D) :
    (orientedDiagram hl hD).toUnorientedDiagram.IsIso D :=
  isIso_rotate _ fun c => isTurned l c

/-- The traversal of the oriented diagram. -/
def traversal (hl : l ≠ 0) (hD : HasTwistCode l D) (j : ℕ) :
    Fin (orientedDiagram hl hD).numCrossings × Bool :=
  (crossing (D := D) hD (visit l j).1 (visit_fst_lt l j), (visit l j).2)

/-- The traversal follows the edges. -/
theorem edge_traversal (hl : l ≠ 0) (hD : HasTwistCode l D) {j : ℕ} (hj : j < 2 * l.natAbs + 4) :
    (orientedDiagram hl hD).edge ((traversal hl hD j).1,
        (orientedDiagram hl hD).outSlot (traversal hl hD j).1 (traversal hl hD j).2) =
      ((traversal hl hD (j + 1)).1,
        (orientedDiagram hl hD).inSlot (traversal hl hD (j + 1)).1
          (traversal hl hD (j + 1)).2) := by
  have h := (rotate_slotCode hD ((traversal hl hD j).1,
    (orientedDiagram hl hD).outSlot (traversal hl hD j).1 (traversal hl hD j).2)).symm.trans
      (orientedPort_portOut hl hj)
  exact Prod.ext (Fin.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- The traversal comes back after `2 |l| + 4` visits and not before. -/
theorem traversal_period (hl : l ≠ 0) (hD : HasTwistCode l D) :
    traversal hl hD (2 * l.natAbs + 4) = traversal hl hD 0 ∧
      ∀ j, 0 < j → j < 2 * l.natAbs + 4 → traversal hl hD j ≠ traversal hl hD 0 := by
  have h0 : visit l 0 = (l.natAbs, true) := by simp [visit]
  refine ⟨?_, fun j hj0 hj h => ?_⟩
  · have : visit l (2 * l.natAbs + 4) = visit l 0 := by
      simp only [visit]
      split_ifs <;> first | rfl | omega
    simp only [traversal, this]
  · have hv : visit l j = visit l 0 :=
      Prod.ext (congrArg (fun y => (y.1 : ℕ)) h :) (congrArg Prod.snd h :)
    rw [h0] at hv
    simp only [visit] at hv
    split_ifs at hv <;> simp_all <;> omega

end Canon.TwistKnot

end
