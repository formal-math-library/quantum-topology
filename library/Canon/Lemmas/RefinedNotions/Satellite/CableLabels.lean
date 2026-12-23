/-
Labels along the parallels of the cable of a link diagram.
-/
import Canon.Lemmas.Diagram.Cable

/-!
# Labels along the cable of a link diagram

In a cable of a link diagram every strand becomes a band of parallels and every crossing a grid.
Labels on the bands that are the same at both ends of every arc of the diagram, and that run
straight through the grids, are the same at both ends of every arc of the cable, also where a
crossing is removed.

## Main results

* `RefinedNotions.IsBandLabel.cableEdge`: labels along the arcs of a cable.
* `RefinedNotions.exists_gridNumbering`: the crossings of a cable, row by row.
* `RefinedNotions.iso_of_isBandLabel`: codes with the labels of a cable.
-/

open Diagram Diagram.PD

namespace RefinedNotions

variable {S : Type*} {P : PD} {m : P.Component → ℕ}

/-- The labels at the four darts of the crossing `(c, a, b)` of a cable: `H c b` runs along the copy
`b` of the strand through the darts `0` and `2` of `c`, and `V c · a` along the copy `a` of the
strand through the darts `1` and `3`. -/
def gridLabel (H V : P.Crossing → ℕ → ℕ → S) (x : (P.Crossing × ℕ × ℕ) × ZMod 4) : S :=
  (![H x.1.1 x.1.2.2 x.1.2.1, V x.1.1 (x.1.2.2 + 1) x.1.2.1, H x.1.1 x.1.2.2 (x.1.2.1 + 1),
    V x.1.1 x.1.2.2 x.1.2.1] : Fin 4 → S) x.2

/-- Labels of the bands at the sides of the grids, each read counterclockwise. -/
structure IsBandLabel (m : P.Component → ℕ) (H V : P.Crossing → ℕ → ℕ → S) (ψ : P.Dart → List S) :
    Prop where
  /-- The labels are the same at both ends of an arc. -/
  edge : ∀ d, ψ (P.edge d) = (ψ d).reverse
  /-- The first side. -/
  zero : ∀ c, ψ (c, 0) = (List.range (P.strandMult m (c, 0))).map fun p => H c p 0
  /-- The second side. -/
  one : ∀ c, ψ (c, 1) = (List.range (P.strandMult m (c, 1))).map fun p =>
    V c (P.strandMult m (c, 0)) p
  /-- The third side. -/
  two : ∀ c, ψ (c, 2) = ((List.range (P.strandMult m (c, 0))).map fun p =>
    H c p (P.strandMult m (c, 1))).reverse
  /-- The fourth side. -/
  three : ∀ c, ψ (c, 3) = ((List.range (P.strandMult m (c, 1))).map fun p => V c 0 p).reverse

variable {H V : P.Crossing → ℕ → ℕ → S} {ψ : P.Dart → List S}

theorem zmod_four_cases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

/-- As many labels as copies. -/
theorem IsBandLabel.length (h : IsBandLabel m H V ψ) (d : P.Dart) :
    (ψ d).length = P.strandMult m d := by
  obtain ⟨c, i⟩ := d
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl
  · simp [h.zero]
  · simp [h.one]
  · simp [h.two, P.strandMult_two]
  · simp [h.three, P.strandMult_three]

/-- A band runs straight across a removed crossing. -/
theorem IsBandLabel.opp (h : IsBandLabel m H V ψ) {d : P.Dart} (hd : ¬ P.InCable m d.1) :
    ψ (P.opp d) = (ψ d).reverse := by
  obtain ⟨c, i⟩ := d
  have h02 : ψ (c, 2) = (ψ (c, 0)).reverse := by
    rw [h.two, h.zero]
    by_cases h0 : P.strandMult m (c, 0) = 0
    · simp [h0]
    · have h1 : P.strandMult m (c, 1) = 0 := by
        by_contra h1
        exact hd ⟨Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h1⟩
      rw [h1]
  have h13 : ψ (c, 3) = (ψ (c, 1)).reverse := by
    rw [h.three, h.one]
    by_cases h1 : P.strandMult m (c, 1) = 0
    · simp [h1]
    · have h0 : P.strandMult m (c, 0) = 0 := by
        by_contra h0
        exact hd ⟨Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h1⟩
      rw [h0]
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl
  · exact h02
  · exact h13
  · exact (congrArg List.reverse h02 |>.trans (List.reverse_reverse _)).symm
  · exact (congrArg List.reverse h13 |>.trans (List.reverse_reverse _)).symm

/-- The labels where a band arrives at the next crossing that is kept. -/
theorem IsBandLabel.nextInCable (h : IsBandLabel m H V ψ) (d : P.Dart) :
    ψ (P.nextInCable m d) = (ψ d).reverse := by
  have key : ∀ (f : ℕ) (d : P.Dart), ψ (P.nextInCableAux m f d) = (ψ d).reverse := by
    intro f
    induction f with
    | zero => exact h.edge
    | succ f ih =>
      intro d
      rw [nextInCableAux]
      split_ifs with hd
      · exact h.edge d
      · rw [ih, h.opp hd, h.edge, List.reverse_reverse]
  exact key _ d

/-- The labels where the copies leave a grid. -/
theorem IsBandLabel.cableEntry (h : IsBandLabel m H V ψ) {d : P.Dart} {p : ℕ}
    (hd : P.InCable m d.1) (hp : p < P.strandMult m d) :
    (ψ d)[p]? = some (gridLabel H V (P.cableEntry m d p)) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl
  · rw [h.zero, List.getElem?_map, List.getElem?_range hp]
    rfl
  · rw [h.one, List.getElem?_map, List.getElem?_range hp]
    have e : P.strandMult m (c, 0) - 1 + 1 = P.strandMult m (c, 0) := by omega
    exact congrArg (fun k => some (V c k p)) e.symm
  · rw [e2] at hp
    rw [h.two, List.getElem?_reverse (by simpa using hp), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_range (by omega)]
    have e : P.strandMult m (c, 1) - 1 + 1 = P.strandMult m (c, 1) := by omega
    exact congrArg (fun k => some (H c (P.strandMult m (c, 0) - 1 - p) k)) e.symm
  · rw [e3] at hp
    rw [h.three, List.getElem?_reverse (by simpa using hp), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_range (by omega)]
    rfl

/-- The labels where the copies arrive at the next grid. -/
theorem IsBandLabel.cableExit (h : IsBandLabel m H V ψ) {d : P.Dart} {p : ℕ}
    (hd : P.InCable m d.1) (hp : p < P.strandMult m d) :
    (ψ d)[p]? = some (gridLabel H V (P.cableExit m d p)) := by
  have hl : P.strandMult m d - 1 - p < P.strandMult m (P.nextInCable m d) := by
    rw [P.strandMult_nextInCable]
    omega
  rw [PD.cableExit, ← h.cableEntry (P.inCable_nextInCable m d hd) hl, h.nextInCable,
    List.getElem?_reverse (by rw [h.length]; omega), h.length]
  congr 1
  omega

/-- **Labels along the arcs of a cable** are the same at both ends. -/
theorem IsBandLabel.cableEdge (h : IsBandLabel m H V ψ) {x : (P.Crossing × ℕ × ℕ) × ZMod 4}
    (hx : P.CableValid m x.1) : gridLabel H V (P.cableEdge m x) = gridLabel H V x := by
  have key : ∀ {d : P.Dart} {p : ℕ}, P.InCable m d.1 → p < P.strandMult m d →
      gridLabel H V (P.cableEdge m (P.cableEntry m d p)) = gridLabel H V (P.cableEntry m d p) := by
    intro d p hd hp
    rw [P.cableEdge_cableEntry m d p hd hp]
    exact Option.some_injective _ ((h.cableExit hd hp).symm.trans (h.cableEntry hd hp))
  obtain ⟨⟨c, a, b⟩, i⟩ := x
  have hc : P.InCable m c := hx.inCable
  obtain ⟨ha, hb⟩ := hx
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl
  · rcases a with _ | a
    · exact key (d := (c, 0)) hc hb
    · have e : P.cableEdge m ((c, a + 1, b), 0) = ((c, a, b), 2) := by
        simp only [PD.cableEdge, if_true, Nat.succ_pos, Nat.add_sub_cancel]
      rw [e]
      rfl
  · by_cases hb' : b + 1 < P.strandMult m (c, 0)
    · have e : P.cableEdge m ((c, a, b), 1) = ((c, a, b + 1), 3) := by
        simp only [PD.cableEdge, h10, if_false, if_true, hb']
      rw [e]
      rfl
    · obtain rfl : b = P.strandMult m (c, 0) - 1 := by omega
      exact key (d := (c, 1)) hc ha
  · by_cases ha' : a + 1 < P.strandMult m (c, 1)
    · have e : P.cableEdge m ((c, a, b), 2) = ((c, a + 1, b), 0) := by
        simp only [PD.cableEdge, h20, h21, if_false, if_true, ha']
      rw [e]
      rfl
    · obtain rfl : a = P.strandMult m (c, 1) - 1 := by omega
      have := key (d := (c, 2)) (p := P.strandMult m (c, 0) - 1 - b) hc (by omega)
      have e : P.cableEntry m (c, 2) (P.strandMult m (c, 0) - 1 - b) =
          ((c, P.strandMult m (c, 1) - 1, b), 2) := by
        simp only [PD.cableEntry, h20, h21, if_false, if_true]
        congr 3
        omega
      rwa [e] at this
  · rcases b with _ | b
    · have := key (d := (c, 3)) (p := P.strandMult m (c, 1) - 1 - a) hc (by omega)
      have e : P.cableEntry m (c, 3) (P.strandMult m (c, 1) - 1 - a) = ((c, a, 0), 3) := by
        simp only [PD.cableEntry, h30, h31, h32, if_false]
        congr 3
        omega
      rwa [e] at this
    · have e : P.cableEdge m ((c, a, b + 1), 3) = ((c, a, b), 1) := by
        simp only [PD.cableEdge, h30, h31, h32, if_false, if_true, Nat.succ_pos,
          Nat.add_sub_cancel]
      rw [e]
      rfl

/-! ### Codes with the labels of a cable -/

/-- **The crossings of a cable, row by row**: the grids follow each other, and in a grid the copies
of the strand through the darts `0` and `2` are counted from the last one. -/
theorem exists_gridNumbering (P : PD) (m : P.Component → ℕ) {N : ℕ} (off : P.Crossing → ℕ)
    (h : ∀ c c', c < c' → off c + P.strandMult m (c, 0) * P.strandMult m (c, 1) ≤ off c')
    (h' : ∀ c, off c + P.strandMult m (c, 0) * P.strandMult m (c, 1) ≤ N)
    (hN : (P.cable m).numCrossings = N) :
    ∃ e : (P.cable m).Crossing ≃ Fin N, ∀ x, (e x : ℕ) = off (P.cableTriple m x).1 +
      ((P.strandMult m ((P.cableTriple m x).1, 0) - 1 - (P.cableTriple m x).2.2) *
        P.strandMult m ((P.cableTriple m x).1, 1) + (P.cableTriple m x).2.1) := by
  have lt : ∀ {A B a b : ℕ}, a < B → b < A → (A - 1 - b) * B + a < A * B := by
    intro A B a b ha hb
    calc (A - 1 - b) * B + a < (A - 1 - b) * B + B := by omega
      _ = (A - 1 - b + 1) * B := by ring
      _ ≤ A * B := Nat.mul_le_mul_right B (by omega)
  have hlt : ∀ x : (P.cable m).Crossing,
      (P.strandMult m ((P.cableTriple m x).1, 0) - 1 - (P.cableTriple m x).2.2) *
        P.strandMult m ((P.cableTriple m x).1, 1) + (P.cableTriple m x).2.1 <
      P.strandMult m ((P.cableTriple m x).1, 0) * P.strandMult m ((P.cableTriple m x).1, 1) :=
    fun x => lt (P.cableTriple_valid m x).1 (P.cableTriple_valid m x).2
  let f : (P.cable m).Crossing → Fin N := fun x =>
    ⟨_, (Nat.add_lt_add_left (hlt x) _).trans_le (h' _)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have e : off (P.cableTriple m x).1 + _ = off (P.cableTriple m y).1 + _ := congrArg Fin.val hxy
    have hx := hlt x
    have hy := hlt y
    obtain ⟨hx1, hx2⟩ := P.cableTriple_valid m x
    obtain ⟨hy1, hy2⟩ := P.cableTriple_valid m y
    refine P.cableTriple_injective m ?_
    generalize P.cableTriple m x = t at *
    generalize P.cableTriple m y = t' at *
    obtain ⟨c, a, b⟩ := t
    obtain ⟨c', a', b'⟩ := t'
    dsimp only at *
    rcases lt_trichotomy c c' with hc | rfl | hc
    · have := h c c' hc
      omega
    · have e' := Nat.add_left_cancel e
      have hB : 0 < P.strandMult m (c, 1) := by omega
      have h1 := congrArg (· / P.strandMult m (c, 1)) e'
      simp only [Nat.mul_comm _ (P.strandMult m (c, 1)), Nat.mul_add_div hB,
        Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hy1] at h1
      have h2 : P.strandMult m (c, 0) - 1 - b = P.strandMult m (c, 0) - 1 - b' := h1
      rw [h2] at e'
      obtain rfl : b = b' := by omega
      obtain rfl : a = a' := by omega
      rfl
    · have := h c' c hc
      omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,
    (Fintype.card_fin _).trans (hN.trans (Fintype.card_fin _).symm)⟩), fun x => rfl⟩

/-- **Codes with the labels of a cable**: if labels that tell the arcs of a code `Q` apart are
labels along the bands and grids of the cable of a code `P`, then `Q` is this cable. -/
theorem iso_of_isBandLabel {Q : PD} (e : (P.cable m).Crossing ≃ Q.Crossing) {φ : Q.Dart → S}
    (hφ : ∀ d d', φ d' = φ d → d' = d ∨ d' = Q.edge d) (hB : IsBandLabel m H V ψ)
    (he : ∀ x i, φ (e x, i) = gridLabel H V (P.cableTriple m x, i))
    (ho : ∀ x i, Q.isOver (e x, i) = P.isOver ((P.cableTriple m x).1, i))
    (hl : Q.loops = (P.cable m).loops) : (P.cable m).Iso Q := by
  refine ⟨hl.symm, e, fun _ => 0, fun x i => ?_, fun x i => ?_⟩
  · rw [add_zero, add_zero]
    have h1 := P.cableTriple_edge_eq m (x, i)
    have h2 : φ (e ((P.cable m).edge (x, i)).1, ((P.cable m).edge (x, i)).2) = φ (e x, i) := by
      rw [he, he, h1]
      exact hB.cableEdge (P.cableTriple_valid m x)
    rcases hφ _ _ h2 with h3 | h3
    · obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      exact absurd (Prod.ext (e.injective h4) h5) ((P.cable m).edge_ne (x, i))
    · exact h3.symm
  · rw [add_zero]
    exact ho x i

end RefinedNotions
