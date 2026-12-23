/-
Labels on the lines of a planar word in which strands are replaced by parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledLayerMoves
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionWindows
import Canon.Lemmas.RefinedNotions.Satellite.CodeOrientation
import Canon.Lemmas.RefinedNotions.Satellite.SlicedHomology

/-!
# Labels on the lines of nested arcs and grids

Labels that are constant along the arcs of a planar word are followed through the words by which a
cap, a cup and a crossing are replaced when their strands become bands of parallels: nested caps,
nested cups and a grid of crossings.

## Main results

* `RefinedNotions.wordRel_of_isWordLabelling`: labels that are constant along a word.
* `RefinedNotions.wordRel_nestedCaps`, `RefinedNotions.wordRel_nestedCups`: labels along nested arcs.
* `RefinedNotions.wordRel_grid`: labels along a grid of crossings.
-/

open BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

variable {S : Type*}

/-! ### Labels on lines without ends -/

/-- Labels on the lines below and above a piece and around its crossing. -/
def StepRel : PlanarPiece → (ℕ → S) → (ℕ → S) → (Fin 4 → S) → Prop
  | .cup i, x, y, _ => (∀ a < i, y a = x a) ∧ (∀ b, y (i + 2 + b) = x (i + b)) ∧ y i = y (i + 1)
  | .cap i, x, y, _ => (∀ a < i, x a = y a) ∧ (∀ b, x (i + 2 + b) = y (i + b)) ∧ x i = x (i + 1)
  | .cross i _, x, y, k => (∀ a < i, x a = y a) ∧ (∀ b, x (i + 2 + b) = y (i + 2 + b)) ∧
      k = ![x i, x (i + 1), y (i + 1), y i]

/-- Labels on the lines of a word, counted from below, and around its crossings. -/
def WordRel : List PlanarPiece → (ℕ → ℕ → S) → (ℕ → Fin 4 → S) → Prop
  | [], _, _ => True
  | p :: w, G, κ => StepRel p (G 0) (G 1) (κ 0) ∧
      WordRel w (fun s => G (s + 1)) fun c => κ (c + p.crossings)

/-- Labels on the lines of two words, one above the other. -/
theorem wordRel_append : ∀ {v w : List PlanarPiece} {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S},
    WordRel (v ++ w) G κ ↔ WordRel v G κ ∧
      WordRel w (fun s => G (s + v.length)) fun c => κ (c + wordCrossings v)
  | [], w, G, κ => (true_and _).to_iff.symm
  | p :: v, w, G, κ => by
    simp only [List.cons_append, WordRel, wordRel_append, and_assoc, List.length_cons,
      wordCrossings_cons]
    simp only [Nat.add_assoc, Nat.add_comm (wordCrossings v)]

/-- Labels on the lines of a word, without label outside. -/
def lineFun (F : ℕ → ℕ → Option S) (n : ℕ) (w : List PlanarPiece) (s a : ℕ) : Option S :=
  if a < lineWidth n w (w.length - s) then F (w.length - s) a else none

/-- Labels around the crossings of a word, by their numbers. -/
def crossFun {N : ℕ} (φ : Fin N → Fin 4 → Option S) (c : ℕ) : Fin 4 → Option S :=
  if h : c < N then φ ⟨c, h⟩ else fun _ => none

/-- Labels that are constant along a piece, without label outside. -/
theorem stepRel_of_isConstant {n : ℕ} (p : PlanarPiece) (h : p.place + p.ins ≤ n)
    {x y : ℕ → Option S} {φ : Fin p.crossings → Fin 4 → Option S}
    (hA : IsConstant (pieceArcs p h) x y φ) {k : Fin 4 → Option S} (hk : ∀ c, k = φ c) :
    StepRel p (fun a => if a < n then x a else none)
      (fun a => if a < p.after n then y a else none) k := by
  have key : ∀ {m m' : ℕ} {u v : ℕ → Option S} {a b : ℕ}, (a < m ↔ b < m') →
      (a < m → u a = v b) → (if a < m then u a else none) = if b < m' then v b else none := by
    intro m m' u v a b h1 h2
    by_cases h3 : a < m
    · rw [if_pos h3, if_pos (h1.1 h3), h2 h3]
    · rw [if_neg h3, if_neg fun h4 => h3 (h1.2 h4)]
  match p, h with
  | .cup i, h =>
    obtain ⟨h1, h2, h3⟩ := (isConstant_flatArcs_iff _ _ _ _).trans ((constant_flip_iff _ _ _).trans
      (constant_capAt_iff h _ _)) |>.1 hA
    have h' : i ≤ n := h
    exact ⟨fun a ha => key (m := n + 2) (by omega) fun _ => h1 a ha,
      fun b => key (m := n + 2) (by omega) fun hb => h2 b (show b < n - i by omega),
      key (m := n + 2) (m' := n + 2) (by omega) fun _ => h3⟩
  | .cap i, h =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
      have h' : i + 2 ≤ n := h
      omega⟩
    have h' : i + 2 ≤ m + 2 := h
    obtain ⟨h1, h2, h3⟩ := (isConstant_flatArcs_iff _ _ _ _).trans
      (constant_capAt_iff (n := m) (i := i) (by omega) _ _) |>.1 hA
    exact ⟨fun a ha => key (m' := m + 2 - 2) (by omega) fun _ => h1 a ha,
      fun b => key (m' := m + 2 - 2) (by omega) fun hb => h2 b (by omega),
      key (by omega) fun _ => h3⟩
  | .cross i o, h =>
    have h' : i + 2 ≤ n := h
    obtain ⟨h1, h2, h3⟩ := (isConstant_crossingArcs_iff h _ _ _).1 hA
    refine ⟨fun a ha => key (m' := n) Iff.rfl fun _ => h1 a ha,
      fun b => key (m' := n) Iff.rfl fun hb => h2 b (show b < n - i - 2 by omega),
      (hk (0 : Fin 1)).trans ((funext h3).trans ?_)⟩
    have e : ∀ (u : ℕ → Option S) (a), a < n → (if a < n then u a else none) = u a :=
      fun u a ha => if_pos ha
    show ![x i, x (i + 1), y (i + 1), y i] = ![if i < n then x i else none,
      if i + 1 < n then x (i + 1) else none, if i + 1 < n then y (i + 1) else none,
      if i < n then y i else none]
    rw [e x i (by omega), e x (i + 1) (by omega), e y i (by omega), e y (i + 1) (by omega)]

/-- Labels that are constant along a word, without label outside. -/
theorem wordRel_of_isWordLabelling {F : ℕ → ℕ → Option S} : ∀ {n : ℕ} {w : List PlanarPiece}
    {h : Fits n w} {φ : Fin (wordCrossings w) → Fin 4 → Option S},
    IsWordLabelling F n w h φ → WordRel w (lineFun F n w) (crossFun φ)
  | _, [], _, _, _ => trivial
  | n, p :: w, h, φ, ⟨h1, h2⟩ => by
    have e : ∀ s, lineFun F n (p :: w) (s + 1) = lineFun F (p.after n) w s := fun s => by
      funext a
      have hs : (p :: w).length - (s + 1) = w.length - s := by simp
      rw [lineFun, lineFun, hs, show lineWidth n (p :: w) (w.length - s) =
        lineWidth (p.after n) w (w.length - s) from if_neg (by omega)]
    have e0 : lineFun F n (p :: w) 0 = fun a => if a < n then F (w.length + 1) a else none := by
      funext a
      rw [lineFun, Nat.sub_zero, lineWidth_length]
      rfl
    have e1 : lineFun F (p.after n) w 0 = fun a =>
        if a < p.after n then F w.length a else none := by
      funext a
      rw [lineFun, Nat.sub_zero, lineWidth_length]
    refine ⟨?_, ?_⟩
    · rw [e0, e 0, e1]
      refine stepRel_of_isConstant p h.1 h1 fun c => ?_
      have hc : (c : ℕ) = 0 := by
        have := c.isLt
        have := crossings_le_one p
        omega
      have h0 : 0 < wordCrossings (p :: w) := by
        rw [wordCrossings_cons]
        have := c.isLt
        omega
      rw [crossFun, dif_pos h0]
      exact congrArg φ (Fin.ext hc.symm)
    · have := wordRel_of_isWordLabelling h2
      rw [funext e]
      convert this using 1
      funext c
      by_cases hc : c < wordCrossings w
      · rw [crossFun, crossFun, dif_pos hc, dif_pos (by rw [wordCrossings_cons]; omega)]
        exact congrArg φ (Fin.ext (Nat.add_comm _ _))
      · rw [crossFun, crossFun, dif_neg hc, dif_neg (by rw [wordCrossings_cons]; omega)]

/-! ### Cabled pieces -/

/-- Labels along nested caps. -/
theorem wordRel_nestedCaps : ∀ (n c : ℕ) {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S},
    WordRel ((nestedCaps n).map (PlanarPiece.move c)) G κ →
      (∀ a < c, G 0 a = G n a) ∧ (∀ b, G 0 (c + 2 * n + b) = G n (c + b)) ∧
        ∀ q < n, G 0 (c + q) = G 0 (c + 2 * n - 1 - q)
  | 0, c, G, κ, _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, c, G, κ, h => by
    have e : (nestedCaps (n + 1)).map (PlanarPiece.move c) =
        (nestedCaps n).map (PlanarPiece.move (c + 1)) ++ [.cap c] := by
      simp [nestedCaps, List.map_map]
    have hl : ((nestedCaps n).map (PlanarPiece.move (c + 1))).length = n := by
      simp [nestedCaps_eq]
    rw [e, wordRel_append, hl] at h
    obtain ⟨h1, ⟨h2, h3, h4⟩, -⟩ := h
    obtain ⟨g1, g2, g3⟩ := wordRel_nestedCaps n (c + 1) h1
    simp only [Nat.zero_add, Nat.add_comm 1 n] at h2 h3 h4
    refine ⟨fun a ha => (g1 a (by omega)).trans (h2 a ha), fun b => ?_, fun q hq => ?_⟩
    · have := g2 (b + 1)
      rw [show c + 1 + 2 * n + (b + 1) = c + 2 * (n + 1) + b by ring,
        show c + 1 + (b + 1) = c + 2 + b by ring] at this
      exact this.trans (h3 b)
    · rcases q with _ | q
      · have := g2 0
        rw [show c + 1 + 2 * n + 0 = c + 2 * (n + 1) - 1 - 0 by omega, Nat.add_zero] at this
        exact (g1 c (by omega)).trans (h4.trans this.symm)
      · have := g3 q (by omega)
        rwa [show c + 1 + q = c + (q + 1) by omega,
          show c + 1 + 2 * n - 1 - q = c + 2 * (n + 1) - 1 - (q + 1) by omega] at this

/-- Labels along nested cups. -/
theorem wordRel_nestedCups : ∀ (n c : ℕ) {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S},
    WordRel ((nestedCups n).map (PlanarPiece.move c)) G κ →
      (∀ a < c, G n a = G 0 a) ∧ (∀ b, G n (c + 2 * n + b) = G 0 (c + b)) ∧
        ∀ q < n, G n (c + q) = G n (c + 2 * n - 1 - q)
  | 0, c, G, κ, _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, c, G, κ, h => by
    have e : (nestedCups (n + 1)).map (PlanarPiece.move c) =
        .cup c :: (nestedCups n).map (PlanarPiece.move (c + 1)) := by
      simp [nestedCups, List.map_map]
    rw [e] at h
    obtain ⟨⟨h2, h3, h4⟩, h1⟩ := h
    obtain ⟨g1, g2, g3⟩ := wordRel_nestedCups n (c + 1) h1
    simp only [Nat.zero_add] at g1 g2 g3
    refine ⟨fun a ha => (g1 a (by omega)).trans (h2 a ha), fun b => ?_, fun q hq => ?_⟩
    · have := g2 (b + 1)
      rw [show c + 1 + 2 * n + (b + 1) = c + 2 * (n + 1) + b by ring,
        show c + 1 + (b + 1) = c + 2 + b by ring] at this
      exact this.trans (h3 b)
    · rcases q with _ | q
      · have := g2 0
        rw [show c + 1 + 2 * n + 0 = c + 2 * (n + 1) - 1 - 0 by omega, Nat.add_zero] at this
        exact (g1 c (by omega)).trans (h4.trans this.symm)
      · have := g3 q (by omega)
        rwa [show c + 1 + q = c + (q + 1) by omega,
          show c + 1 + 2 * n - 1 - q = c + 2 * (n + 1) - 1 - (q + 1) by omega] at this

/-- Labels along a strand that crosses `B` strands. -/
theorem wordRel_crossingRow (o : Bool) : ∀ (B c : ℕ) {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S},
    WordRel ((crossingRow o B).map (PlanarPiece.move c)) G κ →
      (∀ a < c, G 0 a = G B a) ∧ (∀ b, G 0 (c + 1 + B + b) = G B (c + 1 + B + b)) ∧
        ∃ h : ℕ → S, h 0 = G 0 c ∧ h B = G B (c + B) ∧
          ∀ b < B, κ b = ![h b, G 0 (c + 1 + b), h (b + 1), G B (c + b)]
  | 0, c, G, κ, _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => G 0 c, rfl, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | B + 1, c, G, κ, h => by
    have e : (crossingRow o (B + 1)).map (PlanarPiece.move c) =
        .cross c o :: (crossingRow o B).map (PlanarPiece.move (c + 1)) := by
      simp [crossingRow, List.map_map]
    rw [e] at h
    obtain ⟨⟨h2, h3, h4⟩, h1⟩ := h
    obtain ⟨g1, g2, f, f0, fB, g3⟩ := wordRel_crossingRow o B (c + 1) h1
    simp only [Nat.zero_add] at g1 g2 f0 fB g3
    refine ⟨fun a ha => (h2 a ha).trans (g1 a (by omega)), fun b => ?_,
      fun b => b.casesOn (G 0 c) f, rfl, ?_, fun b hb => ?_⟩
    · have h5 := h3 (B + b)
      have h6 := g2 b
      rw [show c + 2 + (B + b) = c + 1 + (B + 1) + b by ring] at h5
      rw [show c + 1 + 1 + B + b = c + 1 + (B + 1) + b by ring] at h6
      exact h5.trans h6
    · exact fB.trans (congrArg (G (B + 1)) (by ring))
    · rcases b with _ | b
      · refine h4.trans ?_
        rw [← f0, g1 c (by omega)]
        rfl
      · refine (g3 b (by omega)).trans ?_
        have h5 := h3 b
        rw [show c + 2 + b = c + 1 + 1 + b by ring] at h5
        rw [← h5, show c + 1 + 1 + b = c + 1 + (b + 1) by ring,
          show c + 1 + b = c + (b + 1) by ring]

/-- The length of a row of crossings. -/
theorem length_crossingRow (o : Bool) : ∀ B, (crossingRow o B).length = B
  | 0 => rfl
  | B + 1 => by simp [crossingRow, length_crossingRow o B]

/-- The length of a grid of crossings. -/
theorem length_grid (o : Bool) : ∀ A B, (grid o A B).length = A * B
  | 0, B => (Nat.zero_mul B).symm
  | A + 1, B => by simp [grid, length_grid o A B, length_crossingRow, Nat.succ_mul]

/-- Labels along a grid of crossings. -/
theorem wordRel_grid (o : Bool) (B : ℕ) : ∀ (A c : ℕ) {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S},
    WordRel ((grid o A B).map (PlanarPiece.move c)) G κ →
      (∀ a < c, G 0 a = G (A * B) a) ∧ (∀ b, G 0 (c + A + B + b) = G (A * B) (c + A + B + b)) ∧
        ∃ H V : ℕ → ℕ → S, (∀ a < A, H a 0 = G 0 (c + a) ∧ H a B = G (A * B) (c + B + a)) ∧
          (∀ b < B, V A b = G 0 (c + A + b) ∧ V 0 b = G (A * B) (c + b)) ∧
          ∀ a < A, ∀ b < B, κ ((A - 1 - a) * B + b) = ![H a b, V (a + 1) b, H a (b + 1), V a b]
  | 0, c, G, κ, _ => by
    refine ⟨fun _ _ => by rw [Nat.zero_mul], fun _ => by rw [Nat.zero_mul], fun _ _ => G 0 0,
      fun _ b => G 0 (c + b), fun _ h => absurd h (Nat.not_lt_zero _), fun b _ => ⟨rfl, ?_⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [Nat.zero_mul]
  | A + 1, c, G, κ, h => by
    have e : (grid o (A + 1) B).map (PlanarPiece.move c) =
        (grid o A B).map (PlanarPiece.move (c + 1)) ++
          (crossingRow o B).map (PlanarPiece.move c) := by
      simp [grid, List.map_map]
    rw [e, wordRel_append, List.length_map, length_grid, wordCrossings_move,
      wordCrossings_grid] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨g1, g2, H, V, gH, gV, g3⟩ := wordRel_grid o B A (c + 1) h1
    obtain ⟨r1, r2, f, f0, fB, r3⟩ := wordRel_crossingRow o B c h2
    have hAB : (A + 1) * B = B + A * B := by ring
    simp only [Nat.zero_add, ← hAB] at r1 r2 f0 fB r3
    refine ⟨fun a ha => (g1 a (by omega)).trans (r1 a ha), fun b => ?_,
      fun a => a.casesOn f H, fun a => a.casesOn (fun b => G ((A + 1) * B) (c + b)) V,
      fun a ha => ?_, fun b hb => ⟨?_, rfl⟩, fun a ha b hb => ?_⟩
    · have h5 := g2 b
      have h6 := r2 (A + b)
      rw [show c + 1 + A + B + b = c + (A + 1) + B + b by ring] at h5
      rw [show c + 1 + B + (A + b) = c + (A + 1) + B + b by ring] at h6
      exact h5.trans h6
    · rcases a with _ | a
      · exact ⟨f0.trans (g1 c (by omega)).symm, fB⟩
      · obtain ⟨h5, h6⟩ := gH a (by omega)
        refine ⟨h5.trans (congrArg (G 0) (by ring)), h6.trans ?_⟩
        have h7 := r2 a
        rw [show c + 1 + B + a = c + B + (a + 1) by ring] at h7 ⊢
        exact h7
    · exact (gV b hb).1.trans (congrArg (G 0) (by ring))
    · rcases a with _ | a
      · have h5 := r3 b hb
        rw [show A + 1 - 1 - 0 = A by omega, Nat.add_comm (A * B)]
        refine h5.trans ?_
        rw [← (gV b hb).2]
        rfl
      · rw [show A + 1 - 1 - (a + 1) = A - 1 - a by omega]
        exact g3 a (by omega) b hb

end RefinedNotions
