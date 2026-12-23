/-
Checks on lists for octagonal surfaces, and coorientable coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Canon.Published3.NormalSurface.TwoSided

/-!
# Octagonal and two-sided coordinates

The algorithms of the proofs read the coordinates of an almost normal surface from a list of numbers
and test there that it has one octagon and no two kinds of pieces that meet.  This is the official
condition.  A normal surface is coorientable in the sense of the proofs, by values in `ZMod 2` that
name the sides of its pieces, exactly when it is two-sided.

## Main results

* `Published3.Links.TwoSidedCoordinates.isOctagonalList_iff`
* `Published3.Links.TwoSidedCoordinates.isCoorientable_iff`
-/

namespace Published3.Links.TwoSidedCoordinates

open Published3.NormalSurface _root_.NormalSurface

/-- **Octagonal coordinates**: the test on the lists of a gluing and of coordinates is the official
condition on the coordinates. -/
theorem isOctagonalList_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ) :
    isOctagonalList g.numberList (coordinateList x) = true ↔ IsOctagonal x := by
  rw [g.isOctagonalList_iff, IsOctagonal]
  have h7 : (Finset.univ.filter fun k : Fin 10 => 7 ≤ k) = {7, 8, 9} := by decide
  refine and_congr ?_ (forall_congr' fun t => forall₂_congr fun k l => ?_)
  · simp [h7, add_assoc]
  · simp only [Fin.le_def]
    refine forall₂_congr fun _ _ => ?_
    tauto

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The pieces of a type in the order of their numbers. -/
def pieces (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 10) : List (τ × Fin 10 × ℕ) :=
  (List.range (x (t, k))).map fun i => (t, k, i)

/-- The type of squares with an arc around the corner `b` of the face opposite to `a`. -/
def squareType : Fin 4 → Fin 4 → Fin 10 :=
  ![![4, 4, 5, 6], ![4, 4, 6, 5], ![5, 6, 4, 4], ![6, 5, 4, 4]]

/-- The pieces of a type in the order of their arcs around a corner on one of their sides. -/
def cornerPieces (x : τ × Fin 10 → ℕ) (t : τ) (b : Fin 4) (k : Fin 10) : List (τ × Fin 10 × ℕ) :=
  if b ∈ pieceSide k then pieces x t k else (pieces x t k).reverse

/-- The pieces at a corner of a face: triangles, squares of one type and octagons of two types. -/
theorem arcPieces_eq (x : τ × Fin 10 → ℕ) (t : τ) {a b : Fin 4} (h : b ≠ a) :
    ∃ k l : Fin 10, 7 ≤ k.val ∧ 7 ≤ l.val ∧ arcPieces x t a b =
      pieces x t (b.castLE (by norm_num)) ++ (cornerPieces x t b (squareType a b) ++
        (cornerPieces x t b k ++ (cornerPieces x t b l ++ []))) := by
  refine ⟨if squareType a b = 4 then 8 else 7, if squareType a b = 6 then 8 else 9, ?_, ?_, ?_⟩
  · revert a b; decide
  · revert a b; decide
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

/-- There are as many pieces of a type as the coordinates say. -/
theorem length_pieces (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 10) :
    (pieces x t k).length = x (t, k) := by
  simp [pieces]

/-- The pieces of a type by their numbers. -/
theorem getElem?_pieces {k : Fin 10} {i : ℕ} {p : τ × Fin 10 × ℕ} :
    (pieces x t k)[i]? = some p ↔ i < x (t, k) ∧ p = (t, k, i) := by
  rw [pieces, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.getElem_range] at h2
    exact ⟨by simpa using h1, by rw [h2]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨i, by simp [h], rfl⟩

/-- The pieces of a type in the opposite order. -/
theorem getElem?_reverse_pieces {k : Fin 10} {i : ℕ} {p : τ × Fin 10 × ℕ} :
    (pieces x t k).reverse[i]? = some p ↔ i < x (t, k) ∧ p = (t, k, x (t, k) - 1 - i) := by
  by_cases hi : i < x (t, k)
  · rw [List.getElem?_reverse (by rwa [length_pieces]), length_pieces, getElem?_pieces]
    exact and_congr_left fun _ => iff_of_true (by omega) hi
  · rw [List.getElem?_eq_none (by simpa [length_pieces] using hi)]
    exact iff_of_false (by simp) fun h => hi h.1

/-- The types with an arc around a corner of a face. -/
theorem arcNumber_eq_one : ∀ (k : Fin 10) {a b : Fin 4}, b ≠ a → arcNumber k a b = 1 →
    k.val = b.val ∨ k.val = (squareType a b).val ∨ 7 ≤ k.val := by
  decide

/-- The triangles and squares around a corner of a face have arcs there, and the squares are
numbered upwards at the corners on their first side. -/
theorem squareType_spec : ∀ {a b : Fin 4}, b ≠ a →
    arcNumber (b.castLE (by norm_num)) a b = 1 ∧ arcNumber (squareType a b) a b = 1 ∧
      4 ≤ (squareType a b).val ∧ (squareType a b).val < 7 ∧
      (b ∈ pieceSide (squareType a b) ↔ b.val = 0 ∨ b.val = (squareType a b).val - 3) := by
  decide

/-- Without octagons the pieces at a corner of a face are in the order of their arcs. -/
theorem getElem?_arcPieces (hoct : ∀ k : Fin 10, 7 ≤ k.val → x (t, k) = 0) {a b : Fin 4} (h : b ≠ a)
    {i : ℕ} {p : τ × Fin 10 × ℕ} :
    (arcPieces x t a b)[i]? = some p ↔ p.1 = t ∧ IsPieceArc x p a b i := by
  have hnil : ∀ k : Fin 10, 7 ≤ k.val → cornerPieces x t b k = [] := fun k hk => by
    simp [cornerPieces, pieces, hoct k hk]
  obtain ⟨k, l, hk, hl, e⟩ := arcPieces_eq x t h
  rw [e, hnil k hk, hnil l hl, List.append_nil, List.append_nil, List.append_nil,
    List.getElem?_append, length_pieces]
  obtain ⟨h1, h2, h3, h4, h5⟩ := squareType_spec h
  obtain ⟨u, m, j⟩ := p
  have hb : m = b.castLE (by norm_num) ↔ m.val = b.val := Fin.ext_iff
  have hs : m = squareType a b ↔ m.val = (squareType a b).val := Fin.ext_iff
  have hlt := b.isLt
  -- an arc is on a triangle or on a square
  have hm : IsPieceArc x (t, m, j) a b i → m.val = b.val ∨ m.val = (squareType a b).val := fun hp =>
    (arcNumber_eq_one m h hp.2.1).imp_right fun hm => hm.resolve_right fun hm => by
      have := hp.1
      rw [hoct m hm] at this
      exact absurd this (Nat.not_lt_zero _)
  by_cases hi : i < x (t, b.castLE (by norm_num))
  · rw [if_pos hi, getElem?_pieces, and_iff_right hi]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hi, h1, if_pos rfl⟩
    · rintro ⟨hu, hp⟩
      obtain rfl : u = t := hu
      have hl := hp.2.2
      rcases hm hp with hmb | hms
      · obtain rfl := hb.2 hmb
        rw [pieceLayer, if_pos hmb] at hl
        rw [← hl]
      · simp only [pieceLayer] at hl
        split_ifs at hl <;> omega
  · rw [if_neg hi]
    by_cases hside : b ∈ pieceSide (squareType a b)
    · have hside' := h5.1 hside
      rw [cornerPieces, if_pos hside, getElem?_pieces]
      constructor
      · rintro ⟨h6, h7⟩
        simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl, rfl⟩ := h7
        refine ⟨rfl, h6, h2, ?_⟩
        simp only [pieceLayer]
        split_ifs <;> omega
      · rintro ⟨hu, hp⟩
        obtain rfl : u = t := hu
        have hl := hp.2.2
        have h6 := hp.1
        rcases hm hp with hmb | hms
        · obtain rfl := hb.2 hmb
          rw [pieceLayer, if_pos hmb] at hl
          dsimp only at hl h6
          omega
        · obtain rfl := hs.2 hms
          simp only [pieceLayer] at hl h6
          split_ifs at hl
          all_goals first | omega | exact ⟨by omega, by simp; omega⟩
    · have hside' := mt h5.2 hside
      rw [cornerPieces, if_neg hside, getElem?_reverse_pieces]
      constructor
      · rintro ⟨h6, h7⟩
        simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl, rfl⟩ := h7
        refine ⟨rfl, by dsimp only; omega, h2, ?_⟩
        simp only [pieceLayer]
        split_ifs <;> omega
      · rintro ⟨hu, hp⟩
        obtain rfl : u = t := hu
        have hl := hp.2.2
        have h6 := hp.1
        rcases hm hp with hmb | hms
        · obtain rfl := hb.2 hmb
          rw [pieceLayer, if_pos hmb] at hl
          dsimp only at hl h6
          omega
        · obtain rfl := hs.2 hms
          simp only [pieceLayer] at hl h6
          split_ifs at hl
          all_goals first | omega | exact ⟨by omega, by simp; omega⟩

/-- **Coorientable coordinates**: the pieces of a normal surface have sides named by values in
`ZMod 2` that agree across the arcs exactly when the surface is two-sided. -/
theorem isCoorientable_iff {g : TetrahedralGluing τ} (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) :
    g.IsCoorientable x ↔ IsTwoSided g x := by
  classical
  have hne (t : τ) {a b : Fin 4} (h : b ≠ a) : g.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := by
    rw [← g.vertexMap_self]
    exact (g.vertexMap (t, a)).injective.ne h
  -- a side is read in the same way at an arc of the piece
  have hread : ∀ (k : Fin 10) (a b : Fin 4), k.val < 7 → arcNumber k a b = 1 →
      (b ∈ pieceSide k ↔ layerReversal k b = 0) := by
    decide
  have hadd : ∀ v w : ZMod 2, v ≠ 0 → (¬w = 0 ↔ v + w = 0) := by decide
  have hz : ∀ v w : ZMod 2, (v = 0 ↔ w = 0) ↔ v = w := by decide
  have hlt {p : τ × Fin 10 × ℕ} {a b i} (hp : IsPieceArc x p a b i) : p.2.1.val < 7 := by
    by_contra hk
    have := hp.1
    rw [hoct _ _ (not_lt.1 hk)] at this
    exact absurd this (Nat.not_lt_zero _)
  have hmem (ν : τ × Fin 10 × ℕ → ZMod 2) {p : τ × Fin 10 × ℕ} {a b i}
      (hp : IsPieceArc x p a b i) :
      b ∈ (if ν p = 0 then pieceSide p.2.1 else (pieceSide p.2.1)ᶜ) ↔
        ν p + layerReversal p.2.1 b = 0 := by
    split_ifs with h
    · rw [h, zero_add, hread _ _ _ (hlt hp) hp.2.1]
    · rw [Finset.mem_compl, hread _ _ _ (hlt hp) hp.2.1, hadd _ _ h]
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨fun p => if ν p = 0 then pieceSide p.2.1 else (pieceSide p.2.1)ᶜ, fun p => ?_,
      fun t a b hba p hp => ?_⟩
    · dsimp only
      split_ifs
      exacts [.inl rfl, .inr rfl]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
      obtain ⟨rfl, hp1⟩ := (getElem?_arcPieces (hoct _) hba).1 h1
      obtain ⟨h3, hp2⟩ := (getElem?_arcPieces (hoct _) (hne _ hba)).1 h2
      rw [hmem ν hp1, hmem ν hp2, hν p.1 p.2 a b i hba.symm hp1 h3 hp2]
  · rintro ⟨side, hside, hs⟩
    obtain ⟨ν, hν⟩ : ∃ ν : τ × Fin 10 × ℕ → ZMod 2, ∀ p,
        side p = if ν p = 0 then pieceSide p.2.1 else (pieceSide p.2.1)ᶜ := by
      refine ⟨fun p => if side p = pieceSide p.2.1 then 0 else 1, fun p => ?_⟩
      by_cases h : side p = pieceSide p.2.1
      · simp [h]
      · simpa [h] using (hside p).resolve_left h
    refine ⟨ν, fun p q a b i hab hp hq hq' => ?_⟩
    have h1 := (getElem?_arcPieces (hoct p.1) hab.symm).2 ⟨rfl, hp⟩
    have h2 := (getElem?_arcPieces (hoct _) (hne p.1 hab.symm)).2 ⟨hq, hq'⟩
    have h3 := hs p.1 a b hab.symm (p, q)
      (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨h1, h2⟩⟩)
    rwa [hν, hν, hmem ν hp, hmem ν hq', hz] at h3

end Published3.Links.TwoSidedCoordinates
