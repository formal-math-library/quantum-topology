import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CombValue

/-!
# The value of a block cable in the comb

With blocks of one or two strands in place of the places of a braid, the series of the cable in
the comb is, between the regroupings of the doubled blocks, the series of the braid with every
strand replaced by its block.

## Main definitions

* `Canon.FiniteType.StrandBlocks.placesBetween`: the places from one number to another.
* `Canon.FiniteType.StrandBlocks.blockRegroup`: the regroupings of all blocks.

## Main results

* `Canon.FiniteType.StrandBlocks.relabel_blockRegroup_mul_placeValue`.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion BraidWord CableFormula

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n N : ℕ} {Φ : FreeSeries R (Fin 2)}

/-- The places from `a` to before `b`. -/
def placesBetween (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x => a ≤ x ∧ (x : ℕ) < b

omit [Algebra ℚ R] in
theorem mem_placesBetween {a b : ℕ} {x : Fin N} :
    x ∈ placesBetween N a b ↔ a ≤ x ∧ (x : ℕ) < b := by
  simp [placesBetween]

omit [Algebra ℚ R] in
theorem placesBetween_of_le {a b : ℕ} (h : b ≤ a) : placesBetween N a b = ∅ := by
  ext x
  simp only [mem_placesBetween, Finset.notMem_empty, iff_false]
  omega

omit [Algebra ℚ R] in
theorem disjoint_placesBetween {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) :
    Disjoint (placesBetween N a b) (placesBetween N a' b') := by
  simp only [Finset.disjoint_left, mem_placesBetween]
  omega

omit [Algebra ℚ R] in
theorem placesBetween_union {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    placesBetween N a b ∪ placesBetween N b c = placesBetween N a c := by
  ext x
  simp only [Finset.mem_union, mem_placesBetween]
  omega

omit [Algebra ℚ R] in
theorem map_placesBetween {π : Equiv.Perm (Fin N)} {a b a' b' : ℕ}
    (h : ∀ x : Fin N, (a' ≤ π x ∧ (π x : ℕ) < b') ↔ (a ≤ x ∧ (x : ℕ) < b)) :
    (placesBetween N a b).map π.toEmbedding = placesBetween N a' b' := by
  ext x
  simp only [Finset.mem_map_equiv, mem_placesBetween, ← h (π.symm x), Equiv.apply_symm_apply]

section Swap

variable {a b : ℕ} {i : Fin (N - 1)}

omit [Algebra ℚ R] in
/-- An exchange of neighbours keeps a stretch of places that has both or neither. -/
theorem map_swap_placesBetween (h : b ≤ (i : ℕ) ∨ (i : ℕ) + 2 ≤ a ∨ a ≤ i ∧ (i : ℕ) + 2 ≤ b) :
    (placesBetween N a b).map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding =
      placesBetween N a b :=
  map_placesBetween fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, BraidGroup.left, BraidGroup.right] at * <;> omega

omit [Algebra ℚ R] in
/-- An exchange of neighbours moves the left one to the right. -/
theorem map_swap_left (ha : a = (i : ℕ)) (hb : b = (i : ℕ) + 1) :
    (placesBetween N a b).map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding =
      placesBetween N (a + 1) (b + 1) :=
  map_placesBetween fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, BraidGroup.left, BraidGroup.right] at * <;> omega

omit [Algebra ℚ R] in
/-- An exchange of neighbours moves the right one to the left. -/
theorem map_swap_right (ha : a = (i : ℕ) + 1) (hb : b = (i : ℕ) + 2) :
    (placesBetween N a b).map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding =
      placesBetween N (i : ℕ) ((i : ℕ) + 1) :=
  map_placesBetween fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, BraidGroup.left, BraidGroup.right] at * <;> omega

omit [Algebra ℚ R] in
/-- An exchange of neighbours in the places up to the left one. -/
theorem map_swap_initial (hb : b = (i : ℕ) + 1) :
    (placesBetween N 0 b).map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding =
      placesBetween N 0 (i : ℕ) ∪ placesBetween N ((i : ℕ) + 1) ((i : ℕ) + 2) := by
  ext x
  simp only [Finset.mem_map_equiv, Finset.mem_union, mem_placesBetween, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, BraidGroup.left, BraidGroup.right] at * <;> omega

end Swap

variable (Φ) in
/-- The regrouping of the block of a place: above, its strands stand together beside the places
before them. -/
def blockFactor (N : ℕ) (s : Fin n → ℕ) (p : Fin n) : gradedCompletion (degree R N) :=
  assoc (placesBetween N 0 (blockStart s p))
    (placesBetween N (blockStart s p) (blockStart s p + 1))
    (placesBetween N (blockStart s p + 1) (blockStart s p + s p)) Φ

/-- The place whose block holds a strand of the cable. -/
def blockPlace (N : ℕ) (s : Fin n → ℕ) (x : Fin N) : Option (Fin n) :=
  Fin.find? fun p => decide (blockStart s p ≤ x ∧ (x : ℕ) < blockStart s p + s p)

variable (Φ) in
/-- The regroupings of all blocks. -/
def blockRegroup (N : ℕ) (s : Fin n → ℕ) : gradedCompletion (degree R N) :=
  ((List.finRange n).map (blockFactor Φ N s)).prod

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

omit hΦ in
/-- A series that is fixed by the exchanges and commutes with the crossings of the letters of a
word commutes with the series of the word. -/
theorem commute_placeValue {z : gradedCompletion (degree R N)} :
    ∀ (w : BraidWord N), (∀ a ∈ w,
        relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) z = z ∧
          ∀ c, Commute (placeCrossing Φ a.1 c) z) → Commute (placeValue Φ w) z
  | [], _ => Commute.one_left z
  | a :: w, h => by
    obtain ⟨h₁, h₂⟩ := h a List.mem_cons_self
    have h' := commute_placeValue w fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [placeValue]
    refine Commute.mul_left ?_ (h₂ _)
    rw [← h₁]
    exact h'.map _

omit hΦ in
/-- The places of a letter. -/
theorem placeCrossing_eq (i : Fin (N - 1)) (c : ℤ) :
    placeCrossing Φ i c = blockCrossing (placesBetween N 0 (i : ℕ))
      (placesBetween N ((i : ℕ) + 1) ((i : ℕ) + 2)) (placesBetween N (i : ℕ) ((i : ℕ) + 1))
      c Φ := by
  have h₁ : Finset.Iio (BraidGroup.left i) = placesBetween N 0 (i : ℕ) := by
    ext x
    simp [mem_placesBetween, Fin.lt_def, BraidGroup.left]
  have h₂ : {BraidGroup.right i} = placesBetween N ((i : ℕ) + 1) ((i : ℕ) + 2) := by
    ext x
    simp [mem_placesBetween, Fin.ext_iff, BraidGroup.right]
    omega
  have h₃ : {BraidGroup.left i} = placesBetween N (i : ℕ) ((i : ℕ) + 1) := by
    ext x
    simp [mem_placesBetween, Fin.ext_iff, BraidGroup.left]
    omega
  rw [placeCrossing, h₁, h₂, h₃]

omit hΦ [Algebra ℚ R] in
/-- The first letter of a word on numbers. -/
theorem toWord_cons {a : ℕ × Bool} (h : a.1 < N - 1) (v : List (ℕ × Bool)) :
    toWord N (a :: v) = (⟨a.1, h⟩, a.2) :: toWord N v := by
  simp [toWord, h]

omit hΦ in
/-- The series of two letters. -/
theorem placeValue_pair (a b : Fin (N - 1) × Bool) :
    placeValue Φ [a, b] = relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))
      (placeCrossing Φ b.1 (if b.2 then 1 else -1)) *
        placeCrossing Φ a.1 (if a.2 then 1 else -1) := by
  simp [placeValue]

omit hΦ in
/-- The series of four letters. -/
theorem placeValue_four (a b c d : Fin (N - 1) × Bool) :
    placeValue Φ [a, b, c, d] =
      relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))
          (relabel (Equiv.swap (BraidGroup.left b.1) (BraidGroup.right b.1))
            (relabel (Equiv.swap (BraidGroup.left c.1) (BraidGroup.right c.1))
              (placeCrossing Φ d.1 (if d.2 then 1 else -1)))) *
        relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))
          (relabel (Equiv.swap (BraidGroup.left b.1) (BraidGroup.right b.1))
            (placeCrossing Φ c.1 (if c.2 then 1 else -1))) *
        relabel (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))
          (placeCrossing Φ b.1 (if b.2 then 1 else -1)) *
        placeCrossing Φ a.1 (if a.2 then 1 else -1) := by
  simp [placeValue, map_mul, mul_assoc]

/-- The letters that two neighbouring blocks of one or two strands put for a crossing make,
between their regroupings, the crossing of the blocks. -/
theorem assoc_mul_placeValue_grid {A B d : ℕ} (hA : A = 1 ∨ A = 2) (hB : B = 1 ∨ B = 2)
    (hN : d + A + B ≤ N) (b : Bool) :
    assoc (placesBetween N 0 d) (placesBetween N (d + A) (d + A + 1))
          (placesBetween N (d + A + 1) (d + A + B)) Φ *
        assoc (placesBetween N 0 d ∪ placesBetween N (d + A) (d + A + B))
          (placesBetween N d (d + 1)) (placesBetween N (d + 1) (d + A)) Φ *
        placeValue Φ (toWord N ((gridLetters A B).map fun i => (d + i, b))) =
      blockCrossing (placesBetween N 0 d) (placesBetween N (d + A) (d + A + B))
          (placesBetween N d (d + A)) (if b then 1 else -1) Φ *
        (assoc (placesBetween N 0 d) (placesBetween N d (d + 1))
            (placesBetween N (d + 1) (d + A)) Φ *
          assoc (placesBetween N 0 (d + A)) (placesBetween N (d + A) (d + A + 1))
            (placesBetween N (d + A + 1) (d + A + B)) Φ) := by
  have hc : (if b then (1 : ℤ) else -1) = 1 ∨ (if b then (1 : ℤ) else -1) = -1 := by
    cases b <;> simp
  have dis : ∀ {a b a' b' : ℕ}, b ≤ a' ∨ b' ≤ a →
      Disjoint (placesBetween N a b) (placesBetween N a' b') := disjoint_placesBetween
  have u : ∀ {a b c : ℕ}, a ≤ b → b ≤ c →
      placesBetween N a b ∪ placesBetween N b c = placesBetween N a c := placesBetween_union
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    simp only [gridLetters, rowLetters, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
      placesBetween_of_le le_rfl,
      assoc_empty_right hΦ, mul_one, one_mul]
  · rw [toWord_cons (by omega)]
    simp [toWord, placeValue, placeCrossing_eq]
  · rw [toWord_cons (by omega), toWord_cons (by omega)]
    simp (disch := first | omega | rfl | (dsimp only; omega)) only [toWord, List.filterMap_nil,
      placeValue_pair, placeCrossing_eq,
      relabel_blockCrossing, map_swap_placesBetween, map_swap_right, map_swap_initial,
      Nat.add_assoc, Nat.reduceAdd]
    have h := assoc_mul_blockCrossing_mul hΦ (A := placesBetween N 0 d)
      (B := placesBetween N (d + 1) (d + 2)) (C := placesBetween N (d + 2) (d + 3))
      (D := placesBetween N d (d + 1)) (dis (by omega)) (dis (by omega)) (dis (by omega))
      (dis (by omega)) (dis (by omega)) (dis (by omega)) hc
    simp (disch := omega) only [u] at h
    exact h
  · rw [toWord_cons (by omega), toWord_cons (by omega)]
    simp (disch := first | omega | rfl | (dsimp only; omega)) only [toWord, List.filterMap_nil,
      placeValue_pair, placeCrossing_eq,
      relabel_blockCrossing, map_swap_placesBetween, map_swap_left,
      Nat.add_assoc, Nat.reduceAdd]
    have h := assoc_mul_blockCrossing_mul' hΦ (A := placesBetween N 0 d)
      (B := placesBetween N d (d + 1)) (C := placesBetween N (d + 1) (d + 2))
      (D := placesBetween N (d + 2) (d + 3)) (dis (by omega)) (dis (by omega)) (dis (by omega))
      (dis (by omega)) (dis (by omega)) (dis (by omega)) hc
    simp (disch := omega) only [u] at h
    exact h
  · rw [toWord_cons (by omega), toWord_cons (by omega), toWord_cons (by omega),
      toWord_cons (by omega)]
    simp (disch := first | omega | rfl | (dsimp only; omega)) only [toWord, List.filterMap_nil,
      placeValue_four, placeCrossing_eq,
      relabel_blockCrossing, map_swap_placesBetween, map_swap_left, map_swap_right,
      map_swap_initial, Finset.map_union, Nat.add_assoc, Nat.reduceAdd]
    generalize hcd : (if b then (1 : ℤ) else -1) = c at hc ⊢
    set W := placesBetween N 0 d
    set d₁ := placesBetween N d (d + 1)
    set x₁ := placesBetween N (d + 1) (d + 2)
    set d₂ := placesBetween N (d + 2) (d + 3)
    set x₂ := placesBetween N (d + 3) (d + 4)
    have h₁ := assoc_mul_blockCrossing_mul hΦ (A := W) (B := d₂) (C := x₂) (D := d₁)
      (dis (by omega)) (dis (by omega)) (dis (by omega)) (dis (by omega)) (dis (by omega))
      (dis (by omega)) hc
    have h₂ := assoc_mul_blockCrossing_mul hΦ (A := W ∪ d₁) (B := d₂) (C := x₂) (D := x₁)
      (by rw [u (by omega) (by omega)]; exact dis (by omega))
      (by rw [u (by omega) (by omega)]; exact dis (by omega))
      (by rw [u (by omega) (by omega)]; exact dis (by omega))
      (dis (by omega)) (dis (by omega)) (dis (by omega)) hc
    have h₃ := assoc_mul_blockCrossing_mul' hΦ (A := W) (B := d₁) (C := x₁) (D := d₂ ∪ x₂)
      (dis (by omega)) (dis (by omega)) (by rw [u (by omega) (by omega)]; exact dis (by omega))
      (dis (by omega)) (by rw [u (by omega) (by omega)]; exact dis (by omega))
      (by rw [u (by omega) (by omega)]; exact dis (by omega)) hc
    have hcomm : Commute (assoc W d₂ x₂ Φ) (assoc (W ∪ (d₂ ∪ x₂)) d₁ x₁ Φ) :=
      commute_assoc_of_mem (assoc_mem_seriesInside (S := W ∪ (d₂ ∪ x₂))
          Finset.subset_union_left
          (Finset.subset_union_left.trans Finset.subset_union_right)
          (Finset.subset_union_right.trans Finset.subset_union_right))
        (.inl subset_rfl)
        (Finset.disjoint_union_left.2 ⟨dis (by omega),
          Finset.disjoint_union_left.2 ⟨dis (by omega), dis (by omega)⟩⟩)
        (Finset.disjoint_union_left.2 ⟨dis (by omega),
          Finset.disjoint_union_left.2 ⟨dis (by omega), dis (by omega)⟩⟩) (dis (by omega))
    have key : assoc W d₂ x₂ Φ * assoc (W ∪ (d₂ ∪ x₂)) d₁ x₁ Φ *
        (blockCrossing (W ∪ d₂) x₂ d₁ c Φ * blockCrossing W d₂ d₁ c Φ *
          blockCrossing (W ∪ d₁ ∪ d₂) x₂ x₁ c Φ * blockCrossing (W ∪ d₁) d₂ x₁ c Φ) =
        blockCrossing W (d₂ ∪ x₂) (d₁ ∪ x₁) c Φ *
          (assoc W d₁ x₁ Φ * assoc (W ∪ d₁ ∪ x₁) d₂ x₂ Φ) := by
      calc _ = assoc (W ∪ (d₂ ∪ x₂)) d₁ x₁ Φ * (assoc W d₂ x₂ Φ *
            (blockCrossing (W ∪ d₂) x₂ d₁ c Φ * blockCrossing W d₂ d₁ c Φ)) *
            (blockCrossing (W ∪ d₁ ∪ d₂) x₂ x₁ c Φ * blockCrossing (W ∪ d₁) d₂ x₁ c Φ) := by
            rw [hcomm.eq]
            simp only [mul_assoc]
        _ = assoc (W ∪ (d₂ ∪ x₂)) d₁ x₁ Φ * blockCrossing W (d₂ ∪ x₂) d₁ c Φ *
            (assoc (W ∪ d₁) d₂ x₂ Φ *
              (blockCrossing (W ∪ d₁ ∪ d₂) x₂ x₁ c Φ * blockCrossing (W ∪ d₁) d₂ x₁ c Φ)) := by
            rw [h₁]
            simp only [mul_assoc]
        _ = _ := by
            rw [h₂, ← mul_assoc, mul_assoc _ (blockCrossing W _ _ _ _), h₃, mul_assoc]
    simp (disch := omega) only [W, d₁, x₁, d₂, x₂, u] at key ⊢
    exact key

omit hΦ [Algebra ℚ R] in
/-- The blocks stand in the order of their places. -/
theorem blockStart_add_le (s : Fin n → ℕ) {p q : Fin n} (h : q < p) :
    blockStart s q + s q ≤ blockStart s p := by
  rw [blockStart, blockStart, add_comm, ← Finset.sum_insert (show q ∉ Finset.Iio q by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset (by simpa using h)
    (Finset.Iio_subset_Iio h.le))

omit hΦ [Algebra ℚ R] in
/-- A number in two blocks is in one. -/
theorem blockPlace_unique (s : Fin n → ℕ) {p q : Fin n} {x : ℕ}
    (hp : blockStart s p ≤ x ∧ x < blockStart s p + s p)
    (hq : blockStart s q ≤ x ∧ x < blockStart s q + s q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have := blockStart_add_le s h; omega
  · exact h
  · have := blockStart_add_le s h; omega

omit hΦ [Algebra ℚ R] in
/-- Every strand of the cable is in a block. -/
theorem exists_block : ∀ {n : ℕ} (s : Fin n → ℕ) {x : ℕ}, x < ∑ p, s p →
    ∃ p, blockStart s p ≤ x ∧ x < blockStart s p + s p
  | 0, s, x, h => by simp at h
  | n + 1, s, x, h => by
    rw [Fin.sum_univ_castSucc] at h
    by_cases hx : x < ∑ p : Fin n, s p.castSucc
    · obtain ⟨p, hp⟩ := exists_block (fun p : Fin n => s p.castSucc) hx
      refine ⟨p.castSucc, ?_⟩
      rwa [blockStart, ← Fin.map_castSuccEmb_Iio, Finset.sum_map]
    · refine ⟨Fin.last n, ?_⟩
      rw [blockStart, Fin.Iio_last_eq_map, Finset.sum_map]
      simp only [Fin.coe_castSuccEmb]
      omega

omit hΦ [Algebra ℚ R] in
/-- The strands of a block are those with its place. -/
theorem blockPlace_eq_some {s : Fin n → ℕ} {x : Fin N} {p : Fin n} :
    blockPlace N s x = some p ↔ blockStart s p ≤ x ∧ (x : ℕ) < blockStart s p + s p := by
  rw [blockPlace, Fin.find?_eq_some_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => decide_eq_false fun hq' =>
    hq.ne (blockPlace_unique s hq' h)⟩⟩

omit hΦ [Algebra ℚ R] in
/-- The strands over a place. -/
theorem preimage_blockPlace_singleton (s : Fin n → ℕ) (p : Fin n) :
    preimage (blockPlace N s) {p} =
      placesBetween N (blockStart s p) (blockStart s p + s p) := by
  ext x
  simp [blockPlace_eq_some, mem_placesBetween]

omit hΦ [Algebra ℚ R] in
/-- The strands over the places before a place. -/
theorem preimage_blockPlace_Iio {s : Fin n → ℕ} (hN : ∑ q, s q = N) (p : Fin n) :
    preimage (blockPlace N s) (Finset.Iio p) = placesBetween N 0 (blockStart s p) := by
  ext x
  simp only [mem_preimage, Finset.mem_Iio, blockPlace_eq_some, mem_placesBetween]
  constructor
  · rintro ⟨q, hq, h⟩
    have := blockStart_add_le s hq
    omega
  · intro hx
    obtain ⟨q, hq⟩ := exists_block s (show (x : ℕ) < ∑ q, s q by rw [hN]; exact x.isLt)
    refine ⟨q, ?_, hq⟩
    by_contra hpq
    rcases (not_lt.1 hpq).lt_or_eq with h | h
    · have := blockStart_add_le s h; omega
    · subst h; omega

omit hΦ [Algebra ℚ R] in
/-- The letters of a grid of two blocks. -/
theorem blockGrid_eq (s : Fin n → ℕ) (a : Fin (n - 1) × Bool) :
    blockGrid s a = (gridLetters (s (BraidGroup.left a.1)) (s (BraidGroup.right a.1))).map
      fun i => (blockStart s (BraidGroup.left a.1) + i, a.2) := by
  simp [blockGrid, List.map_map, Function.comp_def]

omit hΦ [Algebra ℚ R] in
/-- The grid moves the two blocks past each other. -/
theorem toPerm_grid_apply {A B d : ℕ} (hA : A = 1 ∨ A = 2) (hB : B = 1 ∨ B = 2)
    (hN : d + A + B ≤ N) (b : Bool) (x : Fin N) :
    (BraidGroup.toPerm (BraidGroup.ofWord
        (toWord N ((gridLetters A B).map fun i => (d + i, b)))) x : ℕ) =
      if d ≤ x ∧ (x : ℕ) < d + B then (x : ℕ) + A
        else if d + B ≤ x ∧ (x : ℕ) < d + A + B then (x : ℕ) - B else (x : ℕ) := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    simp only [gridLetters, rowLetters, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, Nat.add_zero, Nat.add_assoc,
      Nat.reduceAdd] <;>
    simp (disch := omega) only [toWord_cons] <;>
    simp only [toWord, List.filterMap_nil, BraidGroup.toPerm_ofWord_cons, BraidGroup.ofWord_nil,
      map_one, mul_one, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, BraidGroup.left,
      BraidGroup.right] <;>
    split_ifs <;> (try dsimp only at *) <;> omega

omit hΦ in
/-- A series inside the places before a crossing commutes with it. -/
theorem commute_blockCrossing_of_mem {A B C S : Finset (Fin N)}
    {x : gradedCompletion (degree R N)} (hx : x ∈ seriesInside (R := R) S) (hS : S ⊆ A)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (c : ℤ) :
    Commute x (blockCrossing A B C c Φ) :=
  ((commute_assoc_of_mem hx (.inr (.inr hS)) hBC.symm hAC.symm hAB.symm).mul_right
    (commute_of_disjoint hx (halfBraid_mem_seriesInside (S := B ∪ C) Finset.subset_union_left
      Finset.subset_union_right c)
      (Finset.disjoint_union_right.2 ⟨hAB.mono_left hS, hAC.mono_left hS⟩))).mul_right
    (commute_assoc_of_mem hx (.inl hS) hAC hAB hBC.symm)

omit hΦ [Algebra ℚ R] in
/-- A letter of a word on numbers is among them. -/
theorem mem_of_mem_toWord {v : List (ℕ × Bool)} {a : Fin (N - 1) × Bool} (h : a ∈ toWord N v) :
    ((a.1 : ℕ), a.2) ∈ v := by
  obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 h
  split_ifs at e with hlt
  simp only [Option.some.injEq] at e
  subst e
  exact hb

/-- The regroupings of the blocks turn the series of the letters of a grid into the crossing of
the two blocks. -/
theorem relabel_blockRegroup_mul_placeValue_blockGrid {s : Fin n → ℕ}
    (hs : ∀ p, s p = 1 ∨ s p = 2) (hN : ∑ p, s p = N) (a : Fin (n - 1) × Bool) :
    relabel (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockGrid s a))))
        (blockRegroup Φ N (s ∘ Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1))) *
        placeValue Φ (toWord N (blockGrid s a)) =
      strandMapSeries (blockPlace N s) (placeCrossing Φ a.1 (if a.2 then 1 else -1)) *
        blockRegroup Φ N s := by
  obtain ⟨i, b⟩ := a
  obtain ⟨pre, suf, hL, hpre, hsuf⟩ := CupTree.finRange_split i
  have hr : blockStart s (BraidGroup.right i) =
      blockStart s (BraidGroup.left i) + s (BraidGroup.left i) := blockStart_right s i
  set l := BraidGroup.left i with hldef
  set r := BraidGroup.right i with hrdef
  set sw := Equiv.swap l r
  set d := blockStart s l with hd
  have hlr : l < r := by simp [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right]
  have hAB : d + s l + s r ≤ N := by
    have := add_le_sum s r
    omega
  have hπ := toPerm_grid_apply (N := N) (d := d) (hs l) (hs r) hAB b
  rw [blockGrid_eq]
  simp only [← hldef, ← hrdef, ← hd]
  set v := (gridLetters (s l) (s r)).map fun j => (d + j, b) with hv
  set π := BraidGroup.toPerm (BraidGroup.ofWord (toWord N v))
  have hπ' : ∀ {x y x' y' : ℕ}, (∀ z : ℕ,
      (x' ≤ (if d ≤ z ∧ z < d + s r then z + s l
        else if d + s r ≤ z ∧ z < d + s l + s r then z - s r else z) ∧
      (if d ≤ z ∧ z < d + s r then z + s l
        else if d + s r ≤ z ∧ z < d + s l + s r then z - s r else z) < y') ↔ (x ≤ z ∧ z < y)) →
      (placesBetween N x y).map π.toEmbedding = placesBetween N x' y' := fun h =>
    map_placesBetween fun z => by rw [hπ z]; exact h z
  have hletters : ∀ a ∈ toWord N v, d ≤ a.1 ∧ (a.1 : ℕ) + 2 ≤ d + s l + s r := fun a ha => by
    obtain ⟨j, hj, e⟩ := List.mem_map.1 (mem_of_mem_toWord ha)
    have := add_two_le_of_mem_gridLetters hj
    have := congrArg Prod.fst e
    omega
  have outside : ∀ p, p ≠ l → p ≠ r →
      blockFactor Φ N (s ∘ sw) p = blockFactor Φ N s p := fun p h₁ h₂ => by
    rw [blockFactor, blockFactor, blockStart_comp_swap s i h₂, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hprej : ∀ p ∈ pre, blockStart s p + s p ≤ d ∧ 1 ≤ s p := fun p hp =>
    ⟨blockStart_add_le s (hpre p hp), by rcases hs p with h | h <;> omega⟩
  have hsufj : ∀ p ∈ suf, d + s l + s r ≤ blockStart s p ∧ 1 ≤ s p := fun p hp =>
    ⟨by have := blockStart_add_le s (hsuf p hp); omega, by rcases hs p with h | h <;> omega⟩
  have fixed : ∀ p, p ∈ pre ∨ p ∈ suf → relabel π (blockFactor Φ N s p) = blockFactor Φ N s p := by
    intro p hp
    have hcase : blockStart s p + s p ≤ d ∧ 1 ≤ s p ∨
        d + s l + s r ≤ blockStart s p ∧ 1 ≤ s p := hp.imp (hprej p) (hsufj p)
    rw [blockFactor, relabel_assoc, hπ' fun z => ?_, hπ' fun z => ?_, hπ' fun z => ?_]
    all_goals split_ifs <;> omega
  have hl' : relabel π (blockFactor Φ N (s ∘ sw) l) = assoc (placesBetween N 0 d)
      (placesBetween N (d + s l) (d + s l + 1))
      (placesBetween N (d + s l + 1) (d + s l + s r)) Φ := by
    rw [blockFactor, blockStart_comp_swap s i hlr.ne, Function.comp_apply,
      Equiv.swap_apply_left, ← hd, relabel_assoc, hπ' fun z => ?_, hπ' fun z => ?_,
      hπ' fun z => ?_]
    all_goals
      have := hs r
      split_ifs <;> omega
  have hr' : relabel π (blockFactor Φ N (s ∘ sw) r) = assoc
      (placesBetween N 0 d ∪ placesBetween N (d + s l) (d + s l + s r))
      (placesBetween N d (d + 1)) (placesBetween N (d + 1) (d + s l)) Φ := by
    have e : blockStart (s ∘ sw) r = d + s r := by
      rw [hrdef, blockStart_right, blockStart_comp_swap s i hlr.ne, ← hldef, Function.comp_apply,
        Equiv.swap_apply_left]
    rw [blockFactor, e, Function.comp_apply, Equiv.swap_apply_right, relabel_assoc,
      ← placesBetween_union (N := N) (Nat.zero_le d) (Nat.le_add_right d (s r)), Finset.map_union,
      hπ' (x := 0) (y := d) (x' := 0) (y' := d) fun z => ?_,
      hπ' (x := d) (y := d + s r) (x' := d + s l) (y' := d + s l + s r) fun z => ?_,
      hπ' (x := d + s r) (x' := d) (y' := d + 1) fun z => ?_,
      hπ' (x' := d + 1) (y' := d + s l) fun z => ?_]
    all_goals
      have := hs l
      split_ifs <;> omega
  have hK : strandMapSeries (blockPlace N s) (placeCrossing Φ i (if b then 1 else -1)) =
      blockCrossing (placesBetween N 0 d) (placesBetween N (d + s l) (d + s l + s r))
        (placesBetween N d (d + s l)) (if b then 1 else -1) Φ := by
    have hne : Disjoint ({r} : Finset (Fin n)) {l} := by simp [hlr.ne']
    simp only [placeCrossing, ← hldef, ← hrdef, blockCrossing, map_mul, strandMapSeries_assoc,
      strandMapSeries_halfBraid _ hne, preimage_blockPlace_singleton,
      preimage_blockPlace_Iio hN, hr, ← hd]
  have commSuf : Commute (placeValue Φ (toWord N v)) (suf.map (blockFactor Φ N s)).prod := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hp₁, hp₂⟩ := hsufj p hp
    refine commute_placeValue _ fun a ha => ⟨?_, fun c => ?_⟩
    · obtain ⟨ha₁, ha₂⟩ := hletters a ha
      rw [blockFactor, relabel_assoc, map_swap_placesBetween (by omega),
        map_swap_placesBetween (by omega), map_swap_placesBetween (by omega)]
    · obtain ⟨ha₁, ha₂⟩ := hletters a ha
      have sub : ∀ {x y}, y ≤ blockStart s p →
          placesBetween N x y ⊆ placesBetween N 0 (blockStart s p) := fun h z hz => by
        simp only [mem_placesBetween] at hz ⊢
        omega
      rw [placeCrossing_eq, blockFactor]
      exact commute_assoc_of_mem
        (mul_mem (mul_mem (assoc_mem_seriesInside (sub (by omega)) (sub (by omega))
          (sub (by omega))) (halfBraid_mem_seriesInside (sub (by omega)) (sub (by omega)) c))
          (assoc_mem_seriesInside (sub (by omega)) (sub (by omega)) (sub (by omega))))
        (.inl subset_rfl) (disjoint_placesBetween (by omega)) (disjoint_placesBetween (by omega))
        (disjoint_placesBetween (by omega))
  have hmem : ∀ p ∈ pre, blockFactor Φ N s p ∈ seriesInside (R := R) (placesBetween N 0 d) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := hprej p hp
    refine assoc_mem_seriesInside ?_ ?_ ?_ <;> intro z hz <;>
      simp only [mem_placesBetween] at hz ⊢ <;> omega
  have commPre : Commute (blockCrossing (placesBetween N 0 d)
      (placesBetween N (d + s l) (d + s l + s r)) (placesBetween N d (d + s l))
      (if b then 1 else -1) Φ) (pre.map (blockFactor Φ N s)).prod := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact (commute_blockCrossing_of_mem (hmem p hp) subset_rfl
      (disjoint_placesBetween (by omega)) (disjoint_placesBetween (by omega))
      (disjoint_placesBetween (by omega)) _).symm
  have hgrid := assoc_mul_placeValue_grid hΦ (d := d) (hs l) (hs r) hAB b
  simp only [blockRegroup, hL, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    map_mul, map_list_prod, List.map_map, hl', hr', hK]
  rw [List.map_congr_left (l := pre) (g := blockFactor Φ N s) fun p hp => by
      rw [Function.comp_apply, outside p (hpre p hp).ne ((hpre p hp).trans hlr).ne,
        fixed p (.inl hp)],
    List.map_congr_left (l := suf) (g := blockFactor Φ N s) fun p hp => by
      rw [Function.comp_apply, outside p (hlr.trans (hsuf p hp)).ne' (hsuf p hp).ne',
        fixed p (.inr hp)]]
  have hfac : blockFactor Φ N s l * blockFactor Φ N s r =
      assoc (placesBetween N 0 d) (placesBetween N d (d + 1))
          (placesBetween N (d + 1) (d + s l)) Φ *
        assoc (placesBetween N 0 (d + s l)) (placesBetween N (d + s l) (d + s l + 1))
          (placesBetween N (d + s l + 1) (d + s l + s r)) Φ := by
    rw [blockFactor, blockFactor, hr, ← hd]
  calc _ = (pre.map (blockFactor Φ N s)).prod * (assoc (placesBetween N 0 d)
        (placesBetween N (d + s l) (d + s l + 1))
        (placesBetween N (d + s l + 1) (d + s l + s r)) Φ *
      assoc (placesBetween N 0 d ∪ placesBetween N (d + s l) (d + s l + s r))
        (placesBetween N d (d + 1)) (placesBetween N (d + 1) (d + s l)) Φ *
          ((suf.map (blockFactor Φ N s)).prod * placeValue Φ (toWord N v))) := by
        simp only [mul_assoc]
    _ = (pre.map (blockFactor Φ N s)).prod * (blockCrossing (placesBetween N 0 d)
          (placesBetween N (d + s l) (d + s l + s r)) (placesBetween N d (d + s l))
          (if b then 1 else -1) Φ * (blockFactor Φ N s l * blockFactor Φ N s r) *
            (suf.map (blockFactor Φ N s)).prod) := by
        rw [← commSuf.eq, hfac, ← mul_assoc _ (placeValue Φ _), hgrid]
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← commPre.eq]
        simp only [mul_assoc]

omit hΦ [Algebra ℚ R] in
/-- The grid carries the blocks to the exchanged ones. -/
theorem blockPlace_toPerm_blockGrid {s : Fin n → ℕ} (hs : ∀ p, s p = 1 ∨ s p = 2)
    (hN : ∑ p, s p = N) (a : Fin (n - 1) × Bool) (y : Fin N) :
    blockPlace N s (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockGrid s a))) y) =
      (blockPlace N (s ∘ Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) y).map
        (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) := by
  obtain ⟨i, b⟩ := a
  set π := BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockGrid s (i, b)))) with hπdef
  set l := BraidGroup.left i with hldef
  set r := BraidGroup.right i with hrdef
  set sw := Equiv.swap l r
  obtain ⟨p, hp⟩ := exists_block (s ∘ sw)
    (show (y : ℕ) < ∑ q, (s ∘ sw) q by rw [sum_comp_swap s i, hN]; exact y.isLt)
  rw [blockPlace_eq_some.2 hp, Option.map_some]
  have hlr : l < r := by simp [hldef, hrdef, Fin.lt_def, BraidGroup.left, BraidGroup.right]
  have hr : blockStart s r = blockStart s l + s l := blockStart_right s i
  have hN' := (add_le_sum s r).trans hN.le
  have hy : (π y : ℕ) = if blockStart s l ≤ y ∧ (y : ℕ) < blockStart s l + s r then (y : ℕ) + s l
      else if blockStart s l + s r ≤ y ∧ (y : ℕ) < blockStart s l + s l + s r then (y : ℕ) - s r
        else (y : ℕ) := by
    rw [hπdef, blockGrid_eq]
    exact toPerm_grid_apply (d := blockStart s l) (hs l) (hs r) (by omega) b y
  have hr' : blockStart (s ∘ sw) r = blockStart s l + s r := by
    rw [hrdef, blockStart_right, blockStart_comp_swap s i hlr.ne, ← hldef, Function.comp_apply,
      Equiv.swap_apply_left]
  suffices h : blockStart s (sw p) ≤ π y ∧ (π y : ℕ) < blockStart s (sw p) + s (sw p) by
    exact blockPlace_eq_some.2 h
  by_cases hpl : p = l
  · subst hpl
    rw [blockStart_comp_swap s i hlr.ne, Function.comp_apply, Equiv.swap_apply_left] at hp
    rw [Equiv.swap_apply_left, hr, hy]
    split_ifs
    omega
  by_cases hpr : p = r
  · rw [hpr] at hp ⊢
    rw [hr', Function.comp_apply, Equiv.swap_apply_right] at hp
    rw [Equiv.swap_apply_right, hy]
    split_ifs <;> omega
  · rw [blockStart_comp_swap s i hpr, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hpl hpr] at hp
    rw [Equiv.swap_apply_of_ne_of_ne hpl hpr, hy]
    rcases lt_or_gt_of_ne hpl with h | h
    · have := blockStart_add_le s h
      split_ifs <;> omega
    · have h' : r < p := by
        simp only [hldef, hrdef, Fin.lt_def, Fin.ext_iff, BraidGroup.left, BraidGroup.right] at *
        omega
      have := blockStart_add_le s h'
      split_ifs <;> omega

omit hΦ [Algebra ℚ R] in
/-- A renaming that carries blocks to blocks commutes with putting blocks for strands. -/
theorem relabel_strandMapSeries_of_map {M m : ℕ} {f f' : Fin M → Option (Fin m)}
    {πc : Equiv.Perm (Fin M)} {π : Equiv.Perm (Fin m)} (h : ∀ y, f (πc y) = (f' y).map π)
    (x : gradedCompletion (degree R m)) :
    relabel πc (strandMapSeries f' x) = strandMapSeries f (relabel π x) := by
  rw [relabel, relabel, strandMapSeries_strandMapSeries, strandMapSeries_strandMapSeries]
  refine congrArg (fun g => strandMapSeries g x) (funext fun c => ?_)
  obtain ⟨y, rfl⟩ := πc.surjective c
  rw [h, Option.bind_some, Equiv.symm_apply_apply]
  cases f' y <;> simp

omit hΦ [Algebra ℚ R] in
/-- A block cable carries the blocks along the permutation of the braid. -/
theorem blockPlace_toPerm_blockLetters :
    ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p = 1 ∨ s p = 2) → ∑ p, s p = N → ∀ y : Fin N,
      blockPlace N s (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s))) y) =
        (blockPlace N (s ∘ BraidGroup.toPerm (BraidGroup.ofWord w)) y).map
          (BraidGroup.toPerm (BraidGroup.ofWord w))
  | [], s, _, _, y => by simp [blockLetters_nil, toWord]
  | a :: w, s, hs, hN, y => by
    rw [blockLetters_cons, toWord, List.filterMap_append, BraidGroup.ofWord_append, map_mul,
      Equiv.Perm.mul_apply, BraidGroup.toPerm_ofWord_cons, Equiv.Perm.coe_mul,
      ← Function.comp_assoc]
    erw [blockPlace_toPerm_blockGrid hs hN a,
      blockPlace_toPerm_blockLetters w _ (fun p => hs _) ((sum_comp_swap s a.1).trans hN)]
    rw [Option.map_map]
    rfl

/-- **The series of a block cable.** Between the regroupings of its blocks below and above, it is
the series of the braid with every strand replaced by its block. -/
theorem relabel_blockRegroup_mul_placeValue :
    ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p = 1 ∨ s p = 2) → ∑ p, s p = N →
      relabel (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s))))
          (blockRegroup Φ N (s ∘ BraidGroup.toPerm (BraidGroup.ofWord w))) *
          placeValue Φ (toWord N (blockLetters w s)) =
        strandMapSeries (blockPlace N s) (placeValue Φ w) * blockRegroup Φ N s
  | [], s, _, _ => by
    simp [placeValue, blockLetters_nil, toWord]
  | a :: w, s, hs, hN => by
    have hs' : ∀ p, (s ∘ Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) p = 1 ∨
        (s ∘ Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) p = 2 := fun p => hs _
    have ih := relabel_blockRegroup_mul_placeValue w _ hs' ((sum_comp_swap s a.1).trans hN)
    rw [blockLetters_cons, toWord, List.filterMap_append, placeValue_append,
      BraidGroup.ofWord_append, map_mul, ← relabel_relabel, ← mul_assoc, ← map_mul,
      BraidGroup.toPerm_ofWord_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    erw [ih]
    rw [map_mul, mul_assoc]
    erw [relabel_blockRegroup_mul_placeValue_blockGrid hΦ hs hN a,
      relabel_strandMapSeries_of_map fun y => blockPlace_toPerm_blockGrid hs hN a y]
    rw [← mul_assoc, ← map_mul]
    rfl

end Canon.FiniteType.StrandBlocks

end
