/-
The pieces at the arcs of compatible coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure

/-!
# The piece at an arc

When at most one type of square or octagon occurs in a tetrahedron, the pieces with an arc at a
corner of a face are numbered bijectively by the arcs there.

## Main results

* `TetrahedralGluing.IsCompatible.exists_isPieceArc`: every arc lies on a piece.
* `TetrahedralGluing.IsCompatible.isPieceArc_inj`: only on one.
-/

namespace NormalSurface

variable {τ : Type}

/-- A piece with an arc is a triangle of that corner, or a square or octagon. -/
theorem eq_or_isMiddleType_of_arcNumber {k : Fin 10} {a b : Fin 4} (h : arcNumber k a b = 1) :
    k.val = b.val ∨ IsMiddleType k := by
  revert k a b
  unfold IsMiddleType
  decide

/-- An arc cuts off a corner of its face. -/
theorem ne_of_arcNumber {k : Fin 10} {a b : Fin 4} (h : arcNumber k a b = 1) : a ≠ b := by
  rintro rfl
  simp [arcNumber] at h

/-- The triangle of a corner has one arc there in each face at it. -/
theorem arcNumber_corner {a b : Fin 4} (hab : a ≠ b) :
    arcNumber (b.castLE (by norm_num)) a b = 1 := by
  revert a b
  decide

/-- The numbers of the arcs are below the arc number, in one type. -/
theorem add_le_arcSum {x : τ × Fin 10 → ℕ} {t : τ} {a b : Fin 4} {k : Fin 10}
    (hk : IsMiddleType k) (h : arcNumber k a b = 1) :
    x (t, b.castLE (by norm_num)) + x (t, k) ≤ TetrahedralGluing.arcSum x (t, a) b := by
  have hne : b.castLE (by norm_num) ≠ k := fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    unfold IsMiddleType at hk
    omega
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset
    (f := fun k => arcNumber k a b * x (t, k)) (Finset.subset_univ {b.castLE (by norm_num), k}))
  rw [Finset.sum_pair hne, arcNumber_corner (ne_of_arcNumber h), h, one_mul, one_mul]

/-- The number of an arc of a piece is below the arc number. -/
theorem IsPieceArc.lt_arcSum {x : τ × Fin 10 → ℕ} {p : τ × Fin 10 × ℕ} {a b : Fin 4} {i : ℕ}
    (h : IsPieceArc x p a b i) : i < TetrahedralGluing.arcSum x (p.1, a) b := by
  obtain ⟨hj, hk, rfl⟩ := h
  rcases eq_or_isMiddleType_of_arcNumber hk with he | hm
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => arcNumber k a b * x (p.1, k))
      (fun k _ => Nat.zero_le _) (Finset.mem_univ p.2.1))
    simp only [pieceLayer, if_pos he, hk, one_mul]
    exact hj
  · refine lt_of_lt_of_le ?_ (add_le_arcSum hm hk)
    have hne : p.2.1.val ≠ b.val := by
      unfold IsMiddleType at hm
      omega
    simp only [pieceLayer, if_neg hne]
    split_ifs <;> omega

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Smaller coordinates are compatible too. -/
theorem IsCompatible.mono {y : τ × Fin 10 → ℕ} (hx : IsCompatible x) (hle : y ≤ x) :
    IsCompatible y := fun t k l hk hl hne =>
  (hx t k l hk hl hne).imp (fun h : x (t, k) = 0 => Nat.le_zero.1 ((hle (t, k)).trans h.le))
    fun h : x (t, l) = 0 => Nat.le_zero.1 ((hle (t, l)).trans h.le)

/-- A piece is told by an arc of it. -/
theorem IsCompatible.isPieceArc_inj (hx : IsCompatible x) {p q : τ × Fin 10 × ℕ} {a b : Fin 4}
    {i : ℕ} (hp : IsPieceArc x p a b i) (hq : IsPieceArc x q a b i) (ht : p.1 = q.1) : p = q := by
  obtain ⟨t, k, j⟩ := p
  obtain ⟨_, l, m⟩ := q
  obtain rfl := ht
  obtain ⟨hj, hk, hi⟩ := hp
  obtain ⟨hm, hl, rfl⟩ := hq
  simp only [pieceLayer] at hi
  dsimp only at hi hj hk hm hl
  rcases eq_or_isMiddleType_of_arcNumber hk with hkb | hkm <;>
    rcases eq_or_isMiddleType_of_arcNumber hl with hlb | hlm
  · obtain rfl : k = l := Fin.ext (hkb.trans hlb.symm)
    rw [if_pos hkb, if_pos hkb] at hi
    rw [hi]
  · have hb : (⟨b.val, by omega⟩ : Fin 10) = k := Fin.ext hkb.symm
    unfold IsMiddleType at hlm
    rw [if_pos hkb, if_neg (by omega)] at hi
    change x (t, k) > j at hj
    simp only [Fin.castLE, hb] at hi
    split_ifs at hi <;> omega
  · have hb : (⟨b.val, by omega⟩ : Fin 10) = l := Fin.ext hlb.symm
    unfold IsMiddleType at hkm
    rw [if_pos hlb, if_neg (by omega)] at hi
    simp only [Fin.castLE, hb] at hi
    split_ifs at hi <;> omega
  · obtain rfl : k = l := by
      by_contra hne
      rcases hx t k l hkm hlm hne with h | h <;> omega
    have hne : k.val ≠ b.val := by
      unfold IsMiddleType at hkm
      omega
    simp only [if_neg hne] at hi
    split_ifs at hi <;> exact congrArg (fun j => (t, k, j)) (by omega : j = m)

/-- Every arc is on a piece. -/
theorem IsCompatible.exists_isPieceArc (hx : IsCompatible x) {t : τ} {a b : Fin 4} {i : ℕ}
    (hi : i < arcSum x (t, a) b) : ∃ p : τ × Fin 10 × ℕ, p.1 = t ∧ IsPieceArc x p a b i := by
  classical
  have hab : a ≠ b := by
    rintro rfl
    simp [arcSum, arcNumber] at hi
  by_cases hib : i < x (t, b.castLE (by norm_num))
  · exact ⟨(t, b.castLE (by norm_num), i), rfl, hib, arcNumber_corner hab,
      by simp [pieceLayer]⟩
  obtain ⟨k, hk, hkx⟩ : ∃ k, k ≠ b.castLE (by norm_num) ∧ arcNumber k a b * x (t, k) ≠ 0 := by
    by_contra! hno
    rw [arcSum, Finset.sum_eq_single (b.castLE (by norm_num)) (fun k _ hk => hno k hk) (by simp)]
      at hi
    rw [arcNumber_corner hab, one_mul] at hi
    exact hib hi
  have hk1 : arcNumber k a b = 1 :=
    le_antisymm (arcNumber_le_one _ _ _) (Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hkx))
  have hm : IsMiddleType k :=
    (eq_or_isMiddleType_of_arcNumber hk1).resolve_left fun e => hk (Fin.ext e)
  have hsum : arcSum x (t, a) b = x (t, b.castLE (by norm_num)) + x (t, k) := by
    rw [arcSum, ← Finset.sum_subset (Finset.subset_univ {b.castLE (by norm_num), k})]
    · rw [Finset.sum_pair hk.symm, arcNumber_corner hab, hk1, one_mul, one_mul]
    · intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      by_contra hne
      have hl1 : arcNumber l a b = 1 :=
        le_antisymm (arcNumber_le_one _ _ _) (Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hne))
      have hlm : IsMiddleType l :=
        (eq_or_isMiddleType_of_arcNumber hl1).resolve_left fun e => hl.1 (Fin.ext e)
      rcases hx t k l hm hlm (Ne.symm hl.2) with h | h
      · exact hkx (by rw [h, mul_zero])
      · exact hne (by rw [h, mul_zero])
  have hne : k.val ≠ b.val := fun e => hk (Fin.ext e)
  have hib' : i - x (t, b.castLE (by norm_num)) < x (t, k) := by omega
  by_cases hrev : k.val < 7 ∧ ¬(b.val = 0 ∨ b.val = k.val - 3)
  · refine ⟨(t, k, x (t, k) - 1 - (i - x (t, b.castLE (by norm_num)))), rfl, ?_, hk1, ?_⟩
    · show x (t, k) - 1 - (i - x (t, b.castLE (by norm_num))) < x (t, k)
      omega
    · simp only [pieceLayer, if_neg hne, if_pos hrev]
      omega
  · refine ⟨(t, k, i - x (t, b.castLE (by norm_num))), rfl, hib', hk1, ?_⟩
    simp only [pieceLayer, if_neg hne, if_neg hrev]
    omega

end TetrahedralGluing
