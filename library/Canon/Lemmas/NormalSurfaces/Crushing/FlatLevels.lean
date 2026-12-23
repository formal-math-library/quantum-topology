/-
The levels of the flat position on glued faces and their separation.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Levels

/-!
# Flat levels on faces

For coordinates without octagon and with one type of square in a tetrahedron the number of
intervals on an edge is one more than the triangles at its two ends and the squares that separate
them.  On the face `a` a square level is, up to a constant and a sign, the level of the corner
paired with `a`, and the corner levels of glued faces agree.  The levels at which discs lie are
separated by margins.

## Main results

* `NormalSurfaces.IsFlatCoordinates`: the hypotheses on the coordinates.
* `NormalSurfaces.cornerLevel_glued`, `NormalSurfaces.squareLevel_face`: the levels on faces.
* `NormalSurfaces.cornerLevel_add_cornerLevel_ge`, `NormalSurfaces.squareLevel_le`,
  `NormalSurfaces.le_squareLevel`: the margins.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type}

/-- Solutions of the matching equations without octagon and with one type of square at most in
each tetrahedron. -/
structure IsFlatCoordinates (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) : Prop where
  /-- Glued faces have the same arcs. -/
  matching : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)
  /-- One type of square at most occurs in a tetrahedron. -/
  compatible : IsCompatible x
  /-- No octagon occurs. -/
  octagon : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0

variable {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The number of triangles at a corner. -/
abbrev triangles (x : τ × Fin 10 → ℕ) (t : τ) (a : Fin 4) : ℕ := x (t, a.castLE (by norm_num))

/-- The number of squares of a type. -/
abbrev squares (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 3) : ℕ := x (t, ⟨k.val + 4, by omega⟩)

/-- Squares of two types do not occur in one tetrahedron. -/
theorem IsFlatCoordinates.squares_eq_zero (hx : IsFlatCoordinates g x) {k l : Fin 3}
    (hk : squares x t k ≠ 0) (hl : l ≠ k) : squares x t l = 0 :=
  (hx.compatible t ⟨k.val + 4, by omega⟩ ⟨l.val + 4, by omega⟩ (Nat.le_add_left 4 _)
    (Nat.le_add_left 4 _) fun e =>
        hl (Fin.ext (by simpa using (Fin.ext_iff.1 e).symm))).resolve_left
      hk

/-- The arcs at a corner of a face: the triangles there and the squares that pair the two. -/
theorem IsFlatCoordinates.arcSum_eq (hx : IsFlatCoordinates g x) {a b : Fin 4} (hab : a ≠ b) :
    arcSum x (t, a) b = triangles x t b +
      ∑ k : Fin 3, if squareMate k a = b then squares x t k else 0 := by
  have key : ∀ a b : Fin 4, a ≠ b → (∀ i : Fin 4, arcNumber (i.castLE (by norm_num)) a b =
      if i = b then 1 else 0) ∧
        ∀ k : Fin 3, arcNumber ⟨k.val + 4, by omega⟩ a b = if squareMate k a = b then 1 else 0 := by
    decide
  obtain ⟨hi, hk⟩ := key a b hab
  have h7 := hx.octagon t 7 (by decide)
  have h8 := hx.octagon t 8 (by decide)
  have h9 := hx.octagon t 9 (by decide)
  have e : ∀ f : Fin 10 → ℕ, ∑ k, f k = (∑ i : Fin 4, f (i.castLE (by norm_num))) +
      (∑ k : Fin 3, f ⟨k.val + 4, by omega⟩) + (f 7 + f 8 + f 9) := fun f => by
    simp [Fin.sum_univ_succ]
    ring!
  rw [arcSum, e, h7, h8, h9]
  simp only [hi, hk, mul_zero, add_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The intervals on an edge. -/
theorem IsFlatCoordinates.edgeGaps_eq (hx : IsFlatCoordinates g x) {a b : Fin 4} (hab : a ≠ b) :
    edgeGaps x t a b = triangles x t a + triangles x t b + 1 +
      ∑ k : Fin 3, if IsNearSide k a ↔ IsNearSide k b then 0 else squares x t k := by
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  rw [edgeGaps, dif_neg hab, edgeCount_eq x ⟨(t, a, b), hab⟩ hca hcb, hx.arcSum_eq hca,
    hx.arcSum_eq hcb]
  have key : ∀ (k : Fin 3) (a b c : Fin 4), a ≠ b → c ≠ a → c ≠ b →
      (squareMate k c = a ∨ squareMate k c = b ↔ ¬(IsNearSide k a ↔ IsNearSide k b)) := by decide
  have : ∀ k : Fin 3, ((if squareMate k c = a then squares x t k else 0) +
      if squareMate k c = b then squares x t k else 0) =
        if IsNearSide k a ↔ IsNearSide k b then 0 else squares x t k := fun k => by
    have h := key k a b c hab hca hcb
    by_cases h1 : squareMate k c = a
    · rw [if_pos h1, if_neg (h1 ▸ hab), if_neg (h.1 (Or.inl h1)), add_zero]
    · by_cases h2 : squareMate k c = b
      · rw [if_neg h1, if_pos h2, if_neg (h.1 (Or.inr h2)), zero_add]
      · rw [if_neg h1, if_neg h2, if_pos (not_not.1 fun hn => (h.2 hn).elim h1 h2)]
  rw [Fintype.sum_congr _ _ (fun k => (this k).symm), Finset.sum_add_distrib]
  ring

/-- An edge has an interval. -/
theorem edgeGaps_self (a : Fin 4) : edgeGaps x t a a = 0 := by simp [edgeGaps]

/-- The intervals on glued edges are as many. -/
theorem IsFlatCoordinates.edgeGaps_glued (hx : IsFlatCoordinates g x) {a b c : Fin 4}
    (hb : b ≠ a) (hc : c ≠ a) :
    edgeGaps x (g.partner (t, a)).1 (g.vertexMap (t, a) b) (g.vertexMap (t, a) c) =
      edgeGaps x t b c := by
  rcases eq_or_ne b c with rfl | hbc
  · rw [edgeGaps_self, edgeGaps_self]
  · have hσ := (g.vertexMap (t, a)).injective.ne hbc
    rw [edgeGaps, edgeGaps, dif_neg hσ, dif_neg hbc,
      ← edgeCount_eq_of_pairGlued g hx.matching (o := ⟨(t, b, c), hbc⟩) ⟨a, hb.symm, hc.symm, rfl⟩]

/-- On glued faces the corner levels agree. -/
theorem IsFlatCoordinates.cornerLevel_glued (hx : IsFlatCoordinates g x) {a b : Fin 4}
    (hb : b ≠ a) {y y' : Fin 4 → ℝ} (hy : y a = 0)
    (hy' : ∀ c, y' (g.vertexMap (t, a) c) = y c) :
    cornerLevel x (g.partner (t, a)).1 (g.vertexMap (t, a) b) y' = cornerLevel x t b y := by
  rw [cornerLevel, cornerLevel, ← Equiv.sum_comp (g.vertexMap (t, a))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c a with rfl | hc
  · rw [hy', hy, zero_mul, zero_mul]
  · rw [hy', hx.edgeGaps_glued hb hc]

/-- The paired corners of a square lie on one side. -/
theorem isNearSide_squareMate : ∀ (k : Fin 3) (a : Fin 4),
    IsNearSide k (squareMate k a) ↔ IsNearSide k a := by decide

/-- On a face a square level is the level of the paired corner, shifted, with a sign. -/
theorem IsFlatCoordinates.squareLevel_face (hx : IsFlatCoordinates g x) {k : Fin 3} {a : Fin 4}
    (hk : ∀ l, l ≠ k → squares x t l = 0) {y : Fin 4 → ℝ} (hy : y a = 0) (hsum : ∑ i, y i = 1) :
    squareLevel x t k y =
      if IsNearSide k a then cornerLevel x t (squareMate k a) y - triangles x t (squareMate k a)
      else triangles x t (squareMate k a) + squares x t k + 1 -
        cornerLevel x t (squareMate k a) y := by
  set b := squareMate k a
  have hne : ∀ c, c ≠ a → c ≠ b → edgeGaps x t b c = triangles x t b + triangles x t c + 1 +
      squares x t k := by
    intro c hca hcb
    rw [hx.edgeGaps_eq hcb.symm, Finset.sum_eq_single k (fun l _ hl => by simp [hk l hl])
      (fun h => absurd (Finset.mem_univ k) h), if_neg]
    exact (by decide : ∀ (k : Fin 3) (a c : Fin 4), c ≠ a → c ≠ squareMate k a →
      ¬(IsNearSide k (squareMate k a) ↔ IsNearSide k c)) k a c hca hcb
  have hterm : ∀ c, y c * (if IsNearSide k c then -(triangles x t c : ℝ)
      else triangles x t c + squares x t k + 1) =
        if IsNearSide k a then y c * edgeGaps x t b c - triangles x t b * y c
        else (triangles x t b + squares x t k + 1) * y c - y c * edgeGaps x t b c := by
    intro c
    rcases eq_or_ne c a with rfl | hca
    · simp [hy]
    rcases eq_or_ne c b with rfl | hcb
    · rw [edgeGaps_self]
      simp only [b, isNearSide_squareMate]
      split_ifs <;> push_cast <;> ring
    · rw [hne c hca hcb]
      have hiff : IsNearSide k c ↔ ¬IsNearSide k a :=
        (by decide : ∀ (k : Fin 3) (a c : Fin 4), c ≠ a → c ≠ squareMate k a →
          (IsNearSide k c ↔ ¬IsNearSide k a)) k a c hca hcb
      by_cases h : IsNearSide k a
      · rw [if_neg (fun h' => hiff.1 h' h), if_pos h]; push_cast; ring
      · rw [if_pos (hiff.2 h), if_neg h]; push_cast; ring
  rw [squareLevel, Finset.sum_congr rfl fun c _ => hterm c]
  by_cases h : IsNearSide k a
  · simp only [if_pos h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]; rfl
  · simp only [if_neg h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]; rfl

/-- A weighted mean is at least a bound on its terms. -/
theorem le_sum_mul {c : ℝ} {y v : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (hsum : ∑ i, y i = 1)
    (hv : ∀ i, c ≤ v i) : c ≤ ∑ i, y i * v i := by
  calc c = ∑ i, y i * c := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hy i)

/-- The levels of two corners of one tetrahedron are not both small. -/
theorem IsFlatCoordinates.cornerLevel_add_cornerLevel_ge (hx : IsFlatCoordinates g x) {a b : Fin 4}
    (hab : a ≠ b) (y : stdSimplex ℝ (Fin 4)) :
    (triangles x t a + triangles x t b + 1 : ℝ) ≤
      cornerLevel x t a y + cornerLevel x t b y := by
  rw [cornerLevel, cornerLevel, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  refine le_sum_mul (coord_nonneg y) (coord_sum y) fun c => ?_
  have h : triangles x t a + triangles x t b + 1 ≤ edgeGaps x t a c + edgeGaps x t b c := by
    rcases eq_or_ne c a with rfl | hca
    · rw [hx.edgeGaps_eq hab.symm]; omega
    rcases eq_or_ne c b with rfl | hcb
    · rw [hx.edgeGaps_eq hab]; omega
    · rw [hx.edgeGaps_eq hca.symm, hx.edgeGaps_eq hcb.symm]; omega
  exact_mod_cast h

/-- A square level is small near a corner on the side of the corner `0`. -/
theorem IsFlatCoordinates.squareLevel_le (hx : IsFlatCoordinates g x) {k : Fin 3} {b : Fin 4}
    (hb : IsNearSide k b) (y : stdSimplex ℝ (Fin 4)) :
    squareLevel x t k y ≤ cornerLevel x t b y - triangles x t b := by
  rw [le_sub_iff_add_le, ← sub_nonneg, add_comm, ← sub_sub, squareLevel, cornerLevel]
  rw [show ((triangles x t b : ℕ) : ℝ) = ∑ c, (y : Fin 4 → ℝ) c * triangles x t b by
    rw [← Finset.sum_mul, coord_sum, one_mul], ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine Finset.sum_nonneg fun c _ => mul_nonneg (coord_nonneg y c) ?_
  by_cases hc : IsNearSide k c
  · rw [if_pos hc]
    rcases eq_or_ne b c with rfl | hbc
    · rw [edgeGaps_self]; simp
    · rw [hx.edgeGaps_eq hbc, sub_nonneg]
      exact (neg_nonpos.2 (Nat.cast_nonneg _)).trans
        (sub_nonneg.2 (Nat.cast_le.2 (by omega)))
  · rw [if_neg hc, hx.edgeGaps_eq (fun h => hc (h ▸ hb) : b ≠ c)]
    have : squares x t k ≤
        ∑ l : Fin 3, if IsNearSide l b ↔ IsNearSide l c then 0 else squares x t l := by
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ k))
      rw [if_neg fun h => hc (h.1 hb)]
    have h' := (Nat.cast_le (α := ℝ)).2 this
    push_cast at h' ⊢
    linarith

/-- A square level is large near a corner on the other side. -/
theorem IsFlatCoordinates.le_squareLevel (hx : IsFlatCoordinates g x) {k : Fin 3} {b : Fin 4}
    (hb : ¬IsNearSide k b) (y : stdSimplex ℝ (Fin 4)) :
    (triangles x t b + squares x t k + 1 : ℝ) - cornerLevel x t b y ≤ squareLevel x t k y := by
  rw [sub_le_iff_le_add, squareLevel, cornerLevel, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  refine le_sum_mul (coord_nonneg y) (coord_sum y) fun c => ?_
  by_cases hc : IsNearSide k c
  · rw [if_pos hc, hx.edgeGaps_eq (fun h => hb (h ▸ hc) : b ≠ c)]
    have : squares x t k ≤
        ∑ l : Fin 3, if IsNearSide l b ↔ IsNearSide l c then 0 else squares x t l := by
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ k))
      rw [if_neg fun h => hb (h.2 hc)]
    have h' := (Nat.cast_le (α := ℝ)).2 this
    push_cast at h' ⊢
    linarith
  · rw [if_neg hc]
    rcases eq_or_ne b c with rfl | hbc
    · rw [edgeGaps_self]; simp
    · rw [hx.edgeGaps_eq hbc]; push_cast
      have : (0 : ℝ) ≤ ((∑ l : Fin 3,
          if IsNearSide l b ↔ IsNearSide l c then 0 else squares x t l : ℕ) : ℝ) :=
              Nat.cast_nonneg _
      push_cast at this
      linarith

end NormalSurfaces
