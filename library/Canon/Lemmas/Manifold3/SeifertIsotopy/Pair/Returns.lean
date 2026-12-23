/-
A cut line with commutative quotient makes no return.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.ZeroSum

/-!
# No returns

An arc of a cut line that returns to its level bounds a cell with it, no two points of which are
congruent. If none of these cells is free of centres and of the line, each holds a centre; the
cells on the two edges of a strip are apart, so each holds centres of one class only and the arc
crosses the slits a number of times that is not zero. So the word of the line is spelt without
cancellation, and if its quotient is commutative all the crossings have one direction.

## Main definitions

* `Manifold3.SeifertIsotopy.lineArc`, `IsLinePoint`, `NoFreeReturn`
* `Manifold3.SeifertIsotopy.IsReturnArc`

## Main results

* `Manifold3.SeifertIsotopy.CutLine.count_ne_zero_of_return`
* `Manifold3.SeifertIsotopy.CutLine.rowRises_eq`
-/

open Complex Set Filter Topology Jordan ContinuousLog
open scoped Real commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The arc `i` of a cut line moved by the period `a`. -/
def lineArc (ℓ : ℝ → ℂ) (s : ℤ → ℝ) (i : ℤ) (a : ℤ × ℤ) : Set ℂ :=
  (fun t => ℓ t + gridShift a) '' Icc (s i) (s (i + 1))

/-- A point of a translate of the line. -/
def IsLinePoint (ℓ : ℝ → ℂ) (z : ℂ) : Prop := ∃ t w, z = ℓ t + gridShift w

/-- No arc of the line returns to an edge of a strip round a cell free of centres and of the
line, with no two congruent points. -/
def NoFreeReturn (ℓ : ℝ → ℂ) : Prop :=
  ∀ r k A p q, IsStripReturn r k A p q → (∀ z ∈ A, IsLinePoint ℓ z) →
    (∀ z ∈ cell (A ∪ levelSegment k p q), ∀ w : ℤ × ℤ,
      z + gridShift w ∈ cell (A ∪ levelSegment k p q) → w = 0) →
    (∀ z ∈ inside (A ∪ levelSegment k p q), ¬ IsCentre z ∧ ¬ IsLinePoint ℓ z) →
    (∀ x ∈ Ioo p q, ¬ IsLinePoint ℓ ⟨x, k⟩) → False

/-- An arc of the line in the strip `r` that returns to the level `k`. -/
def IsReturnArc (ℓ : ℝ → ℂ) (s : ℤ → ℝ) (row : ℤ → ℤ) (r : ℤ) (k : ℝ) (A : Set ℂ) (p q : ℝ) :
    Prop :=
  IsStripReturn r k A p q ∧ ∃ i a, A = lineArc ℓ s i a ∧ r = row i + a.2

theorem gridShift_injective : Function.Injective gridShift := fun a b e => by
  refine Prod.ext ?_ ?_
  · have := congrArg Complex.re e
    simp only [gridShift_re, mul_eq_mul_left_iff, Int.cast_inj, OfNat.ofNat_ne_zero, or_false]
      at this
    exact this
  · simpa using congrArg Complex.im e

namespace CutLine

variable {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ} {N : ℕ} {v : ℤ × ℤ}
variable (h : CutLine ℓ s row N v)
include h

theorem apply_add_int (t : ℝ) (n : ℤ) : ℓ (t + n) = ℓ t + gridShift (n • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.apply_add_one, ih, add_smul, one_smul, gridShift_add, add_assoc]
  | pred n ih =>
    push_cast at ih ⊢
    have := h.apply_add_one (t + (-n - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at this
    have e : ((-(n : ℤ) - 1) • v) + v = (-(n : ℤ)) • v := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [← e, gridShift_add, ← add_assoc] at this
    exact (add_right_cancel this).symm

theorem exists_time_of_im {t : ℝ} {k : ℤ} (hk : (ℓ t).im = k) : ∃ i, t = s i := by
  obtain ⟨i, h1, h2⟩ := h.exists_mem_arc t
  rcases h1.eq_or_lt with e | hlt
  · exact ⟨i, e.symm⟩
  · obtain ⟨a, b⟩ := h.between i t ⟨hlt, h2⟩
    rw [hk] at a b
    have a' : row i < k := by exact_mod_cast a
    have b' : k < row i + 1 := by exact_mod_cast b
    omega

theorem arc_subset (i : ℤ) (a : ℤ × ℤ) : lineArc ℓ s i a ⊆
    openStrip (row i + a.2) ∪ {ℓ (s i) + gridShift a, ℓ (s (i + 1)) + gridShift a} := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with rfl | h1
  · exact Or.inr (Or.inl rfl)
  rcases ht.2.eq_or_lt with rfl | h2
  · exact Or.inr (Or.inr rfl)
  obtain ⟨x, y⟩ := h.between i t ⟨h1, h2⟩
  left
  constructor <;> simp <;> linarith

theorem arc_end_not_mem (i : ℤ) (a : ℤ × ℤ) (r : ℤ) :
    ℓ (s i) + gridShift a ∉ openStrip r := by
  obtain ⟨k, hk⟩ := h.time_mem i
  rintro ⟨x, y⟩
  simp only [add_im, gridShift_im, hk] at x y
  have x' : r < k + a.2 := by exact_mod_cast x
  have y' : k + a.2 < r + 1 := by exact_mod_cast y
  omega

omit h in
theorem isLinePoint_arc {i : ℤ} {a : ℤ × ℤ} {z : ℂ} (hz : z ∈ lineArc ℓ s i a) :
    IsLinePoint ℓ z := by
  obtain ⟨t, -, rfl⟩ := hz
  exact ⟨t, a, rfl⟩

/-- The ends of an arc are not congruent when they have one height. -/
theorem end_ne_shift {i : ℤ} (he : (ℓ (s i)).im = (ℓ (s (i + 1))).im) (w : ℤ × ℤ) :
    ℓ (s (i + 1)) ≠ ℓ (s i) + gridShift w := by
  intro e
  obtain ⟨n, hn⟩ := h.eq_add_shift _ _ _ e
  have hpos : 0 < (n : ℝ) := by linarith [h.time_lt i]
  have hle : (n : ℝ) ≤ 1 := by
    have := h.strictMono.monotone (show i + 1 ≤ i + N by have := h.pos; omega)
    rw [h.time_add] at this
    linarith
  have hn1 : n = 1 := by
    have a : 0 < n := by exact_mod_cast hpos
    have b : n ≤ 1 := by exact_mod_cast hle
    omega
  subst hn1
  push_cast at hn
  rw [← h.time_add] at hn
  have hN : i + 1 = i + (N : ℤ) := h.strictMono.injective hn
  rw [hN, h.time_add, h.apply_add_one, add_im, gridShift_im] at he
  have hv : v.2 = 0 := by simpa using he
  have := h.row_ne i
  rw [hN, h.row_add, hv, add_zero] at this
  exact this rfl

theorem arc_injOn (i : ℤ) : InjOn ℓ (Icc (s i) (s (i + 1))) := by
  intro t ht u hu e'
  obtain ⟨n, hn⟩ := h.eq_add_shift t u 0 (by simpa using e')
  have hlen : s (i + 1) ≤ s i + 1 := by
    rw [← h.time_add]
    exact h.strictMono.monotone (by have := h.pos; omega)
  have b1 : (-1 : ℝ) ≤ n ∧ (n : ℝ) ≤ 1 := ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  have b2 : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩
  have key : ℓ (s (i + 1)) = ℓ (s i) → False := fun e =>
    h.end_ne_shift (congrArg Complex.im e).symm 0 (by simpa using e)
  rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl <;> push_cast at hn
  · refine (key ?_).elim
    rw [show s (i + 1) = u by linarith [ht.1, hu.2], show s i = t by linarith [ht.1, hu.2], e']
  · linarith
  · refine (key ?_).elim
    rw [show s (i + 1) = t by linarith [ht.2, hu.1], show s i = u by linarith [ht.2, hu.1], e']

theorem isArc_lineArc (i : ℤ) (a : ℤ × ℤ) :
    IsArc (lineArc ℓ s i a) (ℓ (s i) + gridShift a) (ℓ (s (i + 1)) + gridShift a) :=
  IsArc.of_Icc (h.time_lt i) (h.continuous.add continuous_const).continuousOn
    fun _ ht _ hu e => h.arc_injOn i ht hu (add_right_cancel e)

theorem lineArc_add (i n : ℤ) (a : ℤ × ℤ) :
    lineArc ℓ s (i + n * N) a = lineArc ℓ s i (a + n • v) := by
  rw [lineArc, lineArc, h.time_add_mul, show i + n * (N : ℤ) + 1 = i + 1 + n * N by ring,
    h.time_add_mul, ← image_add_const_Icc, image_image]
  refine image_congr fun t _ => ?_
  rw [h.apply_add_int, gridShift_add]
  ring

omit h in
theorem arc_translate (i : ℤ) (a w : ℤ × ℤ) :
    (fun z => z + gridShift w) '' lineArc ℓ s i a = lineArc ℓ s i (a + w) := by
  rw [lineArc, lineArc, image_image]
  exact image_congr fun t _ => by rw [gridShift_add]; ring

theorem row_add_mul (i n : ℤ) : row (i + n * N) = row i + n * v.2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, ← add_assoc, h.row_add, ih]; ring
  | pred n ih =>
    have := h.row_add (i + ((-n : ℤ) - 1) * N)
    rw [show i + ((-n : ℤ) - 1) * N + N = i + (-n : ℤ) * N by ring, ih] at this
    linarith

/-- Two arcs of one strip are equal or disjoint. -/
theorem arc_eq_or_disjoint {i j : ℤ} {a b : ℤ × ℤ} (hr : row i + a.2 = row j + b.2) :
    lineArc ℓ s i a = lineArc ℓ s j b ∨ Disjoint (lineArc ℓ s i a) (lineArc ℓ s j b) := by
  refine or_iff_not_imp_right.2 fun hd => ?_
  obtain ⟨_, ⟨t, ht, rfl⟩, u, hu, e⟩ := not_disjoint_iff.1 hd
  have e' : ℓ u = ℓ t + gridShift (a - b) := by
    have hsub : gridShift (a - b) + gridShift b = gridShift a := by
      rw [← gridShift_add, sub_add_cancel]
    linear_combination e - hsub
  obtain ⟨n, hn⟩ := h.eq_add_shift u t _ e'
  have hab : n • v = a - b := by
    rw [hn, h.apply_add_int] at e'
    exact gridShift_injective (add_left_cancel e')
  have hj : s (i + n * N) = s i + n ∧ s (i + n * N + 1) = s (i + 1) + n :=
    ⟨h.time_add_mul i n, by rw [add_right_comm, h.time_add_mul]⟩
  have hu' : u ∈ Icc (s (i + n * N)) (s (i + n * N + 1)) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrow : row (i + n * N) = row j := by
    rw [h.row_add_mul]
    have : n * v.2 = a.2 - b.2 := by simpa using congrArg Prod.snd hab
    omega
  have hij : i + n * N = j := by
    rcases lt_trichotomy (i + n * N) j with hlt | heq | hgt
    · have h1 := h.strictMono.monotone (show i + n * N + 1 ≤ j from hlt)
      have e1 : s (i + n * N + 1) = s j := le_antisymm h1 (by linarith [hu.1, hu'.2])
      rw [← h.strictMono.injective e1] at hrow
      exact absurd hrow (h.row_ne _)
    · exact heq
    · have h1 := h.strictMono.monotone (show j + 1 ≤ i + n * N from hgt)
      have e1 : s (j + 1) = s (i + n * N) := le_antisymm h1 (by linarith [hu.2, hu'.1])
      rw [← h.strictMono.injective e1] at hrow
      exact absurd hrow.symm (h.row_ne _)
  rw [← hij, h.lineArc_add, hab, add_sub_cancel]

/-- A point of the line on an edge of a strip starts an arc in the strip. -/
theorem exists_arc_at {z : ℂ} (hz : IsLinePoint ℓ z) {r : ℤ}
    (hk : z.im = r ∨ z.im = r + 1) :
    ∃ j b y, r = row j + b.2 ∧ IsArc (lineArc ℓ s j b) z y ∧
      lineArc ℓ s j b ⊆ openStrip r ∪ {z, y} ∧ y ∉ openStrip r := by
  obtain ⟨t, w, rfl⟩ := hz
  obtain ⟨k, hk'⟩ : ∃ k : ℤ, (ℓ t).im = k := by
    simp only [add_im, gridShift_im] at hk
    rcases hk with e | e
    · exact ⟨r - w.2, by push_cast; linarith⟩
    · exact ⟨r + 1 - w.2, by push_cast; linarith⟩
  obtain ⟨m, rfl⟩ := h.exists_time_of_im hk'
  have hrow : r = row m + w.2 ∨ r = row (m - 1) + w.2 := by
    simp only [add_im, gridShift_im] at hk
    rcases h.row_succ (m - 1) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [sub_add_cancel] at e1 e2 <;> rw [e2] at hk <;> rcases hk with e | e
    · left; rw [e1]
      exact_mod_cast (show (r : ℝ) = ((row (m - 1) + 1 + w.2 : ℤ) : ℝ) by push_cast; linarith)
    · right
      exact_mod_cast (show (r : ℝ) = ((row (m - 1) + w.2 : ℤ) : ℝ) by push_cast; linarith)
    · right
      exact_mod_cast (show (r : ℝ) = ((row (m - 1) + w.2 : ℤ) : ℝ) by push_cast; linarith)
    · left; rw [e1]
      exact_mod_cast (show (r : ℝ) = ((row (m - 1) - 1 + w.2 : ℤ) : ℝ) by push_cast; linarith)
  rcases hrow with rfl | rfl
  · exact ⟨m, w, ℓ (s (m + 1)) + gridShift w, rfl, h.isArc_lineArc m w, h.arc_subset m w,
      h.arc_end_not_mem (m + 1) w _⟩
  · have h1 := h.isArc_lineArc (m - 1) w
    have h2 := h.arc_subset (m - 1) w
    rw [sub_add_cancel] at h1 h2
    exact ⟨m - 1, w, ℓ (s (m - 1)) + gridShift w, rfl, h1.symm, h2.trans (by rw [pair_comm]),
      h.arc_end_not_mem (m - 1) w _⟩

/-- An arc with both ends on one level is a return. -/
theorem exists_isReturnArc (i : ℤ) (a : ℤ × ℤ) (he : (ℓ (s i)).im = (ℓ (s (i + 1))).im) :
    ∃ p q, IsReturnArc ℓ s row (row i + a.2) ((ℓ (s i)).im + a.2) (lineArc ℓ s i a) p q := by
  set P := ℓ (s i) + gridShift a with hP
  set Q := ℓ (s (i + 1)) + gridShift a with hQ
  set k := (ℓ (s i)).im + a.2
  have hA := h.isArc_lineArc i a
  have hPe : P = ⟨P.re, k⟩ := Complex.ext rfl (by simp [P, k])
  have hQe : Q = ⟨Q.re, k⟩ := Complex.ext rfl (by simp [Q, k, he])
  have hedge : k = (row i + a.2 : ℤ) ∨ k = (row i + a.2 : ℤ) + 1 := by
    simp only [k]
    rcases h.row_succ i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [he, e]
    · exact Or.inr (by push_cast; ring)
    · exact Or.inl (by push_cast; ring)
  have hne : P.re ≠ Q.re := fun e => hA.ne (by rw [← hP, ← hQ, hPe, hQe, e])
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨P.re, Q.re, ⟨by rw [← hPe, ← hQe]; exact hA, hlt, hedge,
      by rw [← hPe, ← hQe]; exact h.arc_subset i a⟩, i, a, rfl, rfl⟩
  · exact ⟨Q.re, P.re, ⟨by rw [← hPe, ← hQe]; exact hA.symm, hgt, hedge,
      by rw [← hPe, ← hQe, pair_comm]; exact h.arc_subset i a⟩, i, a, rfl, rfl⟩

section Return

variable {r : ℤ} {k : ℝ} {A : Set ℂ} {p q : ℝ} (hA : IsReturnArc ℓ s row r k A p q)
include hA

omit h in
theorem returnArc_translate (w : ℤ × ℤ) : IsReturnArc ℓ s row (r + w.2) (k + w.2)
    ((fun z => z + gridShift w) '' A) (p + 2 * w.1) (q + 2 * w.1) := by
  obtain ⟨i, a, rfl, rfl⟩ := hA.2
  exact ⟨hA.1.translate _ _, i, a + w, arc_translate i a w, by simp [add_assoc]⟩

omit h in
theorem returnArc_isLinePoint {z : ℂ} (hz : z ∈ A) : IsLinePoint ℓ z := by
  obtain ⟨i, a, rfl, -⟩ := hA.2
  exact isLinePoint_arc hz

/-- Returns in one strip have disjoint arcs or are the same. -/
theorem returnArc_eq_or_disjoint {B : Set ℂ} {k' p' q' : ℝ}
    (hB : IsReturnArc ℓ s row r k' B p' q') :
    (A = B ∧ k = k' ∧ p = p' ∧ q = q') ∨ Disjoint A B := by
  obtain ⟨i, a, hAe, hi⟩ := hA.2
  obtain ⟨j, b, hBe, hj⟩ := hB.2
  rcases h.arc_eq_or_disjoint (hi.symm.trans hj) with e | d
  · refine Or.inl ?_
    obtain rfl : A = B := by rw [hAe, hBe, e]
    have hp := (hB.1.subset hA.1.isArc.left_mem).resolve_left (hA.1.not_mem_openStrip rfl)
    have hq := (hB.1.subset hA.1.isArc.right_mem).resolve_left (hA.1.not_mem_openStrip rfl)
    simp only [mem_insert_iff, mem_singleton_iff, Complex.ext_iff] at hp hq
    have := hA.1.lt
    have := hB.1.lt
    obtain ⟨rfl, rfl, rfl⟩ : k = k' ∧ p = p' ∧ q = q' := by
      rcases hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hq with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        first | exact ⟨a2, a1, b1⟩ | (exfalso; linarith)
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inr (hAe ▸ hBe ▸ d)

/-- The segment of a return is shorter than a period. -/
theorem returnArc_width : q < p + 2 := by
  by_contra hle
  have hB := returnArc_translate hA (1, 0)
  simp only [add_zero, Int.cast_zero, Int.cast_one, mul_one] at hB
  rcases h.returnArc_eq_or_disjoint hA hB with ⟨-, -, e, -⟩ | hd
  · linarith
  rcases (not_lt.1 hle).eq_or_lt with e | hlt
  · refine hd.le_bot ⟨hA.1.isArc.right_mem, ?_⟩
    rw [← e]
    exact hB.1.isArc.left_mem
  · have := (hA.1.cell_subset hB.1 hd (Or.inl ⟨by linarith, hlt⟩)).2.2
    linarith

/-- No two points of the cell of a return are congruent. -/
theorem returnArc_apart : ∀ z ∈ cell (A ∪ levelSegment k p q), ∀ w : ℤ × ℤ,
    z + gridShift w ∈ cell (A ∪ levelSegment k p q) → w = 0 := by
  intro z hz w hzw
  have hJ := hA.1.isJordanCurve
  have hs := cell_subset_closedStrip hJ hA.1.curve_subset_closedStrip
  obtain ⟨a1, a2⟩ := hs hz
  obtain ⟨b1, b2⟩ := hs hzw
  simp only [add_im, gridShift_im] at b1 b2
  have hw2 : w.2 = 0 := by
    by_contra hne
    have hedge : z ∉ openStrip r := fun ⟨c1, c2⟩ => by
      have x : (-1 : ℝ) < w.2 ∧ (w.2 : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have x' : -1 < w.2 ∧ w.2 < 1 := ⟨by exact_mod_cast x.1, by exact_mod_cast x.2⟩
      omega
    have hedge' : z + gridShift w ∉ openStrip r := fun ⟨c1, c2⟩ => by
      simp only [add_im, gridShift_im] at c1 c2
      have x : (-1 : ℝ) < w.2 ∧ (w.2 : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have x' : -1 < w.2 ∧ w.2 < 1 := ⟨by exact_mod_cast x.1, by exact_mod_cast x.2⟩
      omega
    have c1 := (mem_levelSegment.1 (hA.1.mem_segment_of_mem_cell hz hedge)).1
    have c2 := (mem_levelSegment.1 (hA.1.mem_segment_of_mem_cell hzw hedge')).1
    rw [add_im, c1, gridShift_im] at c2
    exact hne (by simpa using c2)
  by_contra hne
  have hw1 : w.1 ≠ 0 := fun e => hne (Prod.ext e hw2)
  have hB := returnArc_translate hA w
  rw [hw2, Int.cast_zero, add_zero, add_zero] at hB
  rcases h.returnArc_eq_or_disjoint hA hB with ⟨-, -, e, -⟩ | hd
  · simp at e; exact hw1 e
  have hseg : Disjoint (levelSegment k p q) (levelSegment k (p + 2 * w.1) (q + 2 * w.1)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨-, x1, x2⟩ := mem_levelSegment.1 hx
    obtain ⟨-, y1, y2⟩ := mem_levelSegment.1 hx'
    have := h.returnArc_width hA
    have b : (-1 : ℝ) < w.1 ∧ (w.1 : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have b' : -1 < w.1 ∧ w.1 < 1 := ⟨by exact_mod_cast b.1, by exact_mod_cast b.2⟩
    omega
  refine (hA.1.disjoint_cell hB.1 hd hseg).le_bot ⟨hzw, ?_⟩
  have himg : (fun x => x + gridShift w) '' (A ∪ levelSegment k p q) =
      (fun z => z + gridShift w) '' A ∪ levelSegment k (p + 2 * w.1) (q + 2 * w.1) := by
    rw [image_union]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e1, e2, e3⟩ := mem_levelSegment.1 hy
      exact mem_levelSegment.2 ⟨by simp [e1, hw2], by simp; linarith, by simp; linarith⟩
    · intro hx
      obtain ⟨e1, e2, e3⟩ := mem_levelSegment.1 hx
      refine ⟨x - gridShift w, mem_levelSegment.2 ⟨by simp [e1, hw2], by simp; linarith,
        by simp; linarith⟩, sub_add_cancel _ _⟩
  rw [← himg, show (fun x => x + gridShift w) = Homeomorph.addRight (gridShift w) from rfl,
    cell_image]
  exact ⟨z, hz, rfl⟩

theorem finite_linePoints_segment : {x | x ∈ Icc p q ∧ IsLinePoint ℓ ⟨x, k⟩}.Finite := by
  obtain ⟨R, hR⟩ : ∃ R : ℤ, ∀ i ∈ Finset.range N, |(ℓ (s (i : ℤ))).re| + |p| + |q| ≤ R :=
    ⟨∑ i ∈ Finset.range N, ⌈|(ℓ (s (i : ℤ))).re| + |p| + |q|⌉, fun i hi => (Int.le_ceil _).trans
      (by exact_mod_cast Finset.single_le_sum (f := fun i : ℕ =>
        ⌈|(ℓ (s (i : ℤ))).re| + |p| + |q|⌉) (fun j _ => Int.ceil_nonneg (by positivity)) hi)⟩
  refine (((Finset.range N).finite_toSet.prod (finite_Icc (-R) R)).image
    fun m : ℕ × ℤ => (ℓ (s (m.1 : ℤ))).re + 2 * m.2).subset ?_
  rintro x ⟨hx, t, w, e⟩
  have eim := congrArg Complex.im e
  simp only [add_im, gridShift_im] at eim
  obtain ⟨j, rfl⟩ : ∃ j, t = s j := by
    rcases hA.1.edge with hk | hk
    · exact h.exists_time_of_im (k := r - w.2) (by push_cast; linarith)
    · exact h.exists_time_of_im (k := r + 1 - w.2) (by push_cast; linarith)
  have hN : (0 : ℤ) < N := by exact_mod_cast h.pos
  obtain ⟨m, n, hm, rfl⟩ : ∃ (m : ℕ) (n : ℤ), m < N ∧ j = m + n * N := by
    refine ⟨(j % N).toNat, j / N, ?_, ?_⟩
    · have := Int.emod_lt_of_pos j hN; have := Int.emod_nonneg j hN.ne'; omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg j hN.ne')]
      exact (Int.emod_add_mul_ediv j N).symm.trans (by ring)
  rw [h.time_add_mul, h.apply_add_int, add_assoc, ← gridShift_add] at e
  have hre := congrArg Complex.re e
  simp only [add_re, gridShift_re] at hre
  refine ⟨(m, (n • v + w).1), ⟨Finset.mem_coe.2 (Finset.mem_range.2 hm), ?_⟩, hre.symm⟩
  have := hR m (Finset.mem_range.2 hm)
  have b1 : ((-R : ℤ) : ℝ) ≤ ((n • v + w).1 : ℝ) ∧ ((n • v + w).1 : ℝ) ≤ R := by
    obtain ⟨c1, c2⟩ := hx
    push_cast
    constructor <;> linarith [abs_nonneg p, abs_nonneg q, neg_abs_le p, le_abs_self q,
      le_abs_self (ℓ (s (m : ℤ))).re, neg_abs_le (ℓ (s (m : ℤ))).re,
      abs_nonneg (ℓ (s (m : ℤ))).re]
  exact ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩

end Return

/-- Every return holds a centre. -/
theorem exists_centre_mem_inside (hfree : NoFreeReturn ℓ) {r : ℤ} {k : ℝ} {A : Set ℂ} {p q : ℝ}
    (hA : IsReturnArc ℓ s row r k A p q) :
    ∃ c j, rowCentre r c j ∈ inside (A ∪ levelSegment k p q) := by
  obtain ⟨M, hM⟩ : ∃ M, {x | x ∈ Icc p q ∧ IsLinePoint ℓ ⟨x, k⟩}.ncard = M := ⟨_, rfl⟩
  induction M using Nat.strong_induction_on generalizing A p q with
  | _ M ih =>
  have hJ := hA.1.isJordanCurve
  by_cases hline : ∃ x ∈ Ioo p q, IsLinePoint ℓ ⟨x, k⟩
  · obtain ⟨x, hx, hxl⟩ := hline
    obtain ⟨j, b, y, hrj, hB, hBs, hy⟩ := h.exists_arc_at hxl (r := r) hA.1.edge
    obtain ⟨i, a, hAe, hi⟩ := hA.2
    have hd : Disjoint A (lineArc ℓ s j b) := by
      rcases h.arc_eq_or_disjoint (hi.symm.trans hrj) with e | d
      · exfalso
        have hxA : (⟨x, k⟩ : ℂ) ∈ A := hAe ▸ e ▸ hB.left_mem
        rcases (hA.1.subset hxA).resolve_left (hA.1.not_mem_openStrip rfl) with e' | e'
        · exact hx.1.ne' (congrArg Complex.re e')
        · exact hx.2.ne (congrArg Complex.re e')
      · exact hAe ▸ d
    obtain ⟨-, hyseg⟩ := hA.1.subset_cell_of_mem hx hB hBs hy hd
    obtain ⟨y1, y2, y3⟩ := mem_levelSegment.1 hyseg
    have hye : y = ⟨y.re, k⟩ := Complex.ext rfl y1
    -- the inner return
    obtain ⟨p', q', hB', hpq, hends⟩ : ∃ p' q', IsReturnArc ℓ s row r k (lineArc ℓ s j b) p' q' ∧
        (p' ∈ Ioo p q ∨ q' ∈ Ioo p q) ∧ p ≤ p' ∧ q' ≤ q := by
      have hne : x ≠ y.re := fun e => hB.ne (by rw [hye, e])
      rw [hye] at hB hBs
      rcases hne.lt_or_gt with hlt | hgt
      · exact ⟨x, y.re, ⟨⟨hB, hlt, hA.1.edge, hBs⟩, j, b, rfl, hrj⟩, Or.inl hx, hx.1.le, y3⟩
      · exact ⟨y.re, x, ⟨⟨hB.symm, hgt, hA.1.edge, hBs.trans (by rw [pair_comm])⟩, j, b, rfl, hrj⟩,
          Or.inr hx, y2, hx.2.le⟩
    have hsub := (hA.1.cell_subset hB'.1 hd hpq).1
    have hlt : {z | z ∈ Icc p' q' ∧ IsLinePoint ℓ ⟨z, k⟩}.ncard < M := by
      rw [← hM]
      refine ncard_lt_ncard ⟨fun z hz => ⟨Icc_subset_Icc hends.1 hends.2 hz.1, hz.2⟩, fun hrev => ?_⟩
        (h.finite_linePoints_segment hA)
      have hp' := (hrev ⟨left_mem_Icc.2 hA.1.lt.le,
        returnArc_isLinePoint hA hA.1.isArc.left_mem⟩).1.1
      exact hd.le_bot ⟨hA.1.isArc.left_mem,
        le_antisymm hp' hends.1 ▸ hB'.1.isArc.left_mem⟩
    obtain ⟨c, jc, hc⟩ := ih _ hlt hB' rfl
    exact ⟨c, jc, hJ.subset_inside_of_isOpen hB'.1.isJordanCurve.isOpen_inside
      ((inside_subset_cell _).trans hsub) hc⟩
  · push Not at hline
    by_contra hnone
    push Not at hnone
    refine hfree r k A p q hA.1 (fun z hz => returnArc_isLinePoint hA hz) (h.returnArc_apart hA)
      (fun z hz => ⟨fun hc => ?_, fun hl => ?_⟩) hline
    · obtain ⟨r', c, jc, rfl⟩ := exists_eq_rowCentre hc
      obtain ⟨a1, a2⟩ := hA.1.inside_subset hz
      simp only [rowCentre] at a1 a2
      have b1 : (r : ℝ) < r' + 1 ∧ (r' : ℝ) < r + 1 := ⟨by linarith, by linarith⟩
      have b2 : r < r' + 1 ∧ r' < r + 1 := ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩
      obtain rfl : r = r' := by omega
      exact hnone c jc hz
    · obtain ⟨t, w, rfl⟩ := hl
      obtain ⟨j, h1, h2⟩ := h.exists_mem_arc t
      obtain ⟨a1, a2⟩ := hA.1.inside_subset hz
      have hns : ∀ e : t = s j, False := fun e =>
        h.arc_end_not_mem j w r (e ▸ ⟨a1, a2⟩)
      obtain ⟨c1, c2⟩ := h.between j t ⟨lt_of_le_of_ne h1 fun e => hns e.symm, h2⟩
      simp only [add_im, gridShift_im] at a1 a2
      have hrj : r = row j + w.2 := by
        have b : (r : ℝ) < row j + w.2 + 1 ∧ (row j : ℝ) + w.2 < r + 1 :=
          ⟨by linarith, by linarith⟩
        have b' : r < row j + w.2 + 1 ∧ row j + w.2 < r + 1 :=
          ⟨by exact_mod_cast b.1, by exact_mod_cast b.2⟩
        omega
      obtain ⟨i, a, hAe, hi⟩ := hA.2
      have hzB : ℓ t + gridShift w ∈ lineArc ℓ s j w := ⟨t, ⟨h1, h2.le⟩, rfl⟩
      have hd : Disjoint A (lineArc ℓ s j w) := by
        rcases h.arc_eq_or_disjoint (hi.symm.trans hrj) with e | d
        · exact absurd (Or.inl (hAe ▸ e ▸ hzB))
            ((disjoint_inside (A ∪ levelSegment k p q)).le_bot ⟨hz, ·⟩)
        · exact hAe ▸ d
      set P := ℓ (s j) + gridShift w
      set Q := ℓ (s (j + 1)) + gridShift w
      have hB := h.isArc_lineArc j w
      have hmid : ∀ x ∈ lineArc ℓ s j w \ {P, Q}, x ∈ openStrip r := fun x hx =>
        hrj ▸ (h.arc_subset j w hx.1).resolve_right hx.2
      have hdJ : Disjoint (lineArc ℓ s j w \ {P, Q}) (A ∪ levelSegment k p q) :=
        disjoint_left.2 fun x hx hxJ => hxJ.elim (fun hxA => hd.le_bot ⟨hxA, hx.1⟩)
          fun hxS => hA.1.not_mem_openStrip (mem_levelSegment.1 hxS).1 (hmid x hx)
      have hzmid : ℓ t + gridShift w ∈ lineArc ℓ s j w \ {P, Q} := ⟨hzB, fun e => by
        have hn := hA.1.inside_subset hz
        rcases e with e | e <;> rw [e] at hn <;> exact h.arc_end_not_mem _ w r hn⟩
      have hPc : P ∈ cell (A ∪ levelSegment k p q) := by
        rw [hJ.cell_eq_closure]
        exact closure_mono (subset_inside_of_isPreconnected hB.isPreconnected_diff hdJ hzmid hz)
          hB.left_mem_closure_diff
      obtain ⟨e1, e2, e3⟩ := mem_levelSegment.1
        (hA.1.mem_segment_of_mem_cell hPc (h.arc_end_not_mem j w r))
      have hPe : P = ⟨P.re, k⟩ := Complex.ext rfl e1
      rcases e2.eq_or_lt with e | hlo
      · exact hd.le_bot ⟨hA.1.isArc.left_mem, by rw [e, ← hPe]; exact hB.left_mem⟩
      rcases e3.eq_or_lt with e | hhi
      · exact hd.le_bot ⟨hA.1.isArc.right_mem, by rw [← e, ← hPe]; exact hB.left_mem⟩
      exact hline P.re ⟨hlo, hhi⟩ ⟨s j, w, hPe.symm⟩

/-- The direction changes in both ways if it changes. -/
theorem exists_transition {i₀ : ℤ} (hi : rowRises row i₀ ≠ rowRises row (i₀ + 1)) (b : Bool) :
    ∃ j, rowRises row j = b ∧ rowRises row (j + 1) = !b := by
  by_contra hne
  push Not at hne
  have hkeep : ∀ j, rowRises row j = b → ∀ m : ℕ, rowRises row (j + m) = b := by
    intro j hj m
    induction m with
    | zero => simpa using hj
    | succ m ih =>
      have := hne _ ih
      rw [show j + ((m + 1 : ℕ) : ℤ) = j + m + 1 by push_cast; ring]
      cases b <;> simpa using this
  have hb : rowRises row i₀ = !b ∧ rowRises row (i₀ + 1) = b := by
    by_cases e : rowRises row i₀ = b
    · have := hne _ e
      cases b <;> simp_all
    · cases b <;> simp_all
  have := hkeep (i₀ + 1) hb.2 (N - 1)
  rw [show i₀ + 1 + ((N - 1 : ℕ) : ℤ) = i₀ + N by have := h.pos; omega, h.rises_add, hb.1] at this
  simp at this

/-- A return crosses the slits. -/
theorem count_ne_zero_of_return (hfree : NoFreeReturn ℓ) (i : ℤ)
    (he : (ℓ (s i)).im = (ℓ (s (i + 1))).im) : h.count i ≠ 0 := by
  intro hcount
  obtain ⟨p, q, hA⟩ := h.exists_isReturnArc i 0 he
  simp only [Prod.snd_zero, add_zero, Int.cast_zero] at hA
  set k := (ℓ (s i)).im
  set r := row i
  set A := lineArc ℓ s i 0
  set J := A ∪ levelSegment k p q with hJdef
  have hJ : IsJordanCurve J := hA.1.isJordanCurve
  have happ := h.returnArc_apart hA
  have hinj := injOn_cylMap_cell happ
  -- a return on the other edge of the same strip
  obtain ⟨k', A', p', q', hB, hkk⟩ : ∃ k' A' p' q', IsReturnArc ℓ s row r k' A' p' q' ∧ k ≠ k' := by
    have h0 := h.row_succ (i - 1)
    rw [sub_add_cancel] at h0
    have h1 := h.row_succ i
    have hchange : rowRises row (i - 1) ≠ rowRises row i := by
      simp only [rowRises, sub_add_cancel, ne_eq, decide_eq_decide]
      change (row i = _ ∧ k = _) ∨ (row i = _ ∧ k = _) at h0
      rcases h0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      all_goals first
        | omega
        | (exfalso
           have e1 : (ℓ (s (i + 1))).im = k := he.symm
           rw [e1, a2, a1] at b2
           push_cast at b2
           linarith)
    obtain ⟨j, hj1, hj2⟩ := h.exists_transition (i₀ := i - 1) (by rwa [sub_add_cancel])
      (rowRises row i)
    have hlow : ∀ m, rowRises row (m - 1) ≠ rowRises row m →
        (ℓ (s m)).im = (ℓ (s (m + 1))).im ∧
          (ℓ (s m)).im = row m + (if rowRises row m then 1 else 0 : ℤ) := by
      intro m hm
      have a := h.row_succ (m - 1)
      rw [sub_add_cancel] at a
      have b := h.row_succ m
      simp only [rowRises, sub_add_cancel, ne_eq, decide_eq_decide, decide_eq_true_eq] at hm ⊢
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2]
      all_goals first
        | omega
        | (rw [if_pos (by omega), a1]; push_cast; constructor <;> ring)
        | (rw [if_neg (by omega), a1]; push_cast; constructor <;> ring)
    have hjne : rowRises row (j + 1 - 1) ≠ rowRises row (j + 1) := by
      rw [add_sub_cancel_right, hj1, hj2]; cases rowRises row i <;> simp
    obtain ⟨he', hlev'⟩ := hlow (j + 1) hjne
    obtain ⟨-, hlev⟩ := hlow i hchange
    obtain ⟨p', q', hB⟩ := h.exists_isReturnArc (j + 1) (0, r - row (j + 1)) he'
    rw [show row (j + 1) + (r - row (j + 1)) = r by ring] at hB
    refine ⟨_, _, p', q', hB, ?_⟩
    rw [show k = (ℓ (s i)).im from rfl, hlev, hlev', hj2]
    push_cast
    cases rowRises row i <;> simp [r] 
    intro e; linarith
  obtain ⟨c, jc, hc⟩ := h.exists_centre_mem_inside hfree hB
  -- the class of the other return is not in this cell
  have hnc : ∀ j, rowCentre r c j ∉ inside J := by
    intro j hj
    have hB' := returnArc_translate hB (j - jc, 0)
    rw [Int.cast_zero, add_zero, add_zero] at hB'
    have hd : Disjoint A ((fun z => z + gridShift (j - jc, 0)) '' A') :=
      (h.returnArc_eq_or_disjoint hA hB').resolve_left fun e => hkk e.2.1
    have hseg : ∀ a b, Disjoint (levelSegment k p q) (levelSegment k' a b) := fun a b =>
      disjoint_left.2 fun x hx hx' =>
        hkk ((mem_levelSegment.1 hx).1.symm.trans (mem_levelSegment.1 hx').1)
    refine (hA.1.disjoint_cell hB'.1 hd (hseg _ _)).le_bot
      ⟨inside_subset_cell _ hj, inside_subset_cell _ ?_⟩
    have hK : (fun z => z + gridShift (j - jc, 0)) '' (A' ∪ levelSegment k' p' q') =
        (fun z => z + gridShift (j - jc, 0)) '' A' ∪
          levelSegment k' (p' + 2 * (j - jc : ℤ)) (q' + 2 * (j - jc : ℤ)) := by
      rw [image_union]
      congr 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e1, e2, e3⟩ := mem_levelSegment.1 hy
        exact mem_levelSegment.2 ⟨by simp [e1], by simp; linarith, by simp; linarith⟩
      · intro hx
        obtain ⟨e1, e2, e3⟩ := mem_levelSegment.1 hx
        refine ⟨x - gridShift (j - jc, 0), mem_levelSegment.2 ⟨by simp [e1],
          by simp at e2 ⊢; linarith, by simp at e3 ⊢; linarith⟩, sub_add_cancel _ _⟩
    rw [← hK, show (fun z => z + gridShift (j - jc, 0)) =
      Homeomorph.addRight (gridShift (j - jc, 0)) from rfl, inside_image]
    exact ⟨_, hc, by
      show rowCentre r c jc + gridShift (j - jc, 0) = _
      rw [rowCentre_add_gridShift, add_zero, add_sub_cancel]⟩
  -- so one point of the row is inside
  obtain ⟨d, jd, hd⟩ := h.exists_centre_mem_inside hfree hA
  have hdc : d = !c := by
    cases d <;> cases c <;> first | rfl | exact absurd hd (hnc jd)
  -- the logarithm on the cylinder
  let γ : ℝ ⊕ ℝ → ℂ := Sum.elim ℓ fun x => ⟨x, k⟩
  let S : Set (ℝ ⊕ ℝ) := Sum.inl '' Icc (s i) (s (i + 1)) ∪ Sum.inr '' Icc p q
  have hline : Continuous fun x : ℝ => (⟨x, k⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hγc : Continuous γ := h.continuous.sumElim hline
  have hS : IsCompact S :=
    (isCompact_Icc.image continuous_inl).union (isCompact_Icc.image continuous_inr)
  have hγS : γ '' S = J := by
    rw [image_union, image_image, image_image, hJdef]
    congr 1
    simp [A, lineArc, γ]
  have hoff : ∀ x ∈ S, ¬ IsCentre (γ x) := by
    rintro _ (⟨t, -, rfl⟩ | ⟨x, -, rfl⟩)
    · exact h.off t
    · rintro ⟨-, m, hm⟩
      have hm' : k = (m : ℝ) + 1 / 2 := hm
      obtain ⟨n, hn⟩ : ∃ n : ℤ, k = n := h.time_mem i
      rw [hn] at hm'
      have : (2 * n : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 2 * m + 1)
      omega
  obtain ⟨μ, hμ, hμf, hμe⟩ := exists_log_rowFun hγc.continuousOn (r := r) hoff
  let L : ℝ ⊕ ℝ → ℂ := Sum.elim
    (fun t => Complex.log (rowFun r (ℓ t)) - 2 * π * I * (h.crossings t : ℂ) +
      2 * π * I * (h.crossings (s i) : ℂ))
    (fun x => Complex.log (rowFun r ⟨x, k⟩))
  have hLc : ContinuousOn L S := by
    have hinl : IsClosed (Sum.inl '' Icc (s i) (s (i + 1)) : Set (ℝ ⊕ ℝ)) :=
      (isCompact_Icc.image continuous_inl).isClosed
    refine ContinuousOn.union_of_isClosed ?_ ?_ hinl
      (isCompact_Icc.image continuous_inr).isClosed
    · refine (ContinuousOn.comp (g := fun t => Complex.log (rowFun r (ℓ t)) -
        2 * π * I * (h.crossings t : ℂ) + 2 * π * I * (h.crossings (s i) : ℂ))
        (f := Sum.elim id id) (t := Icc (s i) (s (i + 1)))
        ((continuousOn_rowLog h.continuous h.crossings_spec (fun t ht => h.im_mem i ht)
          fun t _ => h.off t).add continuousOn_const)
        (continuous_id.sumElim continuous_id).continuousOn ?_).congr ?_
      · rintro _ ⟨t, ht, rfl⟩; exact ht
      · rintro _ ⟨t, -, rfl⟩; rfl
    · refine (ContinuousOn.comp (g := fun x : ℝ => Complex.log (rowFun r ⟨x, k⟩))
        (f := Sum.elim id id) (t := Icc p q) (ContinuousOn.clog
          (((continuous_rowFun r).comp hline).continuousOn) fun x _ =>
            rowFun_mem_slitPlane fun e => ?_)
        (continuous_id.sumElim continuous_id).continuousOn ?_).congr ?_
      rotate_left
      · rintro _ ⟨t, ht, rfl⟩; exact ht
      · rintro _ ⟨t, -, rfl⟩; rfl
      rcases hA.1.edge with e' | e' <;> linarith [show k = (r : ℝ) + 1 / 2 from e]
  have hcross : h.crossings (s (i + 1)) = h.crossings (s i) := by
    simpa [count, sub_eq_zero] using hcount
  have hLend : ∀ t ∈ Icc (s i) (s (i + 1)), ∀ x, ℓ t = ⟨x, k⟩ →
      L (Sum.inl t) = L (Sum.inr x) := by
    intro t ht x e
    have hends : t = s i ∨ t = s (i + 1) := by
      obtain ⟨n, hn⟩ := h.time_mem i
      obtain ⟨m, rfl⟩ := h.exists_time_of_im (t := t) (k := n)
        (by rw [e]; exact (show k = _ from hn))
      have a := h.strictMono.le_iff_le.1 ht.1
      have b := h.strictMono.le_iff_le.1 ht.2
      rcases (show m = i ∨ m = i + 1 by omega) with rfl | rfl <;> simp
    simp only [L, Sum.elim_inl, Sum.elim_inr, ← e]
    rcases hends with rfl | rfl <;> simp [hcross]
  have hlog : HasLogOn (rowRatio r) (cylMap '' J) := by
    rw [← hγS, image_image]
    refine hasLogOn_image (L := fun x => μ x - L x) hS
      ((continuous_cylMap.comp hγc).continuousOn) (hμ.sub hLc) (fun x hx => ?_)
      fun x hx y hy e => ?_
    · have hLe : Complex.exp (L x) = rowFun r (γ x) := by
        rcases hx with ⟨t, -, rfl⟩ | ⟨u, hu, rfl⟩
        · simp only [L, γ, Sum.elim_inl, sub_add, ← mul_sub]
          rw [Complex.exp_sub, Complex.exp_log (rowFun_ne_zero (h.off t)), ← Int.cast_sub,
            mul_comm, Complex.exp_int_mul_two_pi_mul_I, div_one]
        · exact Complex.exp_log (rowFun_ne_zero (hoff _ (Or.inr ⟨u, hu, rfl⟩)))
      rw [Complex.exp_sub, ← hμe x hx, hLe, mul_div_cancel_left₀ _ (rowFun_ne_zero (hoff x hx))]
      rfl
    · have hxy : γ x = γ y := hinj (subset_cell J (hγS ▸ mem_image_of_mem γ hx))
        (subset_cell J (hγS ▸ mem_image_of_mem γ hy)) e
      simp only [hμf x hx y hy e, sub_right_inj]
      rcases hx with ⟨t, ht, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [h.arc_injOn i ht hu hxy]
      · exact hLend t ht b hxy
      · exact (hLend u hu a hxy.symm).symm
      · rw [show a = b from congrArg Complex.re hxy]
  have hnot : ∀ c', rowPoint r c' ∉ cylMap '' J := by
    rintro c' ⟨z, hz, e⟩
    rw [← hγS] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact rowPoint_ne_cylMap (hoff x hx) e
  have hiff := mem_inside_iff_of_hasLogOn (hJ.isCompact.image continuous_cylMap) hnot hlog
  rw [rowPoint_mem_inside_image_iff hJ hinj, rowPoint_mem_inside_image_iff hJ hinj] at hiff
  cases c <;> simp only [Bool.not_false, Bool.not_true] at hdc <;> subst hdc
  · exact absurd (hiff.2 ⟨jd, hd⟩) (fun ⟨j, hj⟩ => hnc j hj)
  · exact absurd (hiff.1 ⟨jd, hd⟩) (fun ⟨j, hj⟩ => hnc j hj)

/-- **One direction.** If the quotient of the word is commutative, the line has no free return and
does not close up round both or neither class, then all crossings rise or all fall. -/
theorem rowRises_eq (hfree : NoFreeReturn ℓ)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool)))
    (hsep : v = 0 → IsJordanCurve (range ℓ) →
      ¬ ((∃ r j, rowCentre r false j ∈ inside (range ℓ)) ↔
        ∃ r j, rowCentre r true j ∈ inside (range ℓ)))
    (i : ℤ) : rowRises row i = rowRises row 0 := by
  have hper : ∀ m : ℤ, rowRises row m = rowRises row ((m % N).toNat : ℤ) := by
    intro m
    have hN : (0 : ℤ) < N := by exact_mod_cast h.pos
    have key : ∀ (a q : ℤ), rowRises row (a + q * N) = rowRises row a := fun a q => by
      induction q with
      | zero => simp
      | succ q ih => rw [add_mul, one_mul, ← add_assoc, h.rises_add, ih]
      | pred q ih =>
        have := h.rises_add (a + ((-q : ℤ) - 1) * N)
        rw [show a + ((-q : ℤ) - 1) * N + N = a + (-q : ℤ) * N by ring, ih] at this
        exact this.symm
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m hN.ne')]
    conv_lhs => rw [show m = m % N + m / N * N by rw [mul_comm]; exact
      (Int.emod_add_mul_ediv m N).symm]
    exact key _ _
  rw [hper i]
  refine crossing_sign_eq (n := fun j : ℕ => h.count j) (e := fun j : ℕ => rowRises row j)
    (fun j => by push_cast; exact h.count_add j) (fun j => by push_cast; exact h.rises_add j)
    (fun j hj => ?_) ?_ hcomm ?_ h.pos
  · push_cast at hj ⊢
    refine h.count_ne_zero_of_return hfree _ ?_
    have a := h.row_succ (j : ℤ)
    have b := h.row_succ ((j : ℤ) + 1)
    simp only [rowRises, ne_eq, decide_eq_decide] at hj
    rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2]
    all_goals first
      | omega
      | (rw [a1]; push_cast; ring)
  · by_contra h0
    push Not at h0
    obtain ⟨a, b⟩ := h0
    change (FreeGroup.falseSum h.word).toAdd = 0 at a
    change (FreeGroup.trueSum h.word).toAdd = 0 at b
    rw [h.falseSum_word] at a
    rw [h.trueSum_word] at b
    obtain ⟨hv, hJ, hiff⟩ := h.enclosed_iff_of_sums_eq_zero hcomm a b
    exact hsep hv hJ hiff
  · have hN : (0 : ℤ) < N := by exact_mod_cast h.pos
    have := Int.emod_lt_of_pos i hN
    have := Int.emod_nonneg i hN.ne'
    omega

end CutLine

end Manifold3.SeifertIsotopy

end
