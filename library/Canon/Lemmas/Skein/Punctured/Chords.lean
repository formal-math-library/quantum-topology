/-
The chords of the arcs of a curve in normal position are disjoint.
-/
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The chords of the arcs of a curve in normal position

A curve in normal position with `N` wall points is cut by the walls into arcs, the arc number
`k` running from the parameter `k / N` to the parameter `(k + 1) / N` inside one closed unit
square.  Translate every arc into the unit square `[0, 1] × [0, 1]` and replace it by its chord,
the segment which joins its end points.  This file shows that the chords of two arcs which are
not translates of each other are disjoint.

The end points of an arc lie on two different sides of the square and are not corners, because
the curve avoids the lattice and has no returning arc.  Two different arcs are disjoint, because
the curve is simple modulo the lattice and consecutive arcs lie in different squares, the curve
crossing the walls.  So the end points of the two arcs are not linked on the boundary of the
square, and chords with unlinked end points are disjoint.

## Main results

* `Skein.Punctured.IsNormal.sub_cellOf_mem_Icc`: every arc lies in the closed unit square of its
  middle point.
* `Skein.Punctured.IsNormal.cellOf_ne_cellOf`: consecutive arcs lie in different squares.
* `Skein.Punctured.IsNormal.arc_ne_arc`: arcs which are not translates of each other are
  disjoint.
* `Skein.Punctured.IsNormal.exists_perimPoint_eq_ends`: the end points of an arc lie on
  different sides of its square and are not corners.
* `Skein.Punctured.disjoint_segment_of_forall_ne`: the chords of two disjoint paths in the unit
  square with end points on its boundary are disjoint, when the end points of one of them lie on
  different sides and are not corners.
* `Skein.Punctured.IsNormal.disjoint_chords`: the chords of two arcs of a curve in normal
  position which are not translates of each other are disjoint.
-/

noncomputable section

namespace Skein.Punctured

open Set

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-! ### Wall points -/

/-- A point of a lifted curve does not lie on a vertical and on a horizontal wall, because the
curve avoids the lattice. -/
theorem IsPLoop.not_isVert_and_isHoriz (hc : IsPLoop c w) (s : ℝ) :
    ¬ (IsVert c s ∧ IsHoriz c s) := by
  rintro ⟨⟨m, hm⟩, ⟨j, hj⟩⟩
  exact hc.2.2.2.1 s ⟨(m, j), Prod.ext hm.symm hj.symm⟩

/-- The parameters `k / N` are wall parameters of a curve in normal position with `N` wall
points. -/
theorem IsNormal.isWall_div (h : IsNormal N c w) (k : ℤ) : IsWall c ((k : ℝ) / N) :=
  (h.2.2.2.1 _).2 ⟨k, rfl⟩

/-- The parameters `(k + 1) / N` are wall parameters of a curve in normal position with `N` wall
points. -/
theorem IsNormal.isWall_add_one_div (h : IsNormal N c w) (k : ℤ) :
    IsWall c (((k : ℝ) + 1) / N) := by
  have h1 := h.isWall_div (k + 1)
  rwa [Int.cast_add, Int.cast_one] at h1

/-- A curve in normal position with `N` wall points has no wall parameter strictly between
`k / N` and `(k + 1) / N`. -/
theorem IsNormal.not_isWall (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)) : ¬ IsWall c s := by
  intro hw
  obtain ⟨i, rfl⟩ := (h.2.2.2.1 s).1 hw
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  have h1 : (k : ℝ) < i := (div_lt_div_iff_of_pos_right hN).1 hs.1
  have h2 : (i : ℝ) < (k : ℝ) + 1 := (div_lt_div_iff_of_pos_right hN).1 hs.2
  have h3 : k < i := by exact_mod_cast h1
  have h4 : i < k + 1 := by exact_mod_cast h2
  omega

/-! ### Arcs in their squares -/

/-- A continuous real function on an interval which takes no integer value inside the interval
stays between two consecutive integers. -/
theorem sub_floor_mem_Icc_of_forall_ne {f : ℝ → ℝ} {a b t s : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Ioo a b, ∀ m : ℤ, f x ≠ m) (ht : t ∈ Ioo a b) (hs : s ∈ Icc a b) :
    f s - ⌊f t⌋ ∈ Icc (0 : ℝ) 1 := by
  have hft : (⌊f t⌋ : ℝ) < f t := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hne t ht _))
  have hft' : f t < ⌊f t⌋ + 1 := Int.lt_floor_add_one _
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs (Ioo_subset_Icc_self ht)
  -- an integer between `f s` and `f t` is one of them
  have key : ∀ m : ℤ, (m : ℝ) ∈ uIcc (f s) (f t) → f s = m ∨ f t = m := by
    intro m hm
    obtain ⟨x, hx, hxm⟩ := intermediate_value_uIcc (hf.mono hsub) hm
    by_contra hcon
    rw [not_or] at hcon
    have hxs : x ≠ s := fun e => hcon.1 (e ▸ hxm)
    have hxt : x ≠ t := fun e => hcon.2 (e ▸ hxm)
    refine hne x ?_ m hxm
    rcases mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_le_of_lt hs.1 (lt_of_le_of_ne h1 (Ne.symm hxs)),
        lt_trans (lt_of_le_of_ne h2 hxt) ht.2⟩
    · exact ⟨lt_trans ht.1 (lt_of_le_of_ne h1 (Ne.symm hxt)),
        lt_of_lt_of_le (lt_of_le_of_ne h2 hxs) hs.2⟩
  constructor
  · by_contra hlt
    rw [not_le, sub_neg] at hlt
    rcases key ⌊f t⌋ (mem_uIcc.2 (Or.inl ⟨hlt.le, hft.le⟩)) with h | h <;> linarith
  · by_contra hgt
    rw [not_le, lt_sub_iff_add_lt'] at hgt
    have h1 : ((⌊f t⌋ + 1 : ℤ) : ℝ) = ⌊f t⌋ + 1 := by push_cast; rfl
    rcases key (⌊f t⌋ + 1) (mem_uIcc.2 (Or.inr ⟨by rw [h1]; exact hft'.le,
      by rw [h1]; exact hgt.le⟩)) with h | h <;> rw [h1] at h <;> linarith

/-- The arc of a curve in normal position between two consecutive wall points lies in the closed
unit square of its middle point. -/
theorem IsNormal.sub_cellOf_mem_Icc (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    c s - cellOf (c (((k : ℝ) + 1 / 2) / N)) ∈ Icc (0 : ℝ × ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  have hmid : ((k : ℝ) + 1 / 2) / N ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
    ⟨(div_lt_div_iff_of_pos_right hN).2 (by linarith),
      (div_lt_div_iff_of_pos_right hN).2 (by linarith)⟩
  have hcont : Continuous c := h.2.1.1.continuous
  have h1 := sub_floor_mem_Icc_of_forall_ne (f := fun s => (c s).1)
    (continuous_fst.comp hcont).continuousOn
    (fun x hx m hm => h.not_isWall k hx (Or.inl ⟨m, hm⟩)) hmid hs
  have h2 := sub_floor_mem_Icc_of_forall_ne (f := fun s => (c s).2)
    (continuous_snd.comp hcont).continuousOn
    (fun x hx m hm => h.not_isWall k hx (Or.inr ⟨m, hm⟩)) hmid hs
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-! ### Translates of arcs -/

/-- The lower left corner of a unit square is a point of the lattice. -/
theorem cellOf_mem_lattice (p : ℝ × ℝ) : cellOf p ∈ lattice :=
  ⟨(⌊p.1⌋, ⌊p.2⌋), rfl⟩

/-- Translating a point by an integer vector translates its unit square. -/
theorem cellOf_add_intCast (p : ℝ × ℝ) (m n : ℤ) :
    cellOf (p + ((m : ℝ), (n : ℝ))) = cellOf p + ((m : ℝ), (n : ℝ)) := by
  simp [cellOf]

/-- The arcs number `m` and number `m + N` of a lifted curve, translated into the unit square,
coincide: the curve advances by an integer vector in one turn. -/
theorem IsPLoop.arc_add_natCast (hc : IsPLoop c w) (hN : 0 < N) (m : ℤ) (x : ℝ) :
    c ((((m + N : ℤ) : ℝ) + x) / N) - cellOf (c ((((m + N : ℤ) : ℝ) + 1 / 2) / N)) =
      c (((m : ℝ) + x) / N) - cellOf (c (((m : ℝ) + 1 / 2) / N)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ∀ y : ℝ, (((m + N : ℤ) : ℝ) + y) / N = ((m : ℝ) + y) / N + 1 := fun y => by
    push_cast
    field_simp
    ring
  rw [h1, h1, hc.2.1, hc.2.1, cellOf_add_intCast, add_sub_add_right_eq_sub]

/-- The arcs number `m` and number `m + N * j` of a lifted curve, translated into the unit
square, coincide. -/
theorem IsPLoop.arc_add_mul (hc : IsPLoop c w) (hN : 0 < N) (m j : ℤ) (x : ℝ) :
    c ((((m + N * j : ℤ) : ℝ) + x) / N) - cellOf (c ((((m + N * j : ℤ) : ℝ) + 1 / 2) / N)) =
      c (((m : ℝ) + x) / N) - cellOf (c (((m : ℝ) + 1 / 2) / N)) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 : m + (N : ℤ) * ((i : ℤ) + 1) = m + N * i + N := by ring
    rw [h1, hc.arc_add_natCast hN, ih]
  | pred i ih =>
    have h1 : m + (N : ℤ) * (-(i : ℤ)) = m + N * (-(i : ℤ) - 1) + N := by ring
    rw [h1, hc.arc_add_natCast hN] at ih
    exact ih

/-! ### Consecutive arcs -/

/-- A differentiable real function which stays between two consecutive integers near a point
where it takes an integer value has derivative zero at this point. -/
theorem hasDerivAt_eq_zero_of_sub_mem_Icc {f : ℝ → ℝ} {f' s₀ : ℝ} {n m : ℤ}
    (hf : HasDerivAt f f' s₀) (hmem : ∀ᶠ s in nhds s₀, f s - n ∈ Icc (0 : ℝ) 1)
    (hm : f s₀ = m) : f' = 0 := by
  have h0 := hmem.self_of_nhds
  rw [hm] at h0
  have h1 : (0 : ℤ) ≤ m - n := by exact_mod_cast h0.1
  have h2 : m - n ≤ (1 : ℤ) := by exact_mod_cast h0.2
  rcases (by omega : m = n ∨ m = n + 1) with rfl | rfl
  · exact IsLocalMin.hasDerivAt_eq_zero (hmem.mono fun s hs => by rw [hm]; linarith [hs.1]) hf
  · exact IsLocalMax.hasDerivAt_eq_zero
      (hmem.mono fun s hs => by rw [hm]; push_cast; linarith [hs.2]) hf

/-- Consecutive arcs of a curve in normal position lie in different unit squares, because the
curve crosses the wall between them. -/
theorem IsNormal.cellOf_ne_cellOf (h : IsNormal N c w) (k : ℤ) :
    cellOf (c (((k : ℝ) + 1 / 2) / N)) ≠ cellOf (c (((k : ℝ) + 1 + 1 / 2) / N)) := by
  intro hz
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  -- the curve stays in one closed unit square near the wall parameter `(k + 1) / N`
  have hmem : ∀ s ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1 + 1) / N),
      c s - cellOf (c (((k : ℝ) + 1 / 2) / N)) ∈ Icc (0 : ℝ × ℝ) 1 := by
    intro s hs
    rcases le_total s (((k : ℝ) + 1) / N) with hle | hle
    · exact h.sub_cellOf_mem_Icc k ⟨hs.1.le, hle⟩
    · have h1 := h.sub_cellOf_mem_Icc (k + 1) (s := s)
        ⟨by push_cast; exact hle, by push_cast; exact hs.2.le⟩
      rw [Int.cast_add, Int.cast_one, ← hz] at h1
      exact h1
  have hnhds : Ioo ((k : ℝ) / N) (((k : ℝ) + 1 + 1) / N) ∈ nhds (((k : ℝ) + 1) / N) :=
    Ioo_mem_nhds ((div_lt_div_iff_of_pos_right hN).2 (by linarith))
      ((div_lt_div_iff_of_pos_right hN).2 (by linarith))
  have hder : HasDerivAt c (deriv c (((k : ℝ) + 1) / N)) (((k : ℝ) + 1) / N) :=
    (h.2.1.1.differentiable (by simp)).differentiableAt.hasDerivAt
  rcases h.isWall_add_one_div k with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine (h.2.2.1 _).1 ⟨m, hm⟩ (hasDerivAt_eq_zero_of_sub_mem_Icc
      (f := fun s => (c s).1) (n := ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hder) ?_ hm)
    exact Filter.mem_of_superset hnhds fun s hs => ⟨(hmem s hs).1.1, (hmem s hs).2.1⟩
  · refine (h.2.2.1 _).2 ⟨m, hm⟩ (hasDerivAt_eq_zero_of_sub_mem_Icc
      (f := fun s => (c s).2) (n := ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hder) ?_ hm)
    exact Filter.mem_of_superset hnhds fun s hs => ⟨(hmem s hs).1.2, (hmem s hs).2.2⟩

/-! ### Different arcs are disjoint -/

/-- Two arcs of a curve in normal position which are not translates of each other, translated
into the unit square, are disjoint: the curve is simple modulo the lattice, and consecutive arcs
lie in different squares. -/
theorem IsNormal.arc_ne_arc (h : IsNormal N c w) {k l : ℤ} (hkl : ¬ (N : ℤ) ∣ k - l) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    c (((k : ℝ) + t) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)) ≠
      c (((l : ℝ) + t') / N) - cellOf (c (((l : ℝ) + 1 / 2) / N)) := by
  intro he
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  -- the two points differ by a lattice vector, so their parameters differ by an integer
  have hlat : c (((k : ℝ) + t) / N) - c (((l : ℝ) + t') / N) ∈ lattice := by
    have h1 : c (((k : ℝ) + t) / N) - c (((l : ℝ) + t') / N) =
        cellOf (c (((k : ℝ) + 1 / 2) / N)) - cellOf (c (((l : ℝ) + 1 / 2) / N)) :=
      sub_eq_sub_iff_add_eq_add.2 ((sub_eq_sub_iff_add_eq_add.1 he).trans (add_comm _ _))
    rw [h1]
    exact lattice.sub_mem (cellOf_mem_lattice _) (cellOf_mem_lattice _)
  obtain ⟨j, hj⟩ := h.2.1.2.2.2.2 _ _ hlat
  have hj' : t' - t = ((k - l + N * j : ℤ) : ℝ) := by
    push_cast
    field_simp at hj
    linarith
  have hd1 : -1 ≤ k - l + N * j := by
    have h1 : (-1 : ℝ) ≤ ((k - l + N * j : ℤ) : ℝ) := by rw [← hj']; linarith [ht.2, ht'.1]
    exact_mod_cast h1
  have hd2 : k - l + N * j ≤ 1 := by
    have h1 : ((k - l + N * j : ℤ) : ℝ) ≤ 1 := by rw [← hj']; linarith [ht.1, ht'.2]
    exact_mod_cast h1
  rcases (by omega : k - l + N * j = 0 ∨ k - l + N * j = 1 ∨ k - l + N * j = -1)
    with hd | hd | hd
  · exact hkl ⟨-j, by linarith⟩
  · -- the end of the arc number `k - 1` is the beginning of the arc number `k`
    rw [hd, Int.cast_one] at hj'
    obtain rfl : t = 0 := by linarith [ht.1, ht'.2]
    obtain rfl : t' = 1 := by linarith
    obtain rfl : l = k - 1 + N * j := by linarith
    rw [h.2.1.arc_add_mul h.1 (k - 1) j 1] at he
    refine h.cellOf_ne_cellOf (k - 1) ?_
    push_cast at he ⊢
    simp only [add_zero, sub_add_cancel] at he ⊢
    exact (sub_right_injective he).symm
  · -- the end of the arc number `k` is the beginning of the arc number `k + 1`
    rw [hd] at hj'
    push_cast at hj'
    obtain rfl : t = 1 := by linarith [ht.2, ht'.1]
    obtain rfl : t' = 0 := by linarith
    obtain rfl : l = k + 1 + N * j := by linarith
    rw [h.2.1.arc_add_mul h.1 (k + 1) j 0] at he
    refine h.cellOf_ne_cellOf k ?_
    push_cast at he
    simp only [add_zero] at he
    exact sub_right_injective he

/-! ### The end points of an arc -/

/-- A real number strictly between two consecutive integers is not an integer, and its integer
part is the smaller of the two. -/
theorem floor_eq_and_forall_ne_of_mem_Ioo {t : ℝ} {i : ℤ} (ht : t ∈ Ioo (i : ℝ) (i + 1)) :
    ⌊t⌋ = i ∧ ∀ m : ℤ, t ≠ m := by
  refine ⟨Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩, fun m hm => ?_⟩
  rw [hm] at ht
  have h1 : i < m := by exact_mod_cast ht.1
  have h2 : m < i + 1 := by exact_mod_cast ht.2
  omega

/-- A point of a side of the unit square which is not a corner is the point of the boundary at
a parameter strictly between `0` and `4` which is not an integer; the integer part of the
parameter tells the side. -/
theorem exists_perimPoint_eq_of_side {p : ℝ × ℝ}
    (h : (p.2 = 0 ∧ p.1 ∈ Ioo (0 : ℝ) 1) ∨ (p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1) ∨
      (p.2 = 1 ∧ p.1 ∈ Ioo (0 : ℝ) 1) ∨ (p.1 = 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1)) :
    ∃ t : ℝ, perimPoint t = p ∧ t ∈ Ioo (0 : ℝ) 4 ∧ (∀ m : ℤ, t ≠ m) ∧
      (⌊t⌋ = 0 ∧ p.2 = 0 ∨ ⌊t⌋ = 1 ∧ p.1 = 1 ∨ ⌊t⌋ = 2 ∧ p.2 = 1 ∨ ⌊t⌋ = 3 ∧ p.1 = 0) := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hf := floor_eq_and_forall_ne_of_mem_Ioo (t := p.1) (i := 0)
      ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩
    exact ⟨p.1, (perimPoint_bottom (Ioo_subset_Icc_self h1)).trans (Prod.ext rfl h0.symm),
      ⟨h1.1, by linarith [h1.2]⟩, hf.2, Or.inl ⟨hf.1, h0⟩⟩
  · have hf := floor_eq_and_forall_ne_of_mem_Ioo (t := 1 + p.2) (i := 1)
      ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩
    exact ⟨1 + p.2, (perimPoint_right (Ioo_subset_Icc_self h1)).trans (Prod.ext h0.symm rfl),
      ⟨by linarith [h1.1], by linarith [h1.2]⟩, hf.2, Or.inr (Or.inl ⟨hf.1, h0⟩)⟩
  · have hf := floor_eq_and_forall_ne_of_mem_Ioo (t := 3 - p.1) (i := 2)
      ⟨by push_cast; linarith [h1.2], by push_cast; linarith [h1.1]⟩
    exact ⟨3 - p.1, (perimPoint_top (Ioo_subset_Icc_self h1)).trans (Prod.ext rfl h0.symm),
      ⟨by linarith [h1.2], by linarith [h1.1]⟩, hf.2, Or.inr (Or.inr (Or.inl ⟨hf.1, h0⟩))⟩
  · have hf := floor_eq_and_forall_ne_of_mem_Ioo (t := 4 - p.2) (i := 3)
      ⟨by push_cast; linarith [h1.2], by push_cast; linarith [h1.1]⟩
    exact ⟨4 - p.2, (perimPoint_left (Ioo_subset_Icc_self h1)).trans (Prod.ext h0.symm rfl),
      ⟨by linarith [h1.2], by linarith [h1.1]⟩, hf.2, Or.inr (Or.inr (Or.inr ⟨hf.1, h0⟩))⟩

/-- A wall point of a lifted curve, translated into the closed unit square, lies on a side of
the square and is not a corner, because the curve avoids the lattice. -/
theorem IsPLoop.sub_cellOf_mem_side (hc : IsPLoop c w) {s : ℝ} (hs : IsWall c s) {q : ℝ × ℝ}
    (hp : c s - cellOf q ∈ Icc (0 : ℝ × ℝ) 1) :
    ((c s - cellOf q).2 = 0 ∧ (c s - cellOf q).1 ∈ Ioo (0 : ℝ) 1) ∨
      ((c s - cellOf q).1 = 1 ∧ (c s - cellOf q).2 ∈ Ioo (0 : ℝ) 1) ∨
      ((c s - cellOf q).2 = 1 ∧ (c s - cellOf q).1 ∈ Ioo (0 : ℝ) 1) ∨
      ((c s - cellOf q).1 = 0 ∧ (c s - cellOf q).2 ∈ Ioo (0 : ℝ) 1) := by
  have h1 : (c s - cellOf q).1 = (c s).1 - ⌊q.1⌋ := rfl
  have h2 : (c s - cellOf q).2 = (c s).2 - ⌊q.2⌋ := rfl
  have ha1 : 0 ≤ (c s).1 - ⌊q.1⌋ := hp.1.1
  have ha2 : 0 ≤ (c s).2 - ⌊q.2⌋ := hp.1.2
  have hb1 : (c s).1 - ⌊q.1⌋ ≤ 1 := hp.2.1
  have hb2 : (c s).2 - ⌊q.2⌋ ≤ 1 := hp.2.2
  rw [h1, h2]
  -- a coordinate which is not an integer lies strictly between the sides of the square
  have key1 : (∀ m : ℤ, (c s).1 ≠ m) → (c s).1 - ⌊q.1⌋ ∈ Ioo (0 : ℝ) 1 := fun hne =>
    ⟨lt_of_le_of_ne ha1 fun e => hne ⌊q.1⌋ (by linarith),
      lt_of_le_of_ne hb1 fun e => hne (⌊q.1⌋ + 1) (by push_cast; linarith)⟩
  have key2 : (∀ m : ℤ, (c s).2 ≠ m) → (c s).2 - ⌊q.2⌋ ∈ Ioo (0 : ℝ) 1 := fun hne =>
    ⟨lt_of_le_of_ne ha2 fun e => hne ⌊q.2⌋ (by linarith),
      lt_of_le_of_ne hb2 fun e => hne (⌊q.2⌋ + 1) (by push_cast; linarith)⟩
  -- a coordinate which is an integer lies on a side of the square
  have int : ∀ (x : ℝ) (n m : ℤ), 0 ≤ x - n → x - n ≤ 1 → x = m → x - n = 0 ∨ x - n = 1 := by
    rintro x n m h0 h1 rfl
    have e1 : (0 : ℤ) ≤ m - n := by exact_mod_cast h0
    have e2 : m - n ≤ (1 : ℤ) := by exact_mod_cast h1
    rcases (by omega : m - n = 0 ∨ m - n = 1) with e | e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)
  rcases hs with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hne : ∀ j : ℤ, (c s).2 ≠ j := fun j hj =>
      hc.not_isVert_and_isHoriz s ⟨Exists.intro m hm, Exists.intro j hj⟩
    rcases int _ _ m ha1 hb1 hm with e | e
    · exact Or.inr (Or.inr (Or.inr ⟨e, key2 hne⟩))
    · exact Or.inr (Or.inl ⟨e, key2 hne⟩)
  · have hne : ∀ j : ℤ, (c s).1 ≠ j := fun j hj =>
      hc.not_isVert_and_isHoriz s ⟨Exists.intro j hj, Exists.intro m hm⟩
    rcases int _ _ m ha2 hb2 hm with e | e
    · exact Or.inl ⟨e, key1 hne⟩
    · exact Or.inr (Or.inr (Or.inl ⟨e, key1 hne⟩))

/-- The two end points of an arc of a curve in normal position, translated into the unit square,
are points of the boundary of the square at parameters strictly between `0` and `4` which are
not integers and have different integer parts: the end points are not corners, and they lie on
different sides, since the arc does not return to the wall it left. -/
theorem IsNormal.exists_perimPoint_eq_ends (h : IsNormal N c w) (k : ℤ) :
    ∃ a a' : ℝ, a ∈ Ioo (0 : ℝ) 4 ∧ a' ∈ Ioo (0 : ℝ) 4 ∧ (∀ m : ℤ, a ≠ m) ∧ (∀ m : ℤ, a' ≠ m) ∧
      ⌊a⌋ ≠ ⌊a'⌋ ∧ perimPoint a = c ((k : ℝ) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)) ∧
      perimPoint a' = c (((k : ℝ) + 1) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  have hlt : (k : ℝ) / N < ((k : ℝ) + 1) / N := (div_lt_div_iff_of_pos_right hN).2 (by linarith)
  obtain ⟨a, ha, haI, hna, hsa⟩ := exists_perimPoint_eq_of_side (h.2.1.sub_cellOf_mem_side
    (h.isWall_div k) (h.sub_cellOf_mem_Icc k (left_mem_Icc.2 hlt.le)))
  obtain ⟨a', ha', haI', hna', hsa'⟩ := exists_perimPoint_eq_of_side (h.2.1.sub_cellOf_mem_side
    (h.isWall_add_one_div k) (h.sub_cellOf_mem_Icc k (right_mem_Icc.2 hlt.le)))
  refine ⟨a, a', haI, haI', hna, hna', fun hfl => h.2.2.2.2 ⟨(k : ℝ) / N, ((k : ℝ) + 1) / N, hlt,
    fun s hs => h.not_isWall k hs, ?_⟩, ha, ha'⟩
  -- both end points lie on the same side of the square, hence on the same wall
  rw [← hfl] at hsa'
  have e1 : ∀ s, (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 =
      (c s).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ := fun s => rfl
  have e2 : ∀ s, (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 =
      (c s).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ := fun s => rfl
  simp only [e1, e2] at hsa hsa'
  rcases hsa with ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ | ⟨e, hp⟩ <;>
    rcases hsa' with ⟨e', hp'⟩ | ⟨e', hp'⟩ | ⟨e', hp'⟩ | ⟨e', hp'⟩ <;> first | omega | skip
  · exact Or.inr ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋, by linarith, by linarith⟩
  · exact Or.inl ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, by push_cast; linarith,
      by push_cast; linarith⟩
  · exact Or.inr ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, by push_cast; linarith,
      by push_cast; linarith⟩
  · exact Or.inl ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋, by linarith, by linarith⟩

/-! ### Chords of disjoint paths -/

/-- A parameter of the boundary of the unit square strictly between `0` and `4`, whose point is
neither of the points at two parameters `a < a'` strictly between `0` and `4`, can be moved by a
period into one of the intervals from `a` to `a'` and from `a'` to `a + 4`. -/
theorem exists_perimPoint_eq_between {a a' b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 4)
    (ha' : a' ∈ Ioo (0 : ℝ) 4) (hb : b ∈ Ioo (0 : ℝ) 4) (hne : perimPoint b ≠ perimPoint a)
    (hne' : perimPoint b ≠ perimPoint a') :
    ∃ b₁ : ℝ, perimPoint b₁ = perimPoint b ∧ (a < b₁ ∧ b₁ < a' ∨ a' < b₁ ∧ b₁ < a + 4) := by
  rcases lt_or_gt_of_ne (fun e : b = a => hne (e ▸ rfl)) with h3 | h3
  · exact ⟨b + 4, perimPoint_add_four b, Or.inr ⟨by linarith [ha'.2, hb.1], by linarith⟩⟩
  · rcases lt_or_gt_of_ne (fun e : b = a' => hne' (e ▸ rfl)) with h4 | h4
    · exact ⟨b, rfl, Or.inl ⟨h3, h4⟩⟩
    · exact ⟨b, rfl, Or.inr ⟨h4, by linarith [hb.2, ha.1]⟩⟩

/-- The chords of two disjoint paths in the unit square with end points on its boundary are
disjoint, when the end points of the first path lie on different sides and are not corners:
the case in which the parameters of the end points of the first path are increasing. -/
theorem disjoint_segment_of_forall_ne_of_lt {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1)
    (hPQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, P t ≠ Q t') {a a' b b' : ℝ}
    (ha : P 0 = perimPoint a) (ha' : P 1 = perimPoint a') (hb : Q 0 = perimPoint b)
    (hb' : Q 1 = perimPoint b') (haI : a ∈ Ioo (0 : ℝ) 4) (haI' : a' ∈ Ioo (0 : ℝ) 4)
    (hbI : b ∈ Ioo (0 : ℝ) 4) (hbI' : b' ∈ Ioo (0 : ℝ) 4) (hna : ∀ m : ℤ, a ≠ m)
    (hna' : ∀ m : ℤ, a' ≠ m) (hside : ⌊a⌋ ≠ ⌊a'⌋) (hlt : a < a') :
    Disjoint (segment ℝ (P 0) (P 1)) (segment ℝ (Q 0) (Q 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 : a' < a + 4 := by linarith [haI.1, haI'.2]
  have hside' : ⌊a'⌋ ≠ ⌊a⌋ + 4 := by
    have h3 : ⌊a'⌋ < 4 := Int.floor_lt.2 (by exact_mod_cast haI'.2)
    have h4 : 0 ≤ ⌊a⌋ := Int.floor_nonneg.2 haI.1.le
    omega
  -- move the parameters of the end points of the second path next to those of the first
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_perimPoint_eq_between haI haI' hbI
    (by rw [← hb, ← ha]; exact (hPQ 0 h0 0 h0).symm)
    (by rw [← hb, ← ha']; exact (hPQ 1 h1 0 h0).symm)
  obtain ⟨b₂, hb₂, hb₂'⟩ := exists_perimPoint_eq_between haI haI' hbI'
    (by rw [← hb', ← ha]; exact (hPQ 0 h0 1 h1).symm)
    (by rw [← hb', ← ha']; exact (hPQ 1 h1 1 h1).symm)
  rw [ha, ha', hb, hb', ← hb₁, ← hb₂]
  rw [← hb₁] at hb
  rw [← hb₂] at hb'
  rcases hb₁' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hb₂' with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact disjoint_segment_perimPoint hlt h2 hside hside' hna hna' (Or.inl ⟨h3, h4, h5, h6⟩)
  · -- the end points are linked, so the paths meet
    obtain ⟨t, ht, t', ht', he⟩ := exists_eq_of_linked hP hQ hPs hQs ha ha' hb hb' h3 h4 h5 h6
    exact absurd he (hPQ t ht t' ht')
  · -- the end points are linked, so the first path meets the second run through backwards
    obtain ⟨t, ht, t', ht', he⟩ := exists_eq_of_linked (Q := fun t => Q (1 - t)) hP
      (hQ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) hPs
      (fun t ht => hQs _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) ha ha'
      (by simpa using hb') (by simpa using hb) h5 h6 h3 h4
    exact absurd he (hPQ t ht (1 - t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)
  · exact disjoint_segment_perimPoint hlt h2 hside hside' hna hna' (Or.inr ⟨h3, h4, h5, h6⟩)

/-- **Chords of disjoint paths.**  The chords of two disjoint paths in the unit square with end
points on its boundary are disjoint, when the end points of the first path lie on different
sides of the square and are not corners: the end points of the two paths are not linked on the
boundary, since paths with linked end points meet. -/
theorem disjoint_segment_of_forall_ne {P Q : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hPs : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Icc (0 : ℝ × ℝ) 1)
    (hQs : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ × ℝ) 1)
    (hPQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, P t ≠ Q t') {a a' b b' : ℝ}
    (ha : P 0 = perimPoint a) (ha' : P 1 = perimPoint a') (hb : Q 0 = perimPoint b)
    (hb' : Q 1 = perimPoint b') (haI : a ∈ Ioo (0 : ℝ) 4) (haI' : a' ∈ Ioo (0 : ℝ) 4)
    (hbI : b ∈ Ioo (0 : ℝ) 4) (hbI' : b' ∈ Ioo (0 : ℝ) 4) (hna : ∀ m : ℤ, a ≠ m)
    (hna' : ∀ m : ℤ, a' ≠ m) (hside : ⌊a⌋ ≠ ⌊a'⌋) :
    Disjoint (segment ℝ (P 0) (P 1)) (segment ℝ (Q 0) (Q 1)) := by
  rcases lt_or_gt_of_ne (fun e : a = a' => hside (e ▸ rfl)) with hlt | hlt
  · exact disjoint_segment_of_forall_ne_of_lt hP hQ hPs hQs hPQ ha ha' hb hb' haI haI' hbI hbI'
      hna hna' hside hlt
  · -- run through the first path backwards
    have key := disjoint_segment_of_forall_ne_of_lt (P := fun t => P (1 - t)) (Q := Q)
      (hP.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) hQ
      (fun t ht => hPs _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) hQs
      (fun t ht t' ht' => hPQ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ t' ht')
      (a := a') (a' := a) (by simpa using ha') (by simpa using ha) hb hb' haI' haI hbI hbI'
      hna' hna hside.symm hlt
    simp only [sub_zero, sub_self] at key
    rwa [segment_symm] at key

/-! ### The chords of the arcs -/

/-- **Disjoint chords.**  Let `c` be in normal position with `N` wall points.  Translate every
arc into the unit square `[0, 1] × [0, 1]` and replace it by the chord joining its end points.
The chords of two arcs which are not translates of each other are disjoint: the arcs are
disjoint, so their end points are not linked on the boundary of the square. -/
theorem IsNormal.disjoint_chords {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w)
    {k l : ℤ} (hkl : ¬ (N : ℤ) ∣ k - l) :
    Disjoint
      (segment ℝ (c ((k : ℝ) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)))
        (c (((k : ℝ) + 1) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))))
      (segment ℝ (c ((l : ℝ) / N) - cellOf (c (((l : ℝ) + 1 / 2) / N)))
        (c (((l : ℝ) + 1) / N) - cellOf (c (((l : ℝ) + 1 / 2) / N)))) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  have hcont : Continuous c := h.2.1.1.continuous
  obtain ⟨a, a', haI, haI', hna, hna', hside, ha, ha'⟩ := h.exists_perimPoint_eq_ends k
  obtain ⟨b, b', hbI, hbI', -, -, -, hb, hb'⟩ := h.exists_perimPoint_eq_ends l
  have harc : ∀ (i : ℤ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((i : ℝ) + t) / N ∈ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := fun i t ht =>
    ⟨(div_le_div_iff_of_pos_right hN).2 (by linarith [ht.1]),
      (div_le_div_iff_of_pos_right hN).2 (by linarith [ht.2])⟩
  have key := disjoint_segment_of_forall_ne
    (P := fun t => c (((k : ℝ) + t) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)))
    (Q := fun t => c (((l : ℝ) + t) / N) - cellOf (c (((l : ℝ) + 1 / 2) / N)))
    (by fun_prop) (by fun_prop)
    (fun t ht => h.sub_cellOf_mem_Icc k (harc k t ht))
    (fun t ht => h.sub_cellOf_mem_Icc l (harc l t ht))
    (fun t ht t' ht' => h.arc_ne_arc hkl ht ht')
    (by simpa using ha.symm) ha'.symm (by simpa using hb.symm) hb'.symm haI haI' hbI hbI'
    hna hna' hside
  simpa using key

end Skein.Punctured
