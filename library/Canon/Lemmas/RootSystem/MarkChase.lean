/-
The chase of the marks: an indecomposable generalized Cartan matrix with a vector of marks, all
at least `2`, that solves `m · a = e_j` with `m j = 2`, is of type `E₈`, `F₄` or `G₂`.
-/
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The chase of the marks

Let `a` be a generalized Cartan matrix on a finite index type `I` (diagonal `2`, other entries
nonpositive, `a i l = 0 ↔ a l i = 0`) which is indecomposable, and let `m : I → ℤ` be a vector
with `∑ i, m i * a i l = δ_{l j}` for all `l`, all of whose entries are at least `2`, with
`m j = 2`.  Then `a` is, up to a bijection of `I` with `Fin 8`, `Fin 4` or `Fin 2`, the Cartan
matrix `E₈`, `F₄` or `G₂` of Mathlib, and `j` is the node `8` of `E₈` (Bourbaki), the node `1`
of `F₄` or the first node of `G₂`.

This is the situation of the coroot `β^∨ = ∑ i, m i α_i^∨` of the highest root or of the highest
short root `β` of an indecomposable Cartan datum of finite type when no mark `m i` is `1`: then
`β` is the fundamental weight `ϖ_j`, and `⟨α_l, β^∨⟩ = δ_{l j}`.

## Proof

The equation at `l` reads `2 m_l = δ_{l j} + ∑_{i ≠ l} m_i |a_{i l}|`.  Starting from `u_0 = j` one
finds a chain `u_0, u_1, …, u_n` with marks `2, 3, …, n + 2`, joined by single bonds, in which
`u_i` for `i < n` has no other neighbours (`Matrix.IsMarkChain`).  The equation at `u_n`, with
`b = |a_{u_{n-1} u_n}|`, leaves `2 (n + 2) - (n + 1) b` for the other neighbours of `u_n`, each of
which has a mark at least `(n + 2) / 2`:

* `b = 3` forces `n = 1` and no other neighbour: `G₂`;
* `b = 2` leaves `2`, a single neighbour of mark `2`, whose own equation forces `n = 2`: `F₄`;
* `b = 1` leaves `n + 3`: either one neighbour of mark `n + 3` joined by a single bond, and the
  chain grows, or two neighbours of marks `(n + 2) / 2` and `(n + 4) / 2`, the first a leaf and
  the second with one more neighbour of mark `2`, which forces `n = 4`: `E₈`.

The marks along the chain are distinct and `I` is finite, so the chain cannot grow for ever.

## Main results

* `Matrix.exists_equiv_E₈_or_F₄_or_G₂_of_marks`: the statement above.
* `Matrix.exists_equiv_and_marks_eq_of_marks`: the same with the values of the marks, which are
  `(2, 3, 4, 6, 5, 4, 3, 2)`, `(2, 3, 4, 2)` and `(2, 3)` in the labelling of Mathlib.
-/

open Finset

namespace Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A vector of marks `m` for the generalized Cartan matrix `a`, based at the node `j`: the
matrix has diagonal `2`, nonpositive entries off the diagonal and `a i l = 0 → a l i = 0`; the
marks are at least `2`, the mark of `j` is `2`, and `∑ i, m i * a i l` is `1` for `l = j` and `0`
otherwise. -/
structure IsMarkVector (a : Matrix I I ℤ) (m : I → ℤ) (j : I) : Prop where
  /-- The diagonal entries are `2`. -/
  diag : ∀ i, a i i = 2
  /-- The entries off the diagonal are nonpositive. -/
  nonpos : ∀ i l, i ≠ l → a i l ≤ 0
  /-- The zero entries are symmetric. -/
  zero : ∀ i l, a i l = 0 → a l i = 0
  /-- The marks are at least `2`. -/
  two_le : ∀ i, 2 ≤ m i
  /-- The mark of the base node is `2`. -/
  base : m j = 2
  /-- The marks solve `m · a = e_j`. -/
  sum_eq : ∀ l, ∑ i, m i * a i l = if l = j then 1 else 0

namespace IsMarkVector

variable {a : Matrix I I ℤ} {m : I → ℤ} {j : I} (H : a.IsMarkVector m j)

include H

/-- The equation of the marks at the column `l`: the weighted sum of the marks of the
neighbours of `l` is `2 m_l - δ_{l j}`. -/
theorem sum_erase (l : I) :
    ∑ i ∈ univ.erase l, m i * -a i l = 2 * m l - if l = j then 1 else 0 := by
  have h := H.sum_eq l
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), H.diag] at h
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

theorem one_le_neg {y l : I} (hyl : y ≠ l) (h : a y l ≠ 0) : 1 ≤ -a y l := by
  have := H.nonpos y l hyl
  omega

theorem ne_zero_symm {y l : I} (h : a y l ≠ 0) : a l y ≠ 0 := fun h0 => h (H.zero _ _ h0)

theorem term_nonneg {i l : I} (hil : i ≠ l) : 0 ≤ m i * -a i l :=
  mul_nonneg (by linarith [H.two_le i]) (by linarith [H.nonpos i l hil])

theorem le_term {y l : I} (hyl : y ≠ l) (h : a y l ≠ 0) : m y ≤ m y * -a y l := by
  have h1 := H.one_le_neg hyl h
  have h2 := H.two_le y
  nlinarith

/-- The neighbours in a set `s` contribute at most `2 m_l - δ_{l j}` to the equation at `l`. -/
theorem sum_le {l : I} {s : Finset I} (hl : l ∉ s) :
    ∑ i ∈ s, m i * -a i l ≤ 2 * m l - if l = j then 1 else 0 := by
  rw [← H.sum_erase l]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
  · exact Finset.mem_erase.2 ⟨fun h => hl (h ▸ hi), Finset.mem_univ i⟩
  · exact H.term_nonneg (Finset.ne_of_mem_erase hi)

/-- If the neighbours in `s` exhaust the equation at `l`, then `l` has no other neighbour. -/
theorem eq_zero_of_sum_eq {l : I} {s : Finset I} (hl : l ∉ s)
    (h : ∑ i ∈ s, m i * -a i l = 2 * m l - if l = j then 1 else 0) {y : I} (hyl : y ≠ l)
    (hy : y ∉ s) : a y l = 0 := by
  by_contra h0
  have h1 := H.sum_le (l := l) (s := insert y s) (by simp [hl, hyl.symm])
  rw [Finset.sum_insert hy] at h1
  have h2 := H.le_term hyl h0
  have h3 := H.two_le y
  linarith

/-- If the neighbours in `s` do not exhaust the equation at `l`, then `l` has another
neighbour. -/
theorem exists_ne_zero_of_sum_lt {l : I} {s : Finset I} (hl : l ∉ s)
    (h : ∑ i ∈ s, m i * -a i l < 2 * m l - if l = j then 1 else 0) :
    ∃ y, y ≠ l ∧ y ∉ s ∧ a y l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ i ∈ s, m i * -a i l = ∑ i ∈ univ.erase l, m i * -a i l := by
    refine Finset.sum_subset (fun i hi => ?_) fun i hi his => ?_
    · exact Finset.mem_erase.2 ⟨fun h => hl (h ▸ hi), Finset.mem_univ i⟩
    · rw [hcon i (Finset.ne_of_mem_erase hi) his]
      simp
  rw [h1, H.sum_erase] at h
  exact lt_irrefl _ h

/-- The equation at `l` cannot be short of `1`: a further neighbour contributes at least `2`. -/
theorem false_of_sum_eq_sub_one {l : I} {s : Finset I} (hl : l ∉ s)
    (h : ∑ i ∈ s, m i * -a i l = (2 * m l - if l = j then 1 else 0) - 1) : False := by
  obtain ⟨y, hyl, hys, hy⟩ := H.exists_ne_zero_of_sum_lt hl (by linarith)
  have h1 := H.sum_le (l := l) (s := insert y s) (by simp [hl, hyl.symm])
  rw [Finset.sum_insert hys, h] at h1
  have h2 := H.le_term hyl hy
  have h3 := H.two_le y
  linarith

/-- If the equation at `v` is short of `2`, the rest is one neighbour of mark `2` joined by a
single bond. -/
theorem exists_of_sum_eq_sub_two {v : I} {s : Finset I} (hv : v ∉ s)
    (hs : ∑ i ∈ s, m i * -a i v = (2 * m v - if v = j then 1 else 0) - 2) :
    ∃ x, x ≠ v ∧ x ∉ s ∧ m x = 2 ∧ a x v = -1 ∧ ∀ y, y ≠ v → y ∉ s → y ≠ x → a y v = 0 := by
  obtain ⟨x, hxv, hxs, hx⟩ := H.exists_ne_zero_of_sum_lt hv (by linarith)
  have hvx : v ∉ insert x s := by simp [hv, hxv.symm]
  have h1 := H.sum_le hvx
  rw [Finset.sum_insert hxs, hs] at h1
  have h2 := H.two_le x
  have h3 := H.one_le_neg hxv hx
  have h4 : m x * -a x v = 2 := by nlinarith
  have h5 : -a x v = 1 := by nlinarith
  have h6 : m x = 2 := by rw [h5] at h4; linarith
  refine ⟨x, hxv, hxs, h6, by omega, fun y hyv hys hyx => ?_⟩
  exact H.eq_zero_of_sum_eq hvx (by rw [Finset.sum_insert hxs, hs, h4]; ring) hyv
    (by simp [hyx, hys])

/-- Adjacent nodes have marks within a factor `2` of each other. -/
theorem le_two_mul {x v : I} (hxv : x ≠ v) (h : a x v ≠ 0) : m v ≤ 2 * m x := by
  have h1 := H.sum_le (l := x) (s := {v}) (by simpa using hxv)
  rw [Finset.sum_singleton] at h1
  have h2 := H.le_term hxv.symm (H.ne_zero_symm h)
  split_ifs at h1 <;> linarith

/-- A node `x` adjacent to a node `v` of larger mark is joined to it by a bond with
`a v x = -1`. -/
theorem eq_neg_one {x v : I} (hxv : x ≠ v) (h : a x v ≠ 0) (hlt : m x < m v) : a v x = -1 := by
  have h1 := H.sum_le (l := x) (s := {v}) (by simpa using hxv)
  rw [Finset.sum_singleton] at h1
  have h2 := H.one_le_neg hxv.symm (H.ne_zero_symm h)
  have h3 := H.two_le v
  by_contra hne
  have h4 : 2 ≤ -a v x := by omega
  have h5 : 2 * m v ≤ m v * -a v x := by nlinarith
  split_ifs at h1 <;> linarith

/-- The node `v` has a neighbour `p` joined by a double bond `a p v = -2`, all other
neighbours being counted in `s`, so that the equation at `v` is short of `2`: then `v` has mark
`4` and one more neighbour `x`, a leaf of mark `2` joined by a single bond. -/
theorem exists_of_sum_eq_sub_two_of_three_le {v : I} {s : Finset I} (hv : v ∉ s)
    (hM : 3 ≤ m v)
    (hs : ∑ i ∈ s, m i * -a i v = (2 * m v - if v = j then 1 else 0) - 2)
    (hj : ∀ x, x ≠ v → x ∉ s → a x v ≠ 0 → x ≠ j) :
    m v = 4 ∧ ∃ x, x ≠ v ∧ x ∉ s ∧ x ≠ j ∧ m x = 2 ∧ a x v = -1 ∧ a v x = -1 ∧
      (∀ y, y ≠ v → y ∉ s → y ≠ x → a y v = 0) ∧ ∀ y, y ≠ x → y ≠ v → a y x = 0 := by
  obtain ⟨x, hxv, hxs, hmx, hax, hcol⟩ := H.exists_of_sum_eq_sub_two hv hs
  have hx0 : a x v ≠ 0 := by rw [hax]; decide
  have hxj := hj x hxv hxs hx0
  have havx : a v x = -1 := H.eq_neg_one hxv hx0 (by linarith)
  have hxv' : x ∉ ({v} : Finset I) := by simpa using hxv
  have h1 := H.sum_le hxv'
  rw [Finset.sum_singleton, havx, if_neg hxj, hmx] at h1
  have hsum : ∑ i ∈ ({v} : Finset I), m i * -a i x = m v := by
    rw [Finset.sum_singleton, havx]; ring
  rcases (by omega : m v = 3 ∨ m v = 4) with h3 | h4
  · exact (H.false_of_sum_eq_sub_one hxv' (by rw [hsum, if_neg hxj, hmx, h3]; norm_num)).elim
  · refine ⟨h4, x, hxv, hxs, hxj, hmx, hax, havx, hcol, fun y hyx hyv => ?_⟩
    exact H.eq_zero_of_sum_eq hxv' (by rw [hsum, if_neg hxj, hmx, h4]; norm_num) hyx
      (by simpa using hyv)

/-- Two neighbours `x` and `y` of `v`, joined to `v` by single bonds, whose marks add up to
`m v + 1`, with `m x ≤ m y`: then `m v = 6`, `x` is a leaf of mark `3`, and `y` has mark `4`
and one more neighbour `z`, a leaf of mark `2` joined by a single bond. -/
theorem exists_of_add_eq_add_one {v x y : I} (hxv : x ≠ v) (hyv : y ≠ v) (hx : a x v ≠ 0)
    (hy : a y v ≠ 0) (hxj : x ≠ j) (hyj : y ≠ j) (hsum : m x + m y = m v + 1)
    (hle : m x ≤ m y) (hM : 3 ≤ m v) (hj : ∀ z, z ≠ y → z ≠ v → a z y ≠ 0 → z ≠ j) :
    m v = 6 ∧ m x = 3 ∧ m y = 4 ∧ a v x = -1 ∧ a v y = -1 ∧
      (∀ w, w ≠ x → w ≠ v → a w x = 0) ∧
      ∃ z, z ≠ y ∧ z ≠ v ∧ z ≠ j ∧ m z = 2 ∧ a z y = -1 ∧ a y z = -1 ∧
        (∀ w, w ≠ y → w ≠ v → w ≠ z → a w y = 0) ∧ ∀ w, w ≠ z → w ≠ y → a w z = 0 := by
  have hMx := H.le_two_mul hxv hx
  have hMy := H.le_two_mul hyv hy
  have havx : a v x = -1 := H.eq_neg_one hxv hx (by linarith)
  have havy : a v y = -1 := H.eq_neg_one hyv hy (by linarith)
  have hxv' : x ∉ ({v} : Finset I) := by simpa using hxv
  have hyv' : y ∉ ({v} : Finset I) := by simpa using hyv
  have hsx : ∑ i ∈ ({v} : Finset I), m i * -a i x = m v := by
    rw [Finset.sum_singleton, havx]; ring
  have hsy : ∑ i ∈ ({v} : Finset I), m i * -a i y = m v := by
    rw [Finset.sum_singleton, havy]; ring
  rcases (by omega : 2 * m x = m v ∨ 2 * m x = m v + 1) with h | h
  swap
  · exact (H.false_of_sum_eq_sub_one hxv' (by rw [hsx, if_neg hxj]; linarith)).elim
  have hcolx : ∀ w, w ≠ x → w ≠ v → a w x = 0 := fun w hwx hwv =>
    H.eq_zero_of_sum_eq hxv' (by rw [hsx, if_neg hxj]; linarith) hwx (by simpa using hwv)
  obtain ⟨z, hzy, hzv, hmz, hazy, hcoly⟩ :=
    H.exists_of_sum_eq_sub_two hyv' (by rw [hsy, if_neg hyj]; linarith)
  have hzv' : z ≠ v := by simpa using hzv
  have hz0 : a z y ≠ 0 := by rw [hazy]; decide
  have hzj := hj z hzy hzv' hz0
  have hayz : a y z = -1 := H.eq_neg_one hzy hz0 (by omega)
  have hzy' : z ∉ ({y} : Finset I) := by simpa using hzy
  have hsz : ∑ i ∈ ({y} : Finset I), m i * -a i z = m y := by
    rw [Finset.sum_singleton, hayz]; ring
  have h1 := H.sum_le hzy'
  rw [hsz, if_neg hzj, hmz] at h1
  rcases (by omega : m y = 3 ∨ m y = 4) with h3 | h4
  · exact (H.false_of_sum_eq_sub_one hzy' (by rw [hsz, if_neg hzj, hmz, h3]; norm_num)).elim
  · refine ⟨by omega, by omega, h4, havx, havy, hcolx, z, hzy, hzv', hzj, hmz, hazy, hayz,
      fun w h1 h2 h3 => hcoly w h1 (by simpa using h2) h3, fun w hwz hwy => ?_⟩
    exact H.eq_zero_of_sum_eq hzy' (by rw [hsz, if_neg hzj, hmz, h4]; norm_num) hwz
      (by simpa using hwy)

/-- The node `v` is joined to the neighbours counted in `s` in such a way that the equation at
`v` is short of `m v + 1`.  Then either `v` has exactly one more neighbour, of mark `m v + 1`
and joined by a single bond, or `m v = 6` and `v` has exactly two more neighbours: a leaf `x`
of mark `3` and a node `y` of mark `4` carrying a leaf `z` of mark `2`, all bonds single. -/
theorem exists_of_sum_eq_sub_add_one {v : I} {s : Finset I} (hv : v ∉ s)
    (hs : ∑ i ∈ s, m i * -a i v = (2 * m v - if v = j then 1 else 0) - (m v + 1))
    (hj : ∀ x, x ≠ v → x ∉ s → a x v ≠ 0 → x ≠ j)
    (hj' : ∀ x z, x ≠ v → x ∉ s → a x v ≠ 0 → z ≠ x → z ≠ v → a z x ≠ 0 → z ≠ j) :
    (∃ x, x ≠ v ∧ x ∉ s ∧ m x = m v + 1 ∧ a x v = -1 ∧
        ∀ y, y ≠ v → y ∉ s → y ≠ x → a y v = 0) ∨
      (m v = 6 ∧ ∃ x y z, x ≠ v ∧ x ∉ s ∧ y ≠ v ∧ y ∉ s ∧ x ≠ y ∧ z ≠ y ∧ z ≠ v ∧ z ≠ j ∧
        m x = 3 ∧ m y = 4 ∧ m z = 2 ∧ a x v = -1 ∧ a v x = -1 ∧ a y v = -1 ∧ a v y = -1 ∧
        a z y = -1 ∧ a y z = -1 ∧ (∀ w, w ≠ v → w ∉ s → w ≠ x → w ≠ y → a w v = 0) ∧
        (∀ w, w ≠ x → w ≠ v → a w x = 0) ∧ (∀ w, w ≠ y → w ≠ v → w ≠ z → a w y = 0) ∧
        ∀ w, w ≠ z → w ≠ y → a w z = 0) := by
  have hM := H.two_le v
  obtain ⟨x, hxv, hxs, hx⟩ := H.exists_ne_zero_of_sum_lt hv (by rw [hs]; linarith)
  have hxj := hj x hxv hxs hx
  have hMx := H.le_two_mul hxv hx
  have hcx := H.one_le_neg hxv hx
  have hmx := H.two_le x
  have hvx : v ∉ insert x s := by simp [hv, hxv.symm]
  have htx := H.sum_le hvx
  rw [Finset.sum_insert hxs, hs] at htx
  have htx' : m x * -a x v ≤ m v + 1 := by linarith
  rcases htx'.eq_or_lt with heq | hlt
  · -- one more neighbour
    have hothers : ∀ y, y ≠ v → y ∉ s → y ≠ x → a y v = 0 := fun y hyv hys hyx =>
      H.eq_zero_of_sum_eq hvx (by rw [Finset.sum_insert hxs, hs, heq]; ring) hyv
        (by simp [hyx, hys])
    rcases (by omega : -a x v = 1 ∨ 2 ≤ -a x v) with h1 | h2
    · left
      exact ⟨x, hxv, hxs, by rw [h1] at heq; linarith, by omega, hothers⟩
    · exfalso
      have hc2 : -a x v = 2 := by
        by_contra hne
        have h3 : 3 ≤ -a x v := by omega
        nlinarith
      have h2m : 2 * m x = m v + 1 := by rw [hc2] at heq; linarith
      have havx : a v x = -1 := H.eq_neg_one hxv hx (by linarith)
      have hxv' : x ∉ ({v} : Finset I) := by simpa using hxv
      exact H.false_of_sum_eq_sub_one hxv'
        (by rw [Finset.sum_singleton, havx, if_neg hxj]; linarith)
  · -- at least two more neighbours
    obtain ⟨y, hyv, hys, hy⟩ := H.exists_ne_zero_of_sum_lt hvx
      (by rw [Finset.sum_insert hxs, hs]; linarith)
    have hyx : y ≠ x := fun h => hys (h ▸ Finset.mem_insert_self _ _)
    have hys' : y ∉ s := fun h => hys (Finset.mem_insert_of_mem h)
    have hyj := hj y hyv hys' hy
    have hMy := H.le_two_mul hyv hy
    have hcy := H.one_le_neg hyv hy
    have hmy := H.two_le y
    have hvy : v ∉ insert y (insert x s) := by simp [hv, hxv.symm, hyv.symm]
    have hxy := H.sum_le hvy
    rw [Finset.sum_insert hys, Finset.sum_insert hxs, hs] at hxy
    have hxy' : m x * -a x v + m y * -a y v ≤ m v + 1 := by linarith
    have hlx := H.le_term hxv hx
    have hly := H.le_term hyv hy
    have hM3 : 3 ≤ m v := by linarith
    have heq2 : m x * -a x v + m y * -a y v = m v + 1 := by
      by_contra hne
      have hlt2 := lt_of_le_of_ne hxy' hne
      obtain ⟨w, hwv, hws, hw⟩ := H.exists_ne_zero_of_sum_lt hvy
        (by rw [Finset.sum_insert hys, Finset.sum_insert hxs, hs]; linarith)
      have hMw := H.le_two_mul hwv hw
      have hvw : v ∉ insert w (insert y (insert x s)) := by
        simp [hv, hxv.symm, hyv.symm, hwv.symm]
      have h3 := H.sum_le hvw
      rw [Finset.sum_insert hws, Finset.sum_insert hys, Finset.sum_insert hxs, hs] at h3
      have hlw := H.le_term hwv hw
      linarith
    have hcx1 : -a x v = 1 := by
      by_contra hne
      have h2 : 2 ≤ -a x v := by omega
      nlinarith
    have hcy1 : -a y v = 1 := by
      by_contra hne
      have h2 : 2 ≤ -a y v := by omega
      nlinarith
    have hsum : m x + m y = m v + 1 := by rw [hcx1, hcy1] at heq2; linarith
    have hothers : ∀ w, w ≠ v → w ∉ s → w ≠ x → w ≠ y → a w v = 0 :=
      fun w hwv hws hwx hwy => H.eq_zero_of_sum_eq hvy
        (by rw [Finset.sum_insert hys, Finset.sum_insert hxs, hs]; linarith) hwv
        (by simp [hwx, hwy, hws])
    right
    rcases le_total (m x) (m y) with hle | hle
    · obtain ⟨h6, h3, h4, havx, havy, hcolx, z, hzy, hzv, hzj, hmz, hazy, hayz, hcoly, hcolz⟩ :=
        H.exists_of_add_eq_add_one hxv hyv hx hy hxj hyj hsum hle hM3
          fun z hzy hzv hz => hj' y z hyv hys' hy hzy hzv hz
      exact ⟨h6, x, y, z, hxv, hxs, hyv, hys', hyx.symm, hzy, hzv, hzj, h3, h4, hmz, by omega,
        havx, by omega, havy, hazy, hayz, hothers, hcolx, hcoly, hcolz⟩
    · obtain ⟨h6, h3, h4, havy, havx, hcoly, z, hzx, hzv, hzj, hmz, hazx, haxz, hcolx, hcolz⟩ :=
        H.exists_of_add_eq_add_one hyv hxv hy hx hyj hxj (by linarith) hle hM3
          fun z hzx hzv hz => hj' x z hxv hxs hx hzx hzv hz
      exact ⟨h6, y, x, z, hyv, hys', hxv, hxs, hyx, hzx, hzv, hzj, h3, h4, hmz, by omega,
        havy, by omega, havx, hazx, haxz, fun w h1 h2 h3 h4 => hothers w h1 h2 h4 h3, hcoly,
        hcolx, hcolz⟩

end IsMarkVector

/-- A matrix `a` whose nonzero entries in the columns of an injective family `f` of nodes sit
at nodes of the family, where they agree with a matrix `M`, is `M` up to a bijection, if `a` is
indecomposable. -/
theorem exists_equiv_of_forall_ne_zero {a : Matrix I I ℤ} (h0 : ∀ i l, a i l = 0 → a l i = 0)
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℤ) (f : Fin n → I)
    (hf : Function.Injective f)
    (hcol : ∀ l y, a y (f l) ≠ 0 → ∃ i, y = f i ∧ M i l ≠ 0)
    (hval : ∀ i l, M i l ≠ 0 → a (f i) (f l) = M i l) :
    ∃ e : I ≃ Fin n, (∀ i, e (f i) = i) ∧ ∀ i l, a i l = M (e i) (e l) := by
  have hsurj : Function.Surjective f := by
    have hS := hconn (Finset.univ.image f) ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      fun i hi l hl => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
        by_contra hne
        obtain ⟨i', rfl, -⟩ := hcol k l fun h => hne (h0 _ _ h)
        exact hl (Finset.mem_image_of_mem f (Finset.mem_univ _))
    intro y
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hS ▸ Finset.mem_univ y)
    exact ⟨i, hi⟩
  let e := Equiv.ofBijective f ⟨hf, hsurj⟩
  have he : ∀ i, e.symm (f i) = i := fun i => e.symm_apply_apply i
  refine ⟨e.symm, he, fun i l => ?_⟩
  obtain ⟨i', rfl⟩ := hsurj i
  obtain ⟨l', rfl⟩ := hsurj l
  rw [he, he]
  by_cases hM : M i' l' = 0
  · rw [hM]
    by_contra hne
    obtain ⟨i'', hi'', hM''⟩ := hcol l' (f i') hne
    exact hM'' (hf hi'' ▸ hM)
  · exact hval i' l' hM

private theorem E₈_mark_aux : ∀ i l : Fin 8,
    (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) i = ![2, 3, 4, 6, 5, 4, 3, 2] l →
      i = l ∨ (i = 0 ∧ l = 7) ∨ (i = 7 ∧ l = 0) ∨ (i = 1 ∧ l = 6) ∨ (i = 6 ∧ l = 1) ∨
        (i = 2 ∧ l = 5) ∨ (i = 5 ∧ l = 2) := by
  decide

private theorem F₄_mark_aux : ∀ i l : Fin 4,
    (![2, 3, 4, 2] : Fin 4 → ℤ) i = ![2, 3, 4, 2] l →
      i = l ∨ (i = 0 ∧ l = 3) ∨ (i = 3 ∧ l = 0) := by
  decide

private theorem G₂_mark_aux : ∀ i l : Fin 2,
    (![2, 3] : Fin 2 → ℤ) i = ![2, 3] l → i = l := by
  decide

namespace IsMarkVector

variable {a : Matrix I I ℤ} {m : I → ℤ} {j : I} (H : a.IsMarkVector m j)

include H

/-- The diagram found by the chase in the case `E₈`: a chain `u₀, …, u₄` of marks `2, …, 6`,
and at `u₄` a leaf `x` of mark `3` and a branch `y`, `z` of marks `4`, `2`. -/
theorem exists_equiv_E₈
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    {z x y u₄ u₃ u₂ u₁ u₀ : I} (hmz : m z = 2) (hmx : m x = 3) (hmy : m y = 4)
    (hm₄ : m u₄ = 6) (hm₃ : m u₃ = 5) (hm₂ : m u₂ = 4) (hm₁ : m u₁ = 3) (hm₀ : m u₀ = 2)
    (hz₀ : z ≠ u₀) (hx₁ : x ≠ u₁) (hy₂ : y ≠ u₂)
    (cz : ∀ w, a w z ≠ 0 → w = z ∨ w = y) (cx : ∀ w, a w x ≠ 0 → w = x ∨ w = u₄)
    (cy : ∀ w, a w y ≠ 0 → w = y ∨ w = z ∨ w = u₄)
    (c₄ : ∀ w, a w u₄ ≠ 0 → w = u₄ ∨ w = x ∨ w = y ∨ w = u₃)
    (c₃ : ∀ w, a w u₃ ≠ 0 → w = u₃ ∨ w = u₄ ∨ w = u₂)
    (c₂ : ∀ w, a w u₂ ≠ 0 → w = u₂ ∨ w = u₃ ∨ w = u₁)
    (c₁ : ∀ w, a w u₁ ≠ 0 → w = u₁ ∨ w = u₂ ∨ w = u₀)
    (c₀ : ∀ w, a w u₀ ≠ 0 → w = u₀ ∨ w = u₁)
    (hzy : a z y = -1) (hyz : a y z = -1) (hx₄ : a x u₄ = -1) (h₄x : a u₄ x = -1)
    (hy₄ : a y u₄ = -1) (h₄y : a u₄ y = -1) (h₄₃ : a u₄ u₃ = -1) (h₃₄ : a u₃ u₄ = -1)
    (h₃₂ : a u₃ u₂ = -1) (h₂₃ : a u₂ u₃ = -1) (h₂₁ : a u₂ u₁ = -1) (h₁₂ : a u₁ u₂ = -1)
    (h₁₀ : a u₁ u₀ = -1) (h₀₁ : a u₀ u₁ = -1) :
    ∃ e : I ≃ Fin 8, e u₀ = 7 ∧ (∀ i l, a i l = CartanMatrix.E₈ (e i) (e l)) ∧
      ∀ i, m i = ![2, 3, 4, 6, 5, 4, 3, 2] (e i) := by
  let f : Fin 8 → I := ![z, x, y, u₄, u₃, u₂, u₁, u₀]
  have hμ : ∀ i, m (f i) = (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) i := by
    intro i
    fin_cases i
    exacts [hmz, hmx, hmy, hm₄, hm₃, hm₂, hm₁, hm₀]
  have hf : Function.Injective f := by
    intro i l hil
    rcases E₈_mark_aux i l (by rw [← hμ, ← hμ, hil]) with
      h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hil hz₀
    · exact absurd hil.symm hz₀
    · exact absurd hil hx₁
    · exact absurd hil.symm hx₁
    · exact absurd hil hy₂
    · exact absurd hil.symm hy₂
  have hcol : ∀ l w, a w (f l) ≠ 0 → ∃ i, w = f i ∧ CartanMatrix.E₈ i l ≠ 0 := by
    intro l w hw
    fin_cases l
    · rcases cz w hw with h | h
      exacts [⟨0, h, by decide⟩, ⟨2, h, by decide⟩]
    · rcases cx w hw with h | h
      exacts [⟨1, h, by decide⟩, ⟨3, h, by decide⟩]
    · rcases cy w hw with h | h | h
      exacts [⟨2, h, by decide⟩, ⟨0, h, by decide⟩, ⟨3, h, by decide⟩]
    · rcases c₄ w hw with h | h | h | h
      exacts [⟨3, h, by decide⟩, ⟨1, h, by decide⟩, ⟨2, h, by decide⟩, ⟨4, h, by decide⟩]
    · rcases c₃ w hw with h | h | h
      exacts [⟨4, h, by decide⟩, ⟨3, h, by decide⟩, ⟨5, h, by decide⟩]
    · rcases c₂ w hw with h | h | h
      exacts [⟨5, h, by decide⟩, ⟨4, h, by decide⟩, ⟨6, h, by decide⟩]
    · rcases c₁ w hw with h | h | h
      exacts [⟨6, h, by decide⟩, ⟨5, h, by decide⟩, ⟨7, h, by decide⟩]
    · rcases c₀ w hw with h | h
      exacts [⟨7, h, by decide⟩, ⟨6, h, by decide⟩]
  have hval : ∀ i l, CartanMatrix.E₈ i l ≠ 0 → a (f i) (f l) = CartanMatrix.E₈ i l := by
    intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | skip
    exacts [H.diag _, hzy, H.diag _, hx₄, hyz, H.diag _, hy₄, h₄x, h₄y, H.diag _, h₄₃, h₃₄,
      H.diag _, h₃₂, h₂₃, H.diag _, h₂₁, h₁₂, H.diag _, h₁₀, h₀₁, H.diag _]
  obtain ⟨e, he, hae⟩ :=
    exists_equiv_of_forall_ne_zero H.zero hconn CartanMatrix.E₈ f hf hcol hval
  exact ⟨e, he 7, hae, fun i => (congrArg m (e.injective (he (e i)))).symm.trans (hμ (e i))⟩

/-- The diagram found by the chase in the case `F₄`: a chain `u₀, u₁, u₂` of marks `2, 3, 4`
with a double bond between `u₁` and `u₂`, and a leaf `x` of mark `2` at `u₂`. -/
theorem exists_equiv_F₄
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    {x u₂ u₁ u₀ : I} (hmx : m x = 2) (hm₂ : m u₂ = 4) (hm₁ : m u₁ = 3) (hm₀ : m u₀ = 2)
    (hx₀ : x ≠ u₀) (cx : ∀ w, a w x ≠ 0 → w = x ∨ w = u₂)
    (c₂ : ∀ w, a w u₂ ≠ 0 → w = u₂ ∨ w = u₁ ∨ w = x)
    (c₁ : ∀ w, a w u₁ ≠ 0 → w = u₁ ∨ w = u₂ ∨ w = u₀)
    (c₀ : ∀ w, a w u₀ ≠ 0 → w = u₀ ∨ w = u₁)
    (hx₂ : a x u₂ = -1) (h₂x : a u₂ x = -1) (h₂₁ : a u₂ u₁ = -1) (h₁₂ : a u₁ u₂ = -2)
    (h₁₀ : a u₁ u₀ = -1) (h₀₁ : a u₀ u₁ = -1) :
    ∃ e : I ≃ Fin 4, e u₀ = 0 ∧ (∀ i l, a i l = CartanMatrix.F₄ (e i) (e l)) ∧
      ∀ i, m i = ![2, 3, 4, 2] (e i) := by
  let f : Fin 4 → I := ![u₀, u₁, u₂, x]
  have hμ : ∀ i, m (f i) = (![2, 3, 4, 2] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    exacts [hm₀, hm₁, hm₂, hmx]
  have hf : Function.Injective f := by
    intro i l hil
    rcases F₄_mark_aux i l (by rw [← hμ, ← hμ, hil]) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hil.symm hx₀
    · exact absurd hil hx₀
  have hcol : ∀ l w, a w (f l) ≠ 0 → ∃ i, w = f i ∧ CartanMatrix.F₄ i l ≠ 0 := by
    intro l w hw
    fin_cases l
    · rcases c₀ w hw with h | h
      exacts [⟨0, h, by decide⟩, ⟨1, h, by decide⟩]
    · rcases c₁ w hw with h | h | h
      exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩, ⟨0, h, by decide⟩]
    · rcases c₂ w hw with h | h | h
      exacts [⟨2, h, by decide⟩, ⟨1, h, by decide⟩, ⟨3, h, by decide⟩]
    · rcases cx w hw with h | h
      exacts [⟨3, h, by decide⟩, ⟨2, h, by decide⟩]
  have hval : ∀ i l, CartanMatrix.F₄ i l ≠ 0 → a (f i) (f l) = CartanMatrix.F₄ i l := by
    intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | skip
    exacts [H.diag _, h₀₁, h₁₀, H.diag _, h₁₂, h₂₁, H.diag _, h₂x, hx₂, H.diag _]
  obtain ⟨e, he, hae⟩ :=
    exists_equiv_of_forall_ne_zero H.zero hconn CartanMatrix.F₄ f hf hcol hval
  exact ⟨e, he 0, hae, fun i => (congrArg m (e.injective (he (e i)))).symm.trans (hμ (e i))⟩

/-- The diagram found by the chase in the case `G₂`: two nodes `u₀`, `u₁` of marks `2`, `3`
joined by a triple bond. -/
theorem exists_equiv_G₂
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    {u₁ u₀ : I} (hm₁ : m u₁ = 3) (hm₀ : m u₀ = 2)
    (c₁ : ∀ w, a w u₁ ≠ 0 → w = u₁ ∨ w = u₀) (c₀ : ∀ w, a w u₀ ≠ 0 → w = u₀ ∨ w = u₁)
    (h₁₀ : a u₁ u₀ = -1) (h₀₁ : a u₀ u₁ = -3) :
    ∃ e : I ≃ Fin 2, e u₀ = 0 ∧ (∀ i l, a i l = CartanMatrix.G₂ (e i) (e l)) ∧
      ∀ i, m i = ![2, 3] (e i) := by
  let f : Fin 2 → I := ![u₀, u₁]
  have hμ : ∀ i, m (f i) = (![2, 3] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    exacts [hm₀, hm₁]
  have hf : Function.Injective f := fun i l hil => G₂_mark_aux i l (by rw [← hμ, ← hμ, hil])
  have hcol : ∀ l w, a w (f l) ≠ 0 → ∃ i, w = f i ∧ CartanMatrix.G₂ i l ≠ 0 := by
    intro l w hw
    fin_cases l
    · rcases c₀ w hw with h | h
      exacts [⟨0, h, by decide⟩, ⟨1, h, by decide⟩]
    · rcases c₁ w hw with h | h
      exacts [⟨1, h, by decide⟩, ⟨0, h, by decide⟩]
  have hval : ∀ i l, CartanMatrix.G₂ i l ≠ 0 → a (f i) (f l) = CartanMatrix.G₂ i l := by
    intro i l h
    fin_cases i <;> fin_cases l
    exacts [H.diag _, h₀₁, h₁₀, H.diag _]
  obtain ⟨e, he, hae⟩ :=
    exists_equiv_of_forall_ne_zero H.zero hconn CartanMatrix.G₂ f hf hcol hval
  exact ⟨e, he 0, hae, fun i => (congrArg m (e.injective (he (e i)))).symm.trans (hμ (e i))⟩

end IsMarkVector

/-- A chain `u 0 = j, u 1, …, u n` of nodes with marks `2, 3, …, n + 2`, consecutive nodes being
joined by single bonds, in which the nodes before `u n` have no further neighbours. -/
structure IsMarkChain (a : Matrix I I ℤ) (m : I → ℤ) (j : I) (u : ℕ → I) (n : ℕ) : Prop where
  /-- The chain starts at the base node. -/
  zero : u 0 = j
  /-- The marks along the chain are `2, 3, …, n + 2`. -/
  mark : ∀ i ≤ n, m (u i) = i + 2
  /-- The entry of a node of the chain in the column of its predecessor is `-1`. -/
  down : ∀ i < n, a (u (i + 1)) (u i) = -1
  /-- The entry of a node of the chain before `u (n - 1)` in the column of its successor is
  `-1`. -/
  up : ∀ i, i + 1 < n → a (u i) (u (i + 1)) = -1
  /-- The neighbours of a node of the chain before `u n` are its predecessor and its
  successor. -/
  col : ∀ i < n, ∀ y, a y (u i) ≠ 0 → y = u i ∨ y = u (i + 1) ∨ (1 ≤ i ∧ y = u (i - 1))

namespace IsMarkChain

variable {a : Matrix I I ℤ} {m : I → ℤ} {j : I} {u : ℕ → I} {n : ℕ}
  (hu : IsMarkChain a m j u n)

include hu

omit [Fintype I] [DecidableEq I] in
theorem eq_of_eq {i i' : ℕ} (hi : i ≤ n) (hi' : i' ≤ n) (h : u i = u i') : i = i' := by
  have h1 := hu.mark i hi
  have h2 := hu.mark i' hi'
  rw [h] at h1
  omega

omit [DecidableEq I] in
/-- A chain has at most as many nodes as the index type. -/
theorem succ_le_card : n + 1 ≤ Fintype.card I := by
  have h : (Finset.range (n + 1)).card ≤ (Finset.univ : Finset I).card :=
    Finset.card_le_card_of_injOn u (fun i _ => Finset.mem_univ _) fun i hi i' hi' h =>
      hu.eq_of_eq (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hi') h
  simpa using h

/-- A neighbour of the last node of a chain is not a node of the chain before its
predecessor. -/
theorem ne_of_ne_zero (H : a.IsMarkVector m j) {x : I} (hx : a x (u n) ≠ 0) {i : ℕ}
    (hi : i + 1 < n) : x ≠ u i := by
  rintro rfl
  rcases hu.col i (by omega) (u n) (H.ne_zero_symm hx) with h | h | ⟨-, h⟩
  · exact absurd (hu.eq_of_eq le_rfl (by omega) h) (by omega)
  · exact absurd (hu.eq_of_eq le_rfl (by omega) h) (by omega)
  · exact absurd (hu.eq_of_eq le_rfl (by omega) h) (by omega)

omit [Fintype I] [DecidableEq I] in
/-- A chain grows by a node `x` of mark `n + 3` which is, with the predecessor of `u n`, the
only neighbour of `u n`. -/
theorem update {x : I} (hmx : m x = n + 3) (hax : a x (u n) = -1)
    (hup : ∀ k, n = k + 1 → a (u k) (u (k + 1)) = -1)
    (hcol : ∀ y, a y (u n) ≠ 0 → y = u n ∨ y = x ∨ (1 ≤ n ∧ y = u (n - 1))) :
    IsMarkChain a m j (Function.update u (n + 1) x) (n + 1) := by
  have hu' : ∀ i ≤ n, Function.update u (n + 1) x i = u i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have hx' : Function.update u (n + 1) x (n + 1) = x := Function.update_self ..
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi y hy => ?_⟩
  · rw [hu' 0 (Nat.zero_le n)]
    exact hu.zero
  · rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [hu' i (by omega)]
      exact hu.mark i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [hx', hmx]
      push_cast
      ring
  · rcases Nat.lt_or_ge i n with h | h
    · rw [hu' i (by omega), hu' (i + 1) (by omega)]
      exact hu.down i h
    · obtain rfl : i = n := by omega
      rw [hx', hu' i le_rfl]
      exact hax
  · rw [hu' i (by omega), hu' (i + 1) (by omega)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact hu.up i h
    · exact hup i (by omega)
  · rcases Nat.lt_or_ge i n with h | h
    · rw [hu' i (by omega)] at hy
      rw [hu' i (by omega), hu' (i + 1) (by omega), hu' (i - 1) (by omega)]
      exact hu.col i h y hy
    · obtain rfl : i = n := by omega
      rw [hu' i le_rfl] at hy
      rw [hu' i le_rfl, hx', hu' (i - 1) (by omega)]
      exact hcol y hy

/-- The step of the chase: a chain grows by one node, or the matrix is `E₈`, `F₄` or `G₂`. -/
theorem exists_update_or (H : a.IsMarkVector m j)
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ) :
    (∃ x, IsMarkChain a m j (Function.update u (n + 1) x) (n + 1)) ∨
      (∃ e : I ≃ Fin 8, e j = 7 ∧ (∀ i l, a i l = CartanMatrix.E₈ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 6, 5, 4, 3, 2] (e i)) ∨
      (∃ e : I ≃ Fin 4, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.F₄ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 2] (e i)) ∨
      ∃ e : I ≃ Fin 2, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.G₂ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3] (e i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the base node
    have h0 : u 0 = j := hu.zero
    have hs : ∑ i ∈ (∅ : Finset I), m i * -a i (u 0) =
        (2 * m (u 0) - if u 0 = j then 1 else 0) - (m (u 0) + 1) := by
      rw [Finset.sum_empty, if_pos h0, h0, H.base]
      norm_num
    rcases H.exists_of_sum_eq_sub_add_one (Finset.notMem_empty _) hs
        (fun x hxv _ _ => h0 ▸ hxv) (fun x z _ _ _ _ hzv _ => h0 ▸ hzv) with
      ⟨x, hxv, -, hmx, hax, hcol⟩ | ⟨h6, -⟩
    · left
      refine ⟨x, hu.update (by rw [hmx, h0, H.base]; norm_num) hax
        (fun k hk => absurd hk (by omega)) fun y hy => ?_⟩
      by_cases hyv : y = u 0
      · exact Or.inl hyv
      · by_cases hyx : y = x
        · exact Or.inr (Or.inl hyx)
        · exact absurd (hcol y hyv (Finset.notMem_empty _) hyx) hy
    · rw [h0, H.base] at h6
      norm_num at h6
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmp : m (u k) = k + 2 := hu.mark k (by omega)
    have hmv : m (u (k + 1)) = k + 3 := by
      rw [hu.mark (k + 1) le_rfl]
      push_cast
      ring
    have hpv : u k ≠ u (k + 1) := fun h => absurd (hu.eq_of_eq (by omega) le_rfl h) (by omega)
    have hap : a (u (k + 1)) (u k) = -1 := hu.down k (by omega)
    have hap0 : a (u (k + 1)) (u k) ≠ 0 := by rw [hap]; decide
    have hb := H.one_le_neg hpv (H.ne_zero_symm hap0)
    have hvj : u (k + 1) ≠ j := fun h => by
      rw [h, H.base] at hmv
      omega
    have hvp : u (k + 1) ∉ ({u k} : Finset I) := by simpa using hpv.symm
    have htp := H.sum_le hvp
    rw [Finset.sum_singleton, if_neg hvj, hmp, hmv] at htp
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    have hb3 : -a (u k) (u (k + 1)) ≤ 3 := by
      by_contra hne
      have h4 : 4 ≤ -a (u k) (u (k + 1)) := by omega
      nlinarith
    have hj : ∀ x, x ≠ u (k + 1) → x ∉ ({u k} : Finset I) → a x (u (k + 1)) ≠ 0 → x ≠ j := by
      intro x _ hxp hx
      rw [← hu.zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hxp
      · exact hu.ne_of_ne_zero H hx (by omega)
    have hj' : ∀ x z, x ≠ u (k + 1) → x ∉ ({u k} : Finset I) → a x (u (k + 1)) ≠ 0 → z ≠ x →
        z ≠ u (k + 1) → a z x ≠ 0 → z ≠ j := by
      intro x z hxv hxp hx hzx _ hz hzj
      have hz' : a x (u 0) ≠ 0 := by
        rw [hu.zero, ← hzj]
        exact H.ne_zero_symm hz
      rcases hu.col 0 (by omega) x hz' with h | h | ⟨h, -⟩
      · exact hzx (by rw [h, hu.zero, hzj])
      · rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
        · exact hxv h
        · exact hxp (by simpa using h)
        · exact hu.ne_of_ne_zero H hx (i := 1) (by omega) h
      · omega
    rcases (by omega : -a (u k) (u (k + 1)) = 1 ∨ -a (u k) (u (k + 1)) = 2 ∨
      -a (u k) (u (k + 1)) = 3) with hb1 | hb2 | hb3'
    · -- a single bond: the chain grows, or `E₈`
      have hs : ∑ i ∈ ({u k} : Finset I), m i * -a i (u (k + 1)) =
          (2 * m (u (k + 1)) - if u (k + 1) = j then 1 else 0) - (m (u (k + 1)) + 1) := by
        rw [Finset.sum_singleton, if_neg hvj, hmp, hmv, hb1]
        ring
      rcases H.exists_of_sum_eq_sub_add_one hvp hs hj hj' with
        ⟨x, hxv, hxp, hmx, hax, hcol⟩ |
        ⟨h6, x, y, z, hxv, hxp, hyv, hyp, hxy, hzy, hzv, hzj, hmx, hmy, hmz, hax, havx, hay,
          havy, hazy, hayz, cv, cx, cy, cz⟩
      · left
        refine ⟨x, hu.update (by rw [hmx, hmv]; push_cast; ring) hax (fun k' hk' => ?_)
          fun y hy => ?_⟩
        · obtain rfl : k' = k := by omega
          omega
        · by_cases hyv : y = u (k + 1)
          · exact Or.inl hyv
          · by_cases hyx : y = x
            · exact Or.inr (Or.inl hyx)
            · by_cases hyp : y = u k
              · exact Or.inr (Or.inr ⟨by omega, by simpa using hyp⟩)
              · exact absurd (hcol y hyv (by simpa using hyp) hyx) hy
      · right; left
        have hb1' : a (u k) (u (k + 1)) = -1 := by omega
        obtain rfl : k = 3 := by
          rw [hmv] at h6
          omega
        have hx0 : a x (u 4) ≠ 0 := by rw [hax]; decide
        have hy0 : a y (u 4) ≠ 0 := by rw [hay]; decide
        obtain ⟨e, he, hae, hme⟩ := H.exists_equiv_E₈ hconn (z := z) (x := x) (y := y) (u₄ := u 4)
          (u₃ := u 3) (u₂ := u 2) (u₁ := u 1) (u₀ := u 0) hmz hmx hmy
          (by rw [hu.mark 4 le_rfl]; norm_num) (by rw [hu.mark 3 (by omega)]; norm_num)
          (by rw [hu.mark 2 (by omega)]; norm_num) (by rw [hu.mark 1 (by omega)]; norm_num)
          (by rw [hu.mark 0 (by omega)]; norm_num) (by rw [hu.zero]; exact hzj)
          (hu.ne_of_ne_zero H hx0 (by omega)) (hu.ne_of_ne_zero H hy0 (by omega))
          (fun w hw => by
            by_cases h1 : w = z
            · exact Or.inl h1
            · by_cases h2 : w = y
              · exact Or.inr h2
              · exact absurd (cz w h1 h2) hw)
          (fun w hw => by
            by_cases h1 : w = x
            · exact Or.inl h1
            · by_cases h2 : w = u 4
              · exact Or.inr h2
              · exact absurd (cx w h1 h2) hw)
          (fun w hw => by
            by_cases h1 : w = y
            · exact Or.inl h1
            · by_cases h2 : w = z
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : w = u 4
                · exact Or.inr (Or.inr h3)
                · exact absurd (cy w h1 h3 h2) hw)
          (fun w hw => by
            by_cases h1 : w = u 4
            · exact Or.inl h1
            · by_cases h2 : w = x
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : w = y
                · exact Or.inr (Or.inr (Or.inl h3))
                · by_cases h4 : w = u 3
                  · exact Or.inr (Or.inr (Or.inr h4))
                  · exact absurd (cv w h1 (by simpa using h4) h2 h3) hw)
          (fun w hw => (hu.col 3 (by omega) w hw).imp_right (Or.imp_right And.right))
          (fun w hw => (hu.col 2 (by omega) w hw).imp_right (Or.imp_right And.right))
          (fun w hw => (hu.col 1 (by omega) w hw).imp_right (Or.imp_right And.right))
          (fun w hw => (hu.col 0 (by omega) w hw).imp_right
            (Or.elim · id fun h => absurd h.1 (by omega)))
          hazy hayz hax havx hay havy (hu.down 3 (by omega)) hb1' (hu.down 2 (by omega))
          (hu.up 2 (by omega)) (hu.down 1 (by omega)) (hu.up 1 (by omega))
          (hu.down 0 (by omega)) (hu.up 0 (by omega))
        exact ⟨e, hu.zero ▸ he, hae, hme⟩
    · -- a double bond: `F₄`
      have hs : ∑ i ∈ ({u k} : Finset I), m i * -a i (u (k + 1)) =
          (2 * m (u (k + 1)) - if u (k + 1) = j then 1 else 0) - 2 := by
        rw [Finset.sum_singleton, if_neg hvj, hmp, hmv, hb2]
        ring
      obtain ⟨h4, x, hxv, hxp, hxj, hmx, hax, havx, cv, cx⟩ :=
        H.exists_of_sum_eq_sub_two_of_three_le hvp (by rw [hmv]; omega) hs hj
      right; right; left
      have hb2' : a (u k) (u (k + 1)) = -2 := by omega
      obtain rfl : k = 1 := by
        rw [hmv] at h4
        omega
      obtain ⟨e, he, hae, hme⟩ := H.exists_equiv_F₄ hconn (x := x) (u₂ := u 2) (u₁ := u 1)
        (u₀ := u 0) hmx (by rw [hu.mark 2 le_rfl]; norm_num)
        (by rw [hu.mark 1 (by omega)]; norm_num) (by rw [hu.mark 0 (by omega)]; norm_num)
        (by rw [hu.zero]; exact hxj)
        (fun w hw => by
          by_cases h1 : w = x
          · exact Or.inl h1
          · by_cases h2 : w = u 2
            · exact Or.inr h2
            · exact absurd (cx w h1 h2) hw)
        (fun w hw => by
          by_cases h1 : w = u 2
          · exact Or.inl h1
          · by_cases h2 : w = u 1
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : w = x
              · exact Or.inr (Or.inr h3)
              · exact absurd (cv w h1 (by simpa using h2) h3) hw)
        (fun w hw => (hu.col 1 (by omega) w hw).imp_right (Or.imp_right And.right))
        (fun w hw => (hu.col 0 (by omega) w hw).imp_right
          (Or.elim · id fun h => absurd h.1 (by omega)))
        hax havx (hu.down 1 (by omega)) hb2' (hu.down 0 (by omega)) (hu.up 0 (by omega))
      exact ⟨e, hu.zero ▸ he, hae, hme⟩
    · -- a triple bond: `G₂`
      right; right; right
      have hb3'' : a (u k) (u (k + 1)) = -3 := by omega
      obtain rfl : k = 0 := by
        rw [hb3'] at htp
        omega
      have hs : ∑ i ∈ ({u 0} : Finset I), m i * -a i (u 1) =
          2 * m (u 1) - if u 1 = j then 1 else 0 := by
        rw [Finset.sum_singleton, if_neg hvj, hmp, hmv, hb3']
        norm_num
      obtain ⟨e, he, hae, hme⟩ := H.exists_equiv_G₂ hconn (u₁ := u 1) (u₀ := u 0)
        (by rw [hu.mark 1 le_rfl]; norm_num) (by rw [hu.mark 0 (by omega)]; norm_num)
        (fun w hw => by
          by_cases h1 : w = u 1
          · exact Or.inl h1
          · by_cases h2 : w = u 0
            · exact Or.inr h2
            · exact absurd (H.eq_zero_of_sum_eq hvp hs h1 (by simpa using h2)) hw)
        (fun w hw => (hu.col 0 (by omega) w hw).imp_right
          (Or.elim · id fun h => absurd h.1 (by omega)))
        hap hb3''
      exact ⟨e, hu.zero ▸ he, hae, hme⟩

end IsMarkChain

/-- **The chase of the marks**, with the marks.  Let `a` be an indecomposable generalized
Cartan matrix and `m` a vector of integers, all at least `2`, with `m j = 2` and
`∑ i, m i * a i l = δ_{l j}`.  Then, up to a bijection of the index types, `a` is the Cartan
matrix `E₈` with `j` its node `8` and `m = (2, 3, 4, 6, 5, 4, 3, 2)`, or `F₄` with `j` its
node `1` and `m = (2, 3, 4, 2)`, or `G₂` with `j` its first node and `m = (2, 3)`. -/
theorem exists_equiv_and_marks_eq_of_marks (a : Matrix I I ℤ) (ha : ∀ i, a i i = 2)
    (hn : ∀ i l, i ≠ l → a i l ≤ 0) (h0 : ∀ i l, a i l = 0 → a l i = 0)
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    (m : I → ℤ) (hm : ∀ i, 2 ≤ m i) (j : I) (hj : m j = 2)
    (heq : ∀ l, ∑ i, m i * a i l = if l = j then 1 else 0) :
    (∃ e : I ≃ Fin 8, e j = 7 ∧ (∀ i l, a i l = CartanMatrix.E₈ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 6, 5, 4, 3, 2] (e i)) ∨
      (∃ e : I ≃ Fin 4, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.F₄ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 2] (e i)) ∨
      ∃ e : I ≃ Fin 2, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.G₂ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3] (e i) := by
  have H : a.IsMarkVector m j := ⟨ha, hn, h0, hm, hj, heq⟩
  have key : ∀ (k n : ℕ) (u : ℕ → I), Fintype.card I ≤ n + k → IsMarkChain a m j u n →
      (∃ e : I ≃ Fin 8, e j = 7 ∧ (∀ i l, a i l = CartanMatrix.E₈ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 6, 5, 4, 3, 2] (e i)) ∨
      (∃ e : I ≃ Fin 4, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.F₄ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3, 4, 2] (e i)) ∨
      ∃ e : I ≃ Fin 2, e j = 0 ∧ (∀ i l, a i l = CartanMatrix.G₂ (e i) (e l)) ∧
        ∀ i, m i = ![2, 3] (e i) := by
    intro k
    induction k with
    | zero => exact fun n u hcard hu => absurd hu.succ_le_card (by omega)
    | succ k ih =>
      intro n u hcard hu
      rcases hu.exists_update_or H hconn with ⟨x, hx⟩ | h
      · exact ih (n + 1) _ (by omega) hx
      · exact h
  refine key (Fintype.card I) 0 (fun _ => j) (by omega) ⟨rfl, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [hj]
    norm_num
  all_goals omega

/-- **The chase of the marks.**  Let `a` be an indecomposable generalized Cartan matrix and `m`
a vector of integers, all at least `2`, with `m j = 2` and `∑ i, m i * a i l = δ_{l j}`.  Then
`a` is the Cartan matrix `E₈` with `j` its node `8`, or `F₄` with `j` its node `1`, or `G₂`
with `j` its first node, up to a bijection of the index types. -/
theorem exists_equiv_E₈_or_F₄_or_G₂_of_marks (a : Matrix I I ℤ) (ha : ∀ i, a i i = 2)
    (hn : ∀ i l, i ≠ l → a i l ≤ 0) (h0 : ∀ i l, a i l = 0 → a l i = 0)
    (hconn : ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ l ∉ S, a i l = 0) → S = Finset.univ)
    (m : I → ℤ) (hm : ∀ i, 2 ≤ m i) (j : I) (hj : m j = 2)
    (heq : ∀ l, ∑ i, m i * a i l = if l = j then 1 else 0) :
    (∃ e : I ≃ Fin 8, e j = 7 ∧ ∀ i l, a i l = CartanMatrix.E₈ (e i) (e l)) ∨
      (∃ e : I ≃ Fin 4, e j = 0 ∧ ∀ i l, a i l = CartanMatrix.F₄ (e i) (e l)) ∨
      ∃ e : I ≃ Fin 2, e j = 0 ∧ ∀ i l, a i l = CartanMatrix.G₂ (e i) (e l) :=
  (exists_equiv_and_marks_eq_of_marks a ha hn h0 hconn m hm j hj heq).imp
    (fun ⟨e, h1, h2, _⟩ => ⟨e, h1, h2⟩)
    (Or.imp (fun ⟨e, h1, h2, _⟩ => ⟨e, h1, h2⟩) fun ⟨e, h1, h2, _⟩ => ⟨e, h1, h2⟩)

/-! The three cases occur: the marks of the coroot of the highest (short) root of `E₈`, `F₄`
and `G₂` solve the equation. -/

example : ∀ l : Fin 8, ∑ i, (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) i * CartanMatrix.E₈ i l =
    if l = 7 then 1 else 0 := by
  decide

example : ∀ l : Fin 4, ∑ i, (![2, 3, 4, 2] : Fin 4 → ℤ) i * CartanMatrix.F₄ i l =
    if l = 0 then 1 else 0 := by
  decide

example : ∀ l : Fin 2, ∑ i, (![2, 3] : Fin 2 → ℤ) i * CartanMatrix.G₂ i l =
    if l = 0 then 1 else 0 := by
  decide

end Matrix
