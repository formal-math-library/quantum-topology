/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Gaps on the parameter circles of a family of bands

A family of closed bands is parametrised by circles of length `1`.  Suppose that finitely many
closed intervals `[ext l, ent l]` of the parameter lines, the *gaps*, are given, the `l`-th one
on the band `iW l`, pairwise disjoint modulo `1` on each band.  Between the gaps of a band the
parameter circle is cut into arcs: the `j`-th arc begins at `ent j`, the end of the gap `j`, and
ends at the beginning of the next gap of the same band.  This file gives the length of the
arcs and shows that they are pairwise disjoint, that every gap begins where an arc ends, and
that the arcs cover the complement of the open gaps.

## Main definitions

* `Skein.RelKauffmanCylinder.IsGapFamily`: the intervals `[ext l, ent l]` are pairwise disjoint
  modulo `1` on each band.
* `Skein.RelKauffmanCylinder.arcLen`: the length of the arc after a gap.

## Main results

* `Skein.RelKauffmanCylinder.IsGapFamily.not_gap_lt`: no gap meets the inside of an arc.
* `Skein.RelKauffmanCylinder.IsGapFamily.arc_disjoint`: the arcs are pairwise disjoint.
* `Skein.RelKauffmanCylinder.IsGapFamily.exists_add_arcLen_eq_exit`: every gap follows an arc.
* `Skein.RelKauffmanCylinder.IsGapFamily.exists_mem_arc`: the arcs cover the complement of the
  open gaps on the bands with a gap.
-/

namespace Skein

namespace RelKauffmanCylinder

variable {n k : ℕ}

/-- The closed intervals `[ext l, ent l]` of the parameter line of the band `iW l` are *gaps*,
pairwise disjoint modulo `1` on each band: every interval is nondegenerate, and the end `ent j`
of a gap lies in no translate by an integer `m` of a gap `[ext l, ent l]` of the same band,
except in its own gap for `m = 0`. -/
structure IsGapFamily (iW : Fin n → Fin k) (ent ext : Fin n → ℝ) : Prop where
  /-- The gaps are nondegenerate intervals. -/
  lt : ∀ l, ext l < ent l
  /-- The end of a gap lies in no other gap of the same band, modulo `1`. -/
  sep : ∀ l j (m : ℤ), iW l = iW j → ext l + m ≤ ent j → ent j ≤ ent l + m → l = j ∧ m = 0

/-- The set of the gaps of the band of the gap `j` is nonempty. -/
theorem nonempty_filter_eq (iW : Fin n → Fin k) (j : Fin n) :
    (Finset.univ.filter fun j' => iW j' = iW j).Nonempty :=
  ⟨j, by simp⟩

/-- The length of the arc after the gap `j`: the distance from the end `ent j` of the gap to the
beginning of the next gap of the same band, that is the least of the fractional parts of
`ext j' - ent j` over the gaps `j'` of the band `iW j`. -/
noncomputable def arcLen (iW : Fin n → Fin k) (ent ext : Fin n → ℝ) (j : Fin n) : ℝ :=
  (Finset.univ.filter fun j' => iW j' = iW j).inf' (nonempty_filter_eq iW j)
    fun j' => Int.fract (ext j' - ent j)

variable {iW : Fin n → Fin k} {ent ext : Fin n → ℝ}

/-- The fractional part of a nonnegative real number is at most the number. -/
theorem fract_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Int.fract x ≤ x := by
  have h : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx
  rw [Int.fract]
  linarith

/-- The arc after the gap `j` ends at the beginning of a gap of the same band. -/
theorem exists_add_arcLen_eq (iW : Fin n → Fin k) (ent ext : Fin n → ℝ) (j : Fin n) :
    ∃ (j' : Fin n) (m : ℤ), iW j' = iW j ∧ ent j + arcLen iW ent ext j = ext j' + m := by
  obtain ⟨j', hj', he⟩ := Finset.exists_mem_eq_inf' (nonempty_filter_eq iW j)
    (fun j' => Int.fract (ext j' - ent j))
  refine ⟨j', -⌊ext j' - ent j⌋, (Finset.mem_filter.mp hj').2, ?_⟩
  rw [arcLen, he, Int.fract]
  push_cast
  ring

/-- The length of the arc after the gap `j` is at most each of the fractional parts of which it
is the least. -/
theorem arcLen_le_fract {j l : Fin n} (hl : iW l = iW j) :
    arcLen iW ent ext j ≤ Int.fract (ext l - ent j) := by
  unfold arcLen
  exact Finset.inf'_le (fun j' => Int.fract (ext j' - ent j))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

/-- The arc after the gap `j` ends at the latest where a given gap of the same band begins. -/
theorem arcLen_le {j l : Fin n} (hl : iW l = iW j) (m : ℤ) (hm : ent j ≤ ext l + m) :
    arcLen iW ent ext j ≤ ext l + m - ent j := by
  have h1 : arcLen iW ent ext j ≤ Int.fract (ext l - ent j) :=
    arcLen_le_fract hl
  have h2 : Int.fract (ext l - ent j) = Int.fract (ext l + m - ent j) := by
    rw [show ext l + m - ent j = ext l - ent j + m by ring, Int.fract_add_intCast]
  have h3 : Int.fract (ext l + m - ent j) ≤ ext l + m - ent j :=
    fract_le_of_nonneg (by linarith)
  linarith

/-- The arcs are shorter than the parameter circle. -/
theorem arcLen_lt_one (iW : Fin n → Fin k) (ent ext : Fin n → ℝ) (j : Fin n) :
    arcLen iW ent ext j < 1 :=
  lt_of_le_of_lt (arcLen_le_fract rfl) (Int.fract_lt_one _)

namespace IsGapFamily

/-- The arcs have positive length. -/
theorem arcLen_pos (h : IsGapFamily iW ent ext) (j : Fin n) : 0 < arcLen iW ent ext j := by
  rw [arcLen, Finset.lt_inf'_iff]
  intro j' hj'
  have hj : iW j' = iW j := (Finset.mem_filter.mp hj').2
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0.symm
  obtain ⟨rfl, hz0⟩ := h.sep j' j (-z) hj (by push_cast; linarith)
    (by push_cast; linarith [h.lt j'])
  have hz1 : (z : ℝ) = 0 := by exact_mod_cast neg_eq_zero.mp hz0
  linarith [h.lt j']

/-- No gap of the band meets the inside of the arc after the gap `j`. -/
theorem not_gap_lt (h : IsGapFamily iW ent ext) {j l : Fin n} (hl : iW l = iW j) (m : ℤ)
    (h1 : ext l + m < ent j + arcLen iW ent ext j) (h2 : ent j < ent l + m) : False := by
  rcases lt_or_ge (ent j) (ext l + m) with h3 | h3
  · have := arcLen_le hl m h3.le
    linarith
  · obtain ⟨rfl, hm⟩ := h.sep l j m hl h3 h2.le
    have hm1 : (m : ℝ) = 0 := by exact_mod_cast hm
    linarith

/-- The arcs are pairwise disjoint modulo `1`, and no arc meets a translate of itself. -/
theorem arc_disjoint (h : IsGapFamily iW ent ext) {j j' : Fin n} (hj : iW j = iW j') {u : ℝ}
    {m : ℤ} (h1 : ent j ≤ u) (h2 : u ≤ ent j + arcLen iW ent ext j) (h3 : ent j' ≤ u + m)
    (h4 : u + m ≤ ent j' + arcLen iW ent ext j') : j = j' ∧ m = 0 := by
  rcases lt_trichotomy (ent j + m) (ent j') with h5 | h5 | h5
  · exact (h.not_gap_lt hj.symm (-m) (by push_cast; linarith [h.lt j'])
      (by push_cast; linarith)).elim
  · exact h.sep j j' m hj (by linarith [h.lt j]) h5.ge
  · exact (h.not_gap_lt hj m (by linarith [h.lt j]) h5).elim

/-- Every gap begins where an arc of the same band ends. -/
theorem exists_add_arcLen_eq_exit (h : IsGapFamily iW ent ext) (l : Fin n) :
    ∃ (j : Fin n) (m : ℤ), iW j = iW l ∧ ent j + arcLen iW ent ext j = ext l + m := by
  choose ν μ hν hμ using exists_add_arcLen_eq iW ent ext
  have hinj : Function.Injective ν := by
    intro j₁ j₂ h12
    have e1 := hμ j₁
    have e2 := hμ j₂
    rw [← h12] at e2
    have hi : iW j₁ = iW j₂ := (hν j₁).symm.trans (by rw [h12]; exact hν j₂)
    exact (h.arc_disjoint (u := ent j₁ + arcLen iW ent ext j₁) (m := μ j₂ - μ j₁) hi
      (by linarith [h.arcLen_pos j₁]) le_rfl (by push_cast; linarith [h.arcLen_pos j₂])
      (by push_cast; linarith)).1
  obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.mp hinj l
  exact ⟨j, μ j, (hν j).symm, hμ j⟩

/-- The arcs cover the complement of the open gaps: a parameter of a band with a gap which lies
in no open gap of the band lies, modulo `1`, in an arc of the band. -/
theorem exists_mem_arc (h : IsGapFamily iW ent ext) {i : Fin k} {s : ℝ} (hi : ∃ l, iW l = i)
    (hs : ∀ l (m : ℤ), iW l = i → ext l + m < s → s < ent l + m → False) :
    ∃ (j : Fin n) (m : ℤ), iW j = i ∧ ent j ≤ s + m ∧ s + m ≤ ent j + arcLen iW ent ext j := by
  obtain ⟨l₀, hl₀⟩ := hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => iW j = i)
    (fun j => Int.fract (s - ent j)) ⟨l₀, by simp [hl₀]⟩
  have hji : iW j = i := (Finset.mem_filter.mp hj).2
  have h8 : Int.fract (s - ent j) = s + ((-⌊s - ent j⌋ : ℤ) : ℝ) - ent j := by
    rw [Int.fract]
    push_cast
    ring
  refine ⟨j, -⌊s - ent j⌋, hji, ?_, ?_⟩
  · have := Int.fract_nonneg (s - ent j)
    linarith
  · by_contra hc
    rw [not_le] at hc
    obtain ⟨l', m', hl', he⟩ := exists_add_arcLen_eq iW ent ext j
    have hl'i : iW l' = i := hl'.trans hji
    rcases lt_or_ge (s + ((-⌊s - ent j⌋ : ℤ) : ℝ)) (ent l' + m') with h5 | h5
    · exact hs l' (m' - -⌊s - ent j⌋) hl'i (by push_cast at hc ⊢; linarith)
        (by push_cast at h5 ⊢; linarith)
    · have h6 : Int.fract (s - ent l') ≤ s + ((-⌊s - ent j⌋ : ℤ) : ℝ) - (ent l' + m') := by
        have h9 : Int.fract (s - ent l') =
            Int.fract (s + ((-⌊s - ent j⌋ : ℤ) : ℝ) - (ent l' + m')) := by
          rw [show s + ((-⌊s - ent j⌋ : ℤ) : ℝ) - (ent l' + m') =
            s - ent l' + ((-⌊s - ent j⌋ - m' : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
        rw [h9]
        exact fract_le_of_nonneg (by linarith)
      have h7 := hmin l' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'i⟩)
      linarith [h.lt l', h.arcLen_pos j]

end IsGapFamily

end RelKauffmanCylinder

end Skein
