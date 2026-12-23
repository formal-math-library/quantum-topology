/-
Tangles with straight ends, prolonged by half-lines.
-/
import Canon.FurtherTheorems.TangleMovie

/-!
# Prolonged tangles

A tangle with straight ends runs on outside its box along vertical half-lines.  The prolonged
curves are disjoint, embedded and regular.

## Main results

* `FurtherTheorems.TangleMovie.HasStraightEnds.curve_injective`: two points of the prolonged curves
  agree only if their parameters do.
* `FurtherTheorems.TangleMovie.HasStraightEnds.deriv_curve_ne_zero`: the velocity vanishes nowhere.
* `FurtherTheorems.TangleMovie.HasStraightEnds.abs_le_abs_arc`: the prolonged arcs leave every bounded
  set.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

variable {k l : ℕ} {T : TangleB k l}

/-- The curves of a tangle are smooth. -/
theorem contDiff_curve (T : TangleB k l) (i : Fin k ⊕ Fin l) : ContDiff ℝ ∞ (T.curve i) := by
  cases i with
  | inl i => exact T.arc_contDiff i
  | inr j => exact T.circle_contDiff j

/-- The point at the distance `r` from an end point on the half-line outside the box. -/
theorem sub_smul_inward {w h r : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.endLines w h) :
    p - r • inward p = (p.1, 0, if p.2.2 = 0 then -r else h + r) := by
  obtain ⟨-, -, hy, hz⟩ := hp
  by_cases h0 : p.2.2 = 0
  · simp [inward, h0, Prod.ext_iff, hy]
  · have hh : p.2.2 = h := hz.resolve_left h0
    rw [hh] at h0
    simp [inward, h0, Prod.ext_iff, hy, hh]

/-- A point of the box has a third coordinate between `0` and the height. -/
theorem arc_mem_Icc (T : TangleB k l) (i : Fin k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (T.arc i s).2.2 ∈ Icc 0 T.height := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · subst h0
    rcases (T.arc_zero_mem i).2.2.2 with h | h <;> rw [h]
    · exact ⟨le_rfl, T.height_pos.le⟩
    · exact ⟨T.height_pos.le, le_rfl⟩
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1
    rcases (T.arc_one_mem i).2.2.2 with h | h <;> rw [h]
    · exact ⟨le_rfl, T.height_pos.le⟩
    · exact ⟨T.height_pos.le, le_rfl⟩
  · have h := T.arc_mem_openBox i s ⟨h0, h1⟩
    exact ⟨h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

namespace HasStraightEnds

/-- A point of a prolonged arc outside the box lies on the half-line at one of its end points. -/
theorem exists_of_notMem (hT : HasStraightEnds T) (i : Fin k) {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    ∃ e r : ℝ, 0 < r ∧ (e = 0 ∧ s = -r ∨ e = 1 ∧ s = 1 + r) ∧
      T.arc i e ∈ TangleB.endLines T.width T.height ∧
      T.arc i s = T.arc i e - r • inward (T.arc i e) := by
  obtain ⟨δ, hδ, h⟩ := hT
  rcases lt_or_ge s 0 with h0 | h0
  · refine ⟨0, -s, by linarith, Or.inl ⟨rfl, by ring⟩, T.arc_zero_mem i, ?_⟩
    rw [(h i s).1 (by linarith)]
    simp
  · have h1 : 1 < s := by
      by_contra hcon
      exact hs ⟨h0, not_lt.1 hcon⟩
    refine ⟨1, s - 1, by linarith, Or.inr ⟨rfl, by ring⟩, T.arc_one_mem i, ?_⟩
    rw [(h i s).2 (by linarith), sub_eq_add_neg _ ((s - 1) • _), ← neg_smul, neg_sub]

/-- A point of a prolonged arc outside the parameters `[0, 1]` has a third coordinate outside
`[0, height]`. -/
theorem notMem_Icc (hT : HasStraightEnds T) (i : Fin k) {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    (T.arc i s).2.2 ∉ Icc 0 T.height := by
  obtain ⟨e, r, hr, -, he, h⟩ := hT.exists_of_notMem i hs
  rw [h, sub_smul_inward he]
  intro hcon
  split_ifs at hcon
  · linarith [hcon.1]
  · linarith [hcon.2]

/-- The curves of a tangle with straight ends are disjoint and embedded, also outside the box. -/
theorem curve_injective (hT : HasStraightEnds T) {i j : Fin k ⊕ Fin l} {s t : ℝ}
    (h : T.curve i s = T.curve j t) : i = j ∧ TangleB.SameParam i s t := by
  have key : ∀ (i : Fin k) (j : Fin l) (s t : ℝ), T.arc i s ≠ T.circle j t := by
    intro i j s t h
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact T.arc_ne_circle i j s hs t h
    · apply hT.notMem_Icc i hs
      rw [h]
      have hb := T.circle_mem_openBox j t
      exact ⟨hb.2.2.2.2.1.le, hb.2.2.2.2.2.le⟩
  rcases i with i | i <;> rcases j with j | j
  · have h' : T.arc i s = T.arc j t := h
    suffices i = j ∧ s = t from ⟨congrArg _ this.1, this.2⟩
    by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact T.arc_injective i j s hs t ht h'
    · exact (hT.notMem_Icc j ht (h' ▸ arc_mem_Icc T i hs)).elim
    · exact (hT.notMem_Icc i hs (h' ▸ arc_mem_Icc T j ht)).elim
    · obtain ⟨e, r, hr, her, he, h1⟩ := hT.exists_of_notMem i hs
      obtain ⟨e', r', hr', her', he', h2⟩ := hT.exists_of_notMem j ht
      rw [h1, h2, sub_smul_inward he, sub_smul_inward he'] at h'
      have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h'
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
      simp only at hx hz
      have hh := T.height_pos
      have hrz : r = r' ∧ (T.arc i e).2.2 = (T.arc j e').2.2 := by
        split_ifs at hz with a b b
        · exact ⟨by linarith, by rw [a, b]⟩
        · linarith
        · linarith
        · exact ⟨by linarith, by rw [he.2.2.2.resolve_left a, he'.2.2.2.resolve_left b]⟩
      have hp : T.arc i e = T.arc j e' :=
        Prod.ext hx (Prod.ext (he.2.2.1.trans he'.2.2.1.symm) hrz.2)
      have hmem : ∀ {e r s : ℝ}, (e = 0 ∧ s = -r ∨ e = 1 ∧ s = 1 + r) → e ∈ Icc (0 : ℝ) 1 := by
        rintro e r s (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
      obtain ⟨hij, hee⟩ := T.arc_injective i j e (hmem her) e' (hmem her') hp
      refine ⟨hij, ?_⟩
      subst hee
      rcases her with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;> rcases her' with ⟨h0', rfl⟩ | ⟨h0', rfl⟩
      · rw [hrz.1]
      · linarith
      · linarith
      · rw [hrz.1]
  · exact (key i j s t h).elim
  · exact (key j i t s h.symm).elim
  · have h' : T.circle i s = T.circle j t := h
    have h1 : T.circle i (Int.fract s) = T.circle j (Int.fract t) := by
      have hf : ∀ (j : Fin l) (s : ℝ), T.circle j (Int.fract s) = T.circle j s := fun j s => by
        have := (T.circle_periodic j).sub_int_mul_eq (x := s) ⌊s⌋
        rw [mul_one] at this
        exact this
      rw [hf, hf, h']
    obtain ⟨hij, hst⟩ := T.circle_injective i j _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h1
    refine ⟨congrArg _ hij, ⌊s⌋ - ⌊t⌋, ?_⟩
    have h2 := Int.fract_add_floor s
    have h3 := Int.fract_add_floor t
    push_cast
    linarith

/-- The velocity of the prolonged curves vanishes nowhere. -/
theorem deriv_curve_ne_zero (hT : HasStraightEnds T) (i : Fin k ⊕ Fin l) (s : ℝ) :
    deriv (T.curve i) s ≠ 0 := by
  rcases i with i | i
  · show deriv (T.arc i) s ≠ 0
    have hin : ∀ p, inward p ≠ 0 := by
      intro p hp
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
      simp only [inward] at this
      split_ifs at this <;> norm_num at this
    obtain ⟨δ, hδ, h⟩ := hT
    by_cases h0 : s < 0
    · have he : T.arc i =ᶠ[nhds s] fun s => T.arc i 0 + s • inward (T.arc i 0) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with x hx
        exact (h i x).1 (hx.trans hδ)
      rw [he.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ => T.arc i 0 + s • inward (T.arc i 0))
          ((1 : ℝ) • inward (T.arc i 0)) s := ((hasDerivAt_id s).smul_const _).const_add _
      rw [hd.deriv, one_smul]
      exact hin _
    by_cases h1 : 1 < s
    · have he : T.arc i =ᶠ[nhds s] fun s => T.arc i 1 + (1 - s) • inward (T.arc i 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx
        have hx' : 1 < x := hx
        exact (h i x).2 (by linarith)
      rw [he.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ => T.arc i 1 + (1 - s) • inward (T.arc i 1))
          ((-1 : ℝ) • inward (T.arc i 1)) s :=
        (((hasDerivAt_id s).const_sub 1).smul_const _).const_add _
      rw [hd.deriv]
      exact smul_ne_zero (by norm_num) (hin _)
    · exact T.arc_deriv_ne_zero i s ⟨not_lt.1 h0, not_lt.1 h1⟩
  · exact T.circle_deriv_ne_zero i s

/-- The third coordinate of a prolonged arc grows with the parameter. -/
theorem abs_le_abs_arc (hT : HasStraightEnds T) (i : Fin k) (s : ℝ) :
    |s| ≤ |(T.arc i s).2.2| + 1 := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [abs_of_nonneg hs.1]
    linarith [hs.2, abs_nonneg (T.arc i s).2.2]
  · obtain ⟨e, r, hr, her, he, h⟩ := hT.exists_of_notMem i hs
    have h1 : |s| ≤ r + 1 := by
      rcases her with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith
    have h2 : r ≤ |(T.arc i s).2.2| := by
      rw [h, sub_smul_inward he]
      show r ≤ |if (T.arc i e).2.2 = 0 then -r else T.height + r|
      split_ifs
      · rw [abs_neg, abs_of_pos hr]
      · rw [abs_of_pos (by linarith [T.height_pos])]
        linarith [T.height_pos]
    linarith

end HasStraightEnds

end FurtherTheorems.TangleMovie
