/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Gaps
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Functions on the arcs of a family of bands

A smooth function on the parameter line which vanishes outside an interval of length at most
`1` has a smooth periodisation of period `1`.  Summing the periodisations over the arcs of a
family of gaps, smooth functions on the arcs which vanish at their ends become smooth functions
of period `1` on the parameter circles of the bands.

## Main results

* `Skein.RelKauffmanCylinder.exists_periodic_eq_of_eq_zero`: the periodisation of a smooth
  function which vanishes outside an interval of length at most `1`.
* `Skein.RelKauffmanCylinder.IsGapFamily.exists_arcFunction_of_eq_zero`: smooth functions on
  the arcs which vanish at their ends, as smooth functions of period `1` on the bands.
* `Skein.RelKauffmanCylinder.IsGapFamily.exists_arcFunction`: the same for functions which are
  a given constant near the ends of the arcs.
-/

open scoped ContDiff Topology

namespace Skein

namespace RelKauffmanCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Periodisation.**  A smooth function `f` on the line which vanishes outside the interval
`(a, a + L)`, with `L ≤ 1`, has a smooth periodisation `μ` of period `1`: `μ s = f (s + m)` for
the integer translates `s + m` of `s` in `[a, a + L]`, and `μ s = 0` if no integer translate of
`s` lies in `(a, a + L)`. -/
theorem exists_periodic_eq_of_eq_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {a L : ℝ} (hL : L ≤ 1)
    (h0 : ∀ s, s ≤ a ∨ a + L ≤ s → f s = 0) :
    ∃ μ : ℝ → E, ContDiff ℝ ∞ μ ∧ (∀ s, μ (s + 1) = μ s) ∧
      (∀ (s : ℝ) (m : ℤ), a ≤ s + m → s + m ≤ a + L → μ s = f (s + m)) ∧
      ∀ s, (∀ m : ℤ, a < s + m → s + m < a + L → False) → μ s = 0 := by
  -- the value at `s` is the value of `f` at the translate of `s` in `[a, a + 1)`
  have key : ∀ (s : ℝ) (m : ℤ), a ≤ s + m → s + m < a + 1 →
      f (a + Int.fract (s - a)) = f (s + m) := by
    intro s m h1 h2
    have e : Int.fract (s - a) = s + m - a := by
      rw [← Int.fract_add_intCast (s - a) m, show s - a + m = s + m - a by ring]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [e]
    ring_nf
  have hfl : ∀ s : ℝ, a ≤ s + ((-⌊s - a⌋ : ℤ) : ℝ) ∧ s + ((-⌊s - a⌋ : ℤ) : ℝ) < a + 1 := by
    intro s
    have h1 := Int.floor_le (s - a)
    have h2 := Int.lt_floor_add_one (s - a)
    push_cast
    constructor <;> linarith
  refine ⟨fun s => f (a + Int.fract (s - a)), ?_, fun s => ?_, fun s m h1 h2 => ?_,
    fun s hs => ?_⟩
  · -- smoothness: near every point the periodisation is a sum of three translates
    rw [contDiff_iff_contDiffAt]
    intro s₀
    obtain ⟨h1, h2⟩ := hfl s₀
    set m₀ : ℤ := -⌊s₀ - a⌋ with hm₀
    have hg : ContDiff ℝ ∞ fun s : ℝ =>
        f (s + m₀) + f (s + (m₀ + 1 : ℤ)) + f (s + (m₀ - 1 : ℤ)) :=
      ((hf.comp (contDiff_id.add contDiff_const)).add
        (hf.comp (contDiff_id.add contDiff_const))).add
        (hf.comp (contDiff_id.add contDiff_const))
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ one_pos
    refine Filter.eventually_of_mem hball fun s hs => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    obtain ⟨h3, h4⟩ := hfl s
    set m : ℤ := -⌊s - a⌋ with hm
    show f (a + Int.fract (s - a)) = _
    rw [key s m h3 h4]
    beta_reduce
    have hd1 : ((m - m₀ : ℤ) : ℝ) < 2 := by push_cast; linarith
    have hd2 : (-2 : ℝ) < ((m - m₀ : ℤ) : ℝ) := by push_cast; linarith
    have hd1' : m - m₀ < 2 := by exact_mod_cast hd1
    have hd2' : -2 < m - m₀ := by exact_mod_cast hd2
    have hcases : m = m₀ ∨ m = m₀ + 1 ∨ m = m₀ - 1 := by omega
    have hlow : ∀ m' : ℤ, m' ≤ m - 1 → f (s + m') = 0 := fun m' hm' => by
      have : (m' : ℝ) ≤ m - 1 := by exact_mod_cast hm'
      exact h0 _ (Or.inl (by linarith))
    have hhigh : ∀ m' : ℤ, m + 1 ≤ m' → f (s + m') = 0 := fun m' hm' => by
      have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hm'
      exact h0 _ (Or.inr (by linarith))
    rcases hcases with e | e | e
    · rw [hhigh (m₀ + 1) (by omega), hlow (m₀ - 1) (by omega), add_zero, add_zero, e]
    · rw [hlow m₀ (by omega), hlow (m₀ - 1) (by omega), zero_add, add_zero, e]
    · rw [hhigh m₀ (by omega), hhigh (m₀ + 1) (by omega), zero_add, zero_add, e]
  · show f (a + Int.fract (s + 1 - a)) = f (a + Int.fract (s - a))
    rw [show s + 1 - a = s - a + 1 by ring, Int.fract_add_one]
  · show f (a + Int.fract (s - a)) = f (s + m)
    rcases lt_or_ge (s + (m : ℝ)) (a + 1) with h3 | h3
    · exact key s m h1 h3
    · obtain ⟨h4, h5⟩ := hfl s
      rw [key s _ h4 h5, h0 (s + m) (Or.inr (by linarith))]
      have hd : ((m - -⌊s - a⌋ : ℤ) : ℝ) < 1 + 1 := by push_cast at h4 ⊢; linarith
      have hd0 : (0 : ℝ) < ((m - -⌊s - a⌋ : ℤ) : ℝ) := by push_cast at h5 ⊢; linarith
      have hd' : m - -⌊s - a⌋ < 1 + 1 := by exact_mod_cast hd
      have hd0' : 0 < m - -⌊s - a⌋ := by exact_mod_cast hd0
      have e : -⌊s - a⌋ = m - 1 := by omega
      rw [e]
      refine h0 _ (Or.inl ?_)
      push_cast
      linarith
  · show f (a + Int.fract (s - a)) = 0
    obtain ⟨h4, h5⟩ := hfl s
    rw [key s _ h4 h5]
    by_contra hne
    have h6 : a < s + ((-⌊s - a⌋ : ℤ) : ℝ) := by
      by_contra h
      exact hne (h0 _ (Or.inl (not_lt.1 h)))
    have h7 : s + ((-⌊s - a⌋ : ℤ) : ℝ) < a + L := by
      by_contra h
      exact hne (h0 _ (Or.inr (not_lt.1 h)))
    exact hs _ h6 h7

variable {n k : ℕ} {iW : Fin n → Fin k} {ent ext : Fin n → ℝ}

/-- **Functions on the arcs of a family of gaps.**  Smooth functions `f j` on the parameter
line, the `j`-th one vanishing outside the open arc after the gap `j`, are the restrictions to
the arcs of smooth functions `μ i` of period `1` on the parameter circles of the bands, which
vanish outside the open arcs. -/
theorem IsGapFamily.exists_arcFunction_of_eq_zero (h : IsGapFamily iW ent ext)
    {f : Fin n → ℝ → E}
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (h0 : ∀ j s, s ≤ ent j ∨ ent j + arcLen iW ent ext j ≤ s → f j s = 0) :
    ∃ μ : Fin k → ℝ → E, (∀ i, ContDiff ℝ ∞ (μ i)) ∧ (∀ i s, μ i (s + 1) = μ i s) ∧
      (∀ j (s : ℝ) (m : ℤ), ent j ≤ s + m → s + m ≤ ent j + arcLen iW ent ext j →
        μ (iW j) s = f j (s + m)) ∧
      ∀ i s, (∀ j (m : ℤ), iW j = i → ent j < s + m →
        s + m < ent j + arcLen iW ent ext j → False) → μ i s = 0 := by
  classical
  choose P hP hPper hPeq hPzero using fun j =>
    exists_periodic_eq_of_eq_zero (hf j) (arcLen_lt_one iW ent ext j).le (h0 j)
  refine ⟨fun i s => ∑ j, if iW j = i then P j s else 0, fun i => ?_, fun i s => ?_,
    fun j s m h1 h2 => ?_, fun i s hs => ?_⟩
  · refine ContDiff.sum fun j _ => ?_
    by_cases hj : iW j = i
    · simpa only [if_pos hj] using hP j
    · simpa only [if_neg hj] using contDiff_const
  · show ∑ j, (if iW j = i then P j (s + 1) else 0) = ∑ j, if iW j = i then P j s else 0
    simp only [hPper]
  · show ∑ j', (if iW j' = iW j then P j' s else 0) = f j (s + m)
    rw [Finset.sum_eq_single j, if_pos rfl, hPeq j s m h1 h2]
    · intro j' _ hne
      by_cases hj : iW j' = iW j
      · rw [if_pos hj]
        refine hPzero j' s fun m' h3 h4 => hne ?_
        have := h.arc_disjoint (u := s + m) (m := m' - m) hj.symm h1 h2
          (by push_cast; linarith) (by push_cast; linarith)
        exact this.1.symm
      · rw [if_neg hj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · show ∑ j, (if iW j = i then P j s else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : iW j = i
    · rw [if_pos hj]
      exact hPzero j s fun m h3 h4 => hs j m hj h3 h4
    · rw [if_neg hj]

/-- **Functions on the arcs of a gap family.**  For every arc let a smooth function be given
which is the constant `c` up to a little after the beginning of the arc and from a little
before its end on.  Then there are smooth functions of period `1` on the parameter circles of
the bands which are the given functions on the arcs and the constant `c` on the gaps. -/
theorem IsGapFamily.exists_arcFunction (h : IsGapFamily iW ent ext) (c : E)
    {G : Fin n → ℝ → E} (hG : ∀ j, ContDiff ℝ ∞ (G j)) {ε : Fin n → ℝ} (hε : ∀ j, 0 < ε j)
    (h0 : ∀ j s, s ≤ ent j + ε j → G j s = c)
    (h1 : ∀ j s, ent j + arcLen iW ent ext j - ε j ≤ s → G j s = c) :
    ∃ H : Fin k → ℝ → E, (∀ i, ContDiff ℝ ∞ (H i)) ∧ (∀ i s, H i (s + 1) = H i s) ∧
      (∀ j s, ent j ≤ s → s ≤ ent j + arcLen iW ent ext j → H (iW j) s = G j s) ∧
      ∀ l s, ext l ≤ s → s ≤ ent l → H (iW l) s = c := by
  obtain ⟨μ, hμ, hμper, hμeq, hμ0⟩ := h.exists_arcFunction_of_eq_zero
    (f := fun j s => G j s - c) (fun j => (hG j).sub contDiff_const) (fun j s hs => by
      rcases hs with hs | hs
      · rw [h0 j s (by linarith [hε j]), sub_self]
      · rw [h1 j s (by linarith [hε j]), sub_self])
  refine ⟨fun i s => c + μ i s, fun i => contDiff_const.add (hμ i), fun i s => ?_,
    fun j s hs1 hs2 => ?_, fun l s hs1 hs2 => ?_⟩
  · show c + μ i (s + 1) = c + μ i s
    rw [hμper]
  · show c + μ (iW j) s = G j s
    have e := hμeq j s 0 (by rw [Int.cast_zero, add_zero]; exact hs1)
      (by rw [Int.cast_zero, add_zero]; exact hs2)
    rw [e, Int.cast_zero, add_zero, add_sub_cancel]
  · show c + μ (iW l) s = c
    rw [hμ0 (iW l) s fun j m hj h3 h4 => h.not_gap_lt hj.symm m (by linarith) (by linarith),
      add_zero]

end RelKauffmanCylinder

end Skein
