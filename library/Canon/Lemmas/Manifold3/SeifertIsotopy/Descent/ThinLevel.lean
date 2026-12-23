/-
Thin segments keep one level across the strips of a part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelIn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces

/-!
# The level of a thin segment

When the multiplicity of a part is at least three, at most one winding across its strips turns at
most once, and a turn back to one side keeps the height. So a thin segment that crosses a strip of
the part keeps its level relative to that winding on each of its passages there.

## Main definitions

* `Manifold3.SeifertIsotopy.IsLevelThrough`: a segment keeps its level through the strips.

## Main results

* `Manifold3.SeifertIsotopy.exists_crossing_passage`
* `Manifold3.SeifertIsotopy.exists_part_passage`
* `Manifold3.SeifertIsotopy.IsThinIn.exists_level`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Between its ends `a`, `b` the curve `c` keeps the level for the winding `d` on its passages
through the strips of the part `i`. -/
def IsLevelThrough (d : ℤ) (i : Fin 3) (c : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ k s t, stripPart k = i → a < s → s < t → t < b → c s ∈ stripSides k → c t ∈ stripSides k →
    (∀ x ∈ Ioo s t, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      sideLevel d k (c s) = sideLevel d k (c t)

/-- A function that rises over an interval has a passage through it. -/
private theorem exists_rise {f : ℝ → ℝ} {A B s t : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hAB : A < B) (hs : f s ≤ A) (ht : B ≤ f t) :
    ∃ u w, s ≤ u ∧ u < w ∧ w ≤ t ∧ f u = A ∧ f w = B ∧ ∀ x ∈ Ioo u w, f x ∈ Ioo A B := by
  have hbd : ∀ {C : Set ℝ}, IsClosed C → IsCompact (Icc s t ∩ f ⁻¹' C) := fun hC =>
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc hC)
      inter_subset_left
  obtain ⟨u, ⟨hu, hfu⟩, humax⟩ :=
    (hbd (C := Iic A) isClosed_Iic).exists_isGreatest ⟨s, left_mem_Icc.2 hst, hs⟩
  obtain ⟨u', hu', hfu'⟩ := intermediate_value_Icc hu.2 (hf.mono (Icc_subset_Icc hu.1 le_rfl))
    (show A ∈ Icc (f u) (f t) from ⟨hfu, by linarith⟩)
  obtain rfl : u' = u := le_antisymm (humax ⟨⟨hu.1.trans hu'.1, hu'.2⟩, hfu'.le⟩) hu'.1
  have hBn : (Icc u' t ∩ f ⁻¹' Ici B).Nonempty := ⟨t, right_mem_Icc.2 hu.2, ht⟩
  obtain ⟨w, ⟨hw, hfw⟩, hwmin⟩ := (isCompact_Icc.of_isClosed_subset
    ((hf.mono (Icc_subset_Icc hu.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    inter_subset_left).exists_isLeast hBn
  obtain ⟨w', hw', hfw'⟩ := intermediate_value_Icc hw.1
    (hf.mono (Icc_subset_Icc hu.1 hw.2)) (show B ∈ Icc (f u') (f w) from ⟨by linarith, hfw⟩)
  obtain rfl : w' = w := le_antisymm hw'.2 (hwmin ⟨⟨hw'.1, hw'.2.trans hw.2⟩, hfw'.ge⟩)
  refine ⟨u', w', hu.1, lt_of_le_of_ne hw.1 fun e => ?_, hw.2, hfu', hfw', fun x hx => ⟨?_, ?_⟩⟩
  · subst e
    linarith
  · by_contra h
    exact (humax ⟨⟨hu.1.trans hx.1.le, hx.2.le.trans hw.2⟩, not_lt.1 h⟩).not_gt hx.1
  · by_contra h
    exact (hwmin ⟨⟨hx.1.le, hx.2.le.trans hw.2⟩, not_lt.1 h⟩).not_gt hx.2

/-- **A curve past a strip has a passage across it.** -/
theorem exists_crossing_passage {k : ℤ} {c : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn c (Icc s t))
    (h : (c s).re ≤ k / 2 ∧ ((k : ℝ) + 1) / 2 ≤ (c t).re ∨
      ((k : ℝ) + 1) / 2 ≤ (c s).re ∧ (c t).re ≤ k / 2) :
    ∃ u w, s ≤ u ∧ u < w ∧ w ≤ t ∧
      ((c u).re = k / 2 ∧ (c w).re = ((k : ℝ) + 1) / 2 ∨
        (c u).re = ((k : ℝ) + 1) / 2 ∧ (c w).re = k / 2) ∧
      ∀ x ∈ Ioo u w, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
  have hre := continuous_re.comp_continuousOn hc
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨u, w, h1, h2, h3, h4, h5, h6⟩ := exists_rise hst hre (by linarith) h h'
    exact ⟨u, w, h1, h2, h3, Or.inl ⟨h4, h5⟩, h6⟩
  · obtain ⟨u, w, h1, h2, h3, h4, h5, h6⟩ := exists_rise (f := fun x => -(c x).re)
      (A := -(((k : ℝ) + 1) / 2)) (B := -((k : ℝ) / 2)) hst hre.neg (by linarith)
      (neg_le_neg h) (neg_le_neg h')
    refine ⟨u, w, h1, h2, h3, Or.inr ⟨neg_inj.1 h4, neg_inj.1 h5⟩, fun x hx => ?_⟩
    obtain ⟨g1, g2⟩ := h6 x hx
    exact ⟨neg_lt_neg_iff.1 g2, neg_lt_neg_iff.1 g1⟩

/-- **A crossing in each part.** A curve that runs from a spot over two periods or more has,
between its ends, a passage across some strip of each part. -/
theorem exists_part_passage {i : Fin 3} (hi : i ≠ 0) {c : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn c (Icc a b)) (ha : c a ∈ spots) {p : ℤ} (hp : 2 ≤ |p|)
    (hre : (c b).re = (c a).re + p) :
    ∃ k u w, stripPart k = i ∧ a < u ∧ u < w ∧ w < b ∧
      ((c u).re = k / 2 ∧ (c w).re = ((k : ℝ) + 1) / 2 ∨
        (c u).re = ((k : ℝ) + 1) / 2 ∧ (c w).re = k / 2) ∧
      ∀ x ∈ Ioo u w, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
  obtain ⟨m, n, hm, -⟩ := ha
  -- a strip of the part between the two ends
  obtain ⟨k, hk, hends⟩ : ∃ k : ℤ, stripPart k = i ∧
      (m < k ∧ k + 1 < m + 2 * p ∨ m + 2 * p < k ∧ k + 1 < m) := by
    rcases le_abs.1 hp with h2 | h2
    · by_cases h1 : stripPart (m + 1) = i
      · exact ⟨m + 1, h1, Or.inl ⟨by omega, by omega⟩⟩
      · refine ⟨m + 2, ?_, Or.inl ⟨by omega, by omega⟩⟩
        revert h1
        unfold stripPart
        fin_cases i <;> simp at hi ⊢
    · by_cases h1 : stripPart (m - 2) = i
      · exact ⟨m - 2, h1, Or.inr ⟨by omega, by omega⟩⟩
      · refine ⟨m - 3, ?_, Or.inr ⟨by omega, by omega⟩⟩
        revert h1
        unfold stripPart
        fin_cases i <;> simp [Int.even_sub, show ¬Even (3 : ℤ) by decide] at hi ⊢
  have hcast : ∀ {x y : ℤ}, x < y → (x : ℝ) + 1 ≤ y := fun h => by exact_mod_cast h
  obtain ⟨u, w, hu, huw, hw, hend, hin⟩ := exists_crossing_passage hab.le hc (k := k) (by
    rw [hre, hm]
    rcases hends with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> have g1' := hcast g1 <;> have g2' := hcast g2 <;>
      push_cast at g1' g2'
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩)
  have hne : ∀ x : ℤ, x = k ∨ x = k + 1 → (c a).re ≠ x / 2 ∧ (c b).re ≠ x / 2 := fun x hx => by
    rw [hre, hm]
    constructor <;> intro e
    · have : m = x := by exact_mod_cast (show (m : ℝ) = x by linarith)
      omega
    · have : m + 2 * p = x := by exact_mod_cast (show (m : ℝ) + 2 * p = x by linarith)
      omega
  have hu' : a < u := lt_of_le_of_ne hu fun e => by
    rcases hend with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [← e] at e1
    · exact (hne k (Or.inl rfl)).1 e1
    · exact (hne (k + 1) (Or.inr rfl)).1 (by rw [e1]; push_cast; ring)
  have hw' : w < b := lt_of_le_of_ne hw fun e => by
    rcases hend with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e] at e1
    · exact (hne (k + 1) (Or.inr rfl)).2 (by rw [e1]; push_cast; ring)
    · exact (hne k (Or.inl rfl)).2 e1
  exact ⟨k, u, w, hk, hu', huw, hw', hend, hin⟩

/-- On a side the level is the height below less the winding at the right. -/
theorem sideLevel_of_re {d k x : ℤ} {z : ℂ} (h : z.re = (k + x) / 2) :
    sideLevel d k z = (⌊z.im⌋ - d * x : ℤ) := by
  simp only [sideLevel, h]
  push_cast
  ring

/-- **A thin segment has a level.** With multiplicity at least three, a segment thin in the part
`i` that crosses one of its strips has all its passages there level relative to one winding. -/
theorem IsThinIn.exists_level {α β : Fin 3 → ℤ} {i : Fin 3} {c : ℝ → ℂ} {a b : ℝ}
    (h : IsThinIn α β i c a b) (hβ : 3 ≤ β i) {k₀ : ℤ} {s₀ t₀ : ℝ} (hk₀ : stripPart k₀ = i)
    (hs₀ : a < s₀) (hst₀ : s₀ < t₀) (ht₀ : t₀ < b)
    (hend : (c s₀).re = k₀ / 2 ∧ (c t₀).re = ((k₀ : ℝ) + 1) / 2 ∨
      (c s₀).re = ((k₀ : ℝ) + 1) / 2 ∧ (c t₀).re = k₀ / 2)
    (hin : ∀ x ∈ Ioo s₀ t₀, (c x).re ∈ Ioo ((k₀ : ℝ) / 2) ((k₀ + 1) / 2)) :
    ∃ d : ℤ, |α i + β i * d| ≤ 1 ∧ IsLevelThrough d i c a b := by
  obtain ⟨d, hd⟩ : ∃ d, |α i + β i * d| ≤ 1 := by
    rcases hend with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · have := h k₀ hk₀ s₀ t₀ hs₀ hst₀ ht₀ hin 0 1 (Or.inl rfl) (Or.inr rfl)
        (by simpa using e₁) (by simpa using e₂)
      exact ⟨⌊(c t₀).im⌋ - ⌊(c s₀).im⌋, by simpa using this⟩
    · refine ⟨⌊(c s₀).im⌋ - ⌊(c t₀).im⌋, ?_⟩
      have := h k₀ hk₀ s₀ t₀ hs₀ hst₀ ht₀ hin 1 0 (Or.inr rfl) (Or.inl rfl)
        (by simpa using e₁) (by simpa using e₂)
      rw [← abs_neg] at this
      convert this using 2
      ring
  refine ⟨d, hd, fun k s t hk hs hst ht hsS htS hint => ?_⟩
  have hx : ∀ {z : ℂ}, z ∈ stripSides k →
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ z.re = (k + x) / 2 := fun hz => by
    rcases hz with e | e
    exacts [⟨0, Or.inl rfl, by simpa using e⟩, ⟨1, Or.inr rfl, by simpa using e⟩]
  obtain ⟨x₁, hx₁, e₁⟩ := hx hsS
  obtain ⟨x₂, hx₂, e₂⟩ := hx htS
  rw [sideLevel_of_re e₁, sideLevel_of_re e₂]
  have hw := h k hk s t hs hst ht hint x₁ x₂ hx₁ hx₂ e₁ e₂
  -- the multiplicity bounds the difference of the two windings
  set e := ⌊(c t).im⌋ - ⌊(c s).im⌋ - d * (x₂ - x₁) with he
  have hsmall : |β i * e| ≤ 2 := by
    have hdiff : |x₂ - x₁| ≤ 1 := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> simp
    calc |β i * e| = |(α i * (x₂ - x₁) + β i * (⌊(c t).im⌋ - ⌊(c s).im⌋))
          - (α i + β i * d) * (x₂ - x₁)| := by rw [he]; ring_nf
      _ ≤ |α i * (x₂ - x₁) + β i * (⌊(c t).im⌋ - ⌊(c s).im⌋)|
          + |(α i + β i * d) * (x₂ - x₁)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hw ((abs_mul _ _).trans_le
          (mul_le_one₀ hd (abs_nonneg _) hdiff))
  rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ β i)] at hsmall
  have he0 : e = 0 := by
    by_contra hne
    nlinarith [Int.one_le_abs hne]
  congr 1
  rw [he] at he0
  linarith

end Manifold3.SeifertIsotopy

end
