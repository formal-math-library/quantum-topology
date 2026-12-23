/-
The strip paths of two straight waves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightWave
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripSlide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WavePattern

/-!
# The strip paths of two straight waves

A straight wave may turn at an end: it leaves the spot into the strip beside and comes back to
the line of the spot in a gap next to it. No crossing of that strip ends on the segment it cuts
off, so its next crossing slides to the spot, and two waves in classes of the two kinds are paths
of chords from spot to spot in two systems of disjoint chords, real where they join gaps.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsStraightWave`
* `Manifold3.SeifertIsotopy.waveHeights`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsStraightWave.avoid_first`
* `Manifold3.SeifertIsotopy.LevelFrame.IsStraightWave.exists_stripPaths`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The heights of a wave on the lines, at the ends those of the spots. -/
def waveHeights (c : ℝ → ℂ) (a b : ℝ) (P : ℤ) (s : ℤ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (c a).im else if (i : ℤ) = 2 * P then (c b).im else (c (s i)).im

/-- The height at a time inside. -/
theorem waveHeights_of_mem {c : ℝ → ℂ} {a b : ℝ} {P : ℤ} {s : ℤ → ℝ} {i : ℕ} (h0 : 0 < i)
    (h1 : (i : ℤ) < 2 * P) : waveHeights c a b P s i = (c (s i)).im := by
  simp [waveHeights, h0.ne', h1.ne]

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

/-- A return from the line `re = k / 2` over `P` periods and up by `α₀` that crosses straight on
`[a₁, b₁]` and before and after it turns in the strips beside to gaps next to its spots. -/
structure IsStraightWave (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (a a₁ b₁ b : ℝ)
    (c : ℝ → ℂ) (k P α₀ : ℤ) (s : ℤ → ℝ) : Prop where
  isReturn : F.IsReturn (fun t => (γ t : M)) a b c
  straight : IsStraightReturn c a₁ b₁ k P s
  one_le : 1 ≤ P
  le_left : a ≤ a₁
  right_le : b₁ ≤ b
  length_le : b ≤ a + 1
  start_re : (c a).re = k / 2
  rise : c b = c a + (P + α₀ * Complex.I)
  left_strip : ∀ t ∈ Ioo a a₁, (c t).re ∈ Ioo (((k : ℝ) - 1) / 2) (k / 2)
  left_gap : |(c a₁).im - (c a).im| < 1
  right_strip : ∀ t ∈ Ioo b₁ b,
    (c t).re ∈ Ioo ((k + 2 * P : ℝ) / 2) (((k + 2 * P : ℝ) + 1) / 2)
  right_gap : |(c b₁).im - (c b).im| < 1

namespace IsStraightWave

variable {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ}
  {k P α₀ : ℤ} {s : ℤ → ℝ} (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s)
include h

theorem left_im_eq : (c a).im = ⌊(c a).im⌋ := by
  obtain ⟨-, n, -, hn⟩ := h.isReturn.mem_start
  simp [hn]

theorem right_im : (c b).im = (c a).im + α₀ := by simp [h.rise]

theorem right_im_eq : (c b).im = ⌊(c b).im⌋ := by
  rw [h.right_im, Int.floor_add_intCast]
  push_cast
  rw [← h.left_im_eq]

theorem right_re : (c b).re = ((k + 2 * P : ℤ) : ℝ) / 2 := by
  simp only [h.rise, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_zero, Complex.intCast_im, zero_mul, sub_zero, add_zero, h.start_re]
  push_cast
  ring

theorem step_mem {j : ℤ} (h0 : 0 ≤ j) (h1 : j < 2 * P) :
    ((c (s j)).im, (c (s (j + 1))).im) ∈ F.crossingEnds γ (k + j) :=
  h.straight.mem_crossingEnds h.isReturn h.le_left h.right_le h0 h1

theorem isGap {j : ℤ} (h0 : 0 < j) (h1 : j < 2 * P) : IsGap (c (s j)).im :=
  h.straight.isGap h.isReturn h.le_left h.right_le h0 h1

variable [T2Space M] (hT : F.IsTautCircle γ)
include hT

omit h in
/-- A passage back to its side cuts off a segment where no crossing of the strip ends. -/
private theorem avoid_turn {j : ℤ} {u w : ℝ} {d : ℝ → ℂ} (hp : F.IsPassage γ j u w d)
    {τ τ' : ℝ} (hends : τ = u ∧ τ' = w ∨ τ = w ∧ τ' = u) (right : Bool)
    (hre : (d τ).re = ((j : ℝ) + bif right then 1 else 0) / 2)
    (hre' : (d τ').re = (d τ).re) (hτ : d τ ∉ spots) {p : ℝ × ℝ}
    (hpm : p ∈ F.crossingEnds γ j) :
    (bif right then p.2 else p.1) ∈ uIcc (d τ').im (d τ).im →
      (bif right then p.2 else p.1) = (d τ').im := by
  intro hz
  set z := bif right then p.2 else p.1 with hzdef
  by_contra hne
  have hboth : (d τ = d u ∨ d τ = d w) ∧ (d τ' = d u ∨ d τ' = d w) := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hγ := hT.isCrossingCircle
  rcases eq_or_ne z (d τ).im with he | he
  · obtain ⟨u', w', c', h', hends'⟩ := hpm
    have key : d τ = bif right then (⟨(j + 1) / 2, p.2⟩ : ℂ) else ⟨j / 2, p.1⟩ := by
      cases right <;> simp at hre <;> simp [hzdef] at he <;>
        exact Complex.ext (by simpa using hre) he.symm
    obtain ⟨τ₀, hτ₀, hc₀⟩ : ∃ τ₀, (τ₀ = u' ∨ τ₀ = w') ∧ c' τ₀ = d τ := by
      rw [key]
      cases right <;> rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [⟨u', .inl rfl, g⟩, ⟨w', .inr rfl, g'⟩, ⟨w', .inr rfl, g'⟩, ⟨u', .inl rfl, g⟩]
    obtain ⟨i, hu, hw, hall⟩ := hp.eq_of_shared_end hγ hT.cross_dividing h'
      (hends.imp And.left And.left) hτ₀ hc₀ hτ
    have e0 : c' u' = d u := by rw [hu]; exact hall u (left_mem_Icc.2 hp.lt.le)
    have e1 : c' w' = d w := by rw [hw]; exact hall w (right_mem_Icc.2 hp.lt.le)
    have hside : (c' u').re = (c' w').re := by
      rw [e0, e1]
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hre'.symm, hre']
    rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g'] at hside <;> simp at hside
  rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases right <;> simp [hzdef] at hre h1 h2 hne he
    · exact IsPassage.not_separated hγ hpm hp hboth.2 hboth.1
        (.inl ⟨hre'.trans hre, lt_of_le_of_ne h1 (Ne.symm hne)⟩)
        (.inl ⟨hre, lt_of_le_of_ne h2 he⟩)
    · exact IsPassage.not_separated hγ hpm hp hboth.2 hboth.1
        (.inr ⟨hre'.trans hre, lt_of_le_of_ne h1 (Ne.symm hne)⟩)
        (.inr ⟨hre, lt_of_le_of_ne h2 he⟩)
  · cases right <;> simp [hzdef] at hre h1 h2 hne he
    · exact IsPassage.not_separated hγ hpm hp hboth.1 hboth.2
        (.inl ⟨hre, lt_of_le_of_ne h1 (Ne.symm he)⟩)
        (.inl ⟨hre'.trans hre, lt_of_le_of_ne h2 hne⟩)
    · exact IsPassage.not_separated hγ hpm hp hboth.1 hboth.2
        (.inr ⟨hre, lt_of_le_of_ne h1 (Ne.symm he)⟩)
        (.inr ⟨hre'.trans hre, lt_of_le_of_ne h2 hne⟩)

/-- **No crossing ends on the segment at the first spot.** -/
theorem avoid_first {j : ℤ} (hj : stripPart j = stripPart (k - 1)) {p : ℝ × ℝ}
    (hp : p ∈ F.crossingEnds γ j) (m : ℤ)
    (hm : p.2 + m ∈ uIcc (⌊(c a).im⌋ : ℝ) (c a₁).im) : p.2 + m = ⌊(c a).im⌋ := by
  rw [← h.left_im_eq] at hm ⊢
  rcases h.le_left.eq_or_lt with e | hlt
  · rw [← e, uIcc_self] at hm
    exact hm
  rw [F.crossingEnds_eq_of_stripPart hj] at hp
  have hp' := (isStripRel_crossingEnds hT.isCrossingCircle hT.cross_dividing).add_mem p hp m
  have hlt' : a₁ < b := by
    have := h.straight.lt_of_lt le_rfl (show (0 : ℤ) < 2 * P by linarith [h.one_le]) le_rfl
    rw [h.straight.first, h.straight.last] at this
    exact this.trans_le h.right_le
  have hre₁ : (c a₁).re = k / 2 := by
    rw [← h.straight.first, h.straight.re_eq 0 le_rfl (by linarith [h.one_le])]
    simp
  refine avoid_turn hT (u := a) (w := a₁) (d := c)
    ⟨hlt, h.isReturn.continuousOn.mono (Icc_subset_Icc le_rfl hlt'.le),
      fun t ht => by simpa using h.left_strip t ht,
      fun t ht => (h.isReturn.lift t ⟨ht.1, ht.2.trans hlt'⟩).2,
      .inr (by simp [h.start_re]), .inr (by simp [hre₁])⟩
    (.inr ⟨rfl, rfl⟩) true (by simp [hre₁]) (h.start_re.trans hre₁.symm)
    (h.isReturn.lift a₁ ⟨hlt, hlt'⟩).1 hp' hm

/-- **No crossing starts on the segment at the last spot.** -/
theorem avoid_last {j : ℤ} (hj : stripPart j = stripPart (k + 2 * P)) {p : ℝ × ℝ}
    (hp : p ∈ F.crossingEnds γ j) (m : ℤ)
    (hm : p.1 + m ∈ uIcc (⌊(c b).im⌋ : ℝ) (c b₁).im) : p.1 + m = ⌊(c b).im⌋ := by
  rw [← h.right_im_eq] at hm ⊢
  rcases h.right_le.eq_or_lt with e | hlt
  · rw [e, uIcc_self] at hm
    exact hm
  rw [F.crossingEnds_eq_of_stripPart hj] at hp
  have hp' := (isStripRel_crossingEnds hT.isCrossingCircle hT.cross_dividing).add_mem p hp m
  have hlt' : a < b₁ := by
    have := h.straight.lt_of_lt le_rfl (show (0 : ℤ) < 2 * P by linarith [h.one_le]) le_rfl
    rw [h.straight.first, h.straight.last] at this
    exact h.le_left.trans_lt this
  have hre₁ : (c b₁).re = ((k + 2 * P : ℤ) : ℝ) / 2 := by
    rw [← h.straight.last, h.straight.re_eq _ (by linarith [h.one_le]) le_rfl]
  refine avoid_turn hT (u := b₁) (w := b) (d := c)
    ⟨hlt, h.isReturn.continuousOn.mono (Icc_subset_Icc hlt'.le le_rfl),
      fun t ht => by simpa using h.right_strip t ht,
      fun t ht => (h.isReturn.lift t ⟨hlt'.trans ht.1, ht.2⟩).2, .inl hre₁, .inl h.right_re⟩
    (.inl ⟨rfl, rfl⟩) false (by simp [hre₁]) (h.right_re.trans hre₁.symm)
    (h.isReturn.lift b₁ ⟨hlt', hlt⟩).1 hp' hm

/-- The chords of one kind of strips for two waves, the first of which starts in such a strip. -/
private theorem exists_slid {γ' : C(ℝ, L)} {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {k' α₀' : ℤ}
    {s' : ℤ → ℝ} (h' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀' s')
    (hT' : F.IsTautCircle γ') (hE : ∀ i, F.crossingEnds γ' i = F.crossingEnds γ i)
    (hkk : stripPart k' = stripPart (k + 1)) {N : ℕ} (hN : (N : ℤ) = P) :
    ∃ S : Set (ℝ × ℝ), IsStripRel S ∧
      (∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k) ∧
      (∀ i < N, (waveHeights c a b P s (2 * i), waveHeights c a b P s (2 * i + 1)) ∈ S) ∧
      ∀ i < N, (waveHeights c' a' b' P s' (2 * i + 1), waveHeights c' a' b' P s' (2 * i + 2)) ∈ S := by
  have hpar : ∀ x y : ℤ, x % 2 = y % 2 → stripPart x = stripPart y := fun x y e => by
    simp only [stripPart, Int.even_iff, e]
  have hk' : k' % 2 ≠ k % 2 := fun e => by
    simp only [stripPart, Int.even_iff] at hkk
    split_ifs at hkk <;> omega
  have hP := h.one_le
  have hfirst : ((c a₁).im, (c (s 1)).im) ∈ F.crossingEnds γ k := by
    simpa [h.straight.first] using h.step_mem (j := 0) le_rfl (by omega)
  have hlast : ((c' (s' (2 * P - 1))).im, (c' b₁').im) ∈ F.crossingEnds γ k := by
    have := h'.step_mem (j := 2 * P - 1) (by omega) (by omega)
    rw [sub_add_cancel, h'.straight.last, hE] at this
    rwa [F.crossingEnds_eq_of_stripPart (hpar (k' + (2 * P - 1)) k (by omega))] at this
  -- a start of a crossing met from the left is off the first segment
  have hoff₀ : ∀ {y : ℝ}, (∃ x j, (x, y) ∈ F.crossingEnds γ j ∧ j % 2 ≠ k % 2) →
      ∀ m : ℤ, y + m ∈ uIcc (⌊(c a).im⌋ : ℝ) (c a₁).im → y + m = ⌊(c a).im⌋ :=
    fun ⟨x, j, hx, hj⟩ m => h.avoid_first hT (hpar j (k - 1) (by omega)) hx m
  -- and an end of one met from the right is off the last segment
  have hoff₁ : ∀ {y : ℝ}, (∃ z j, (y, z) ∈ F.crossingEnds γ j ∧ j % 2 ≠ k % 2) →
      ∀ m : ℤ, y + m ∈ uIcc (⌊(c' b').im⌋ : ℝ) (c' b₁').im → y + m = ⌊(c' b').im⌋ :=
    fun ⟨z, j, hz, hj⟩ m => h'.avoid_last hT' (hpar j (k' + 2 * P) (by omega))
      (by rw [hE]; exact hz) m
  set S₀ := slide (F.crossingEnds γ k) ⌊(c a).im⌋ (c a₁).im (c (s 1)).im
  have hS₀ : IsStripRel S₀ := (hT.isStripRel k).slide hfirst
  have hlast₀ : ((c' (s' (2 * P - 1))).im, (c' b₁').im) ∈ S₀ := by
    refine .inl ⟨hlast, hoff₀ ⟨(c' (s' (2 * P - 2))).im, k' + (2 * P - 2), ?_, ?_⟩⟩
    · have := h'.step_mem (j := 2 * P - 2) (by omega) (by omega)
      rwa [hE, show 2 * P - 2 + 1 = 2 * P - 1 by ring] at this
    · omega
  set S := Prod.swap ⁻¹' slide (Prod.swap ⁻¹' S₀) ⌊(c' b').im⌋ (c' b₁').im (c' (s' (2 * P - 1))).im
  have hS : IsStripRel S := (hS₀.swap.slide hlast₀).swap
  refine ⟨S, hS, fun p hp g1 g2 => mem_of_mem_slide (show p ∈ S₀ from
    mem_of_mem_slide (p := p.swap) hp g2) g1, fun i hi => ?_, fun i hi => ?_⟩
  · -- a step of the first wave
    have hnext : ∃ z j, ((c (s ((2 * i : ℕ) + 1))).im, z) ∈ F.crossingEnds γ j ∧
        j % 2 ≠ k % 2 := ⟨_, k + ((2 * i : ℕ) + 1), h.step_mem (by omega) (by omega), by
      omega⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [waveHeights, if_pos rfl, mul_zero, zero_add, waveHeights_of_mem one_pos (by omega),
        h.left_im_eq]
      exact .inl ⟨mem_slide_self, hoff₁ (by simpa using hnext)⟩
    rw [waveHeights_of_mem (by omega) (by omega), waveHeights_of_mem (by omega) (by omega)]
    refine .inl ⟨.inl ⟨?_, hoff₀ ⟨(c (s ((2 * i : ℕ) - 1))).im, k + ((2 * i : ℕ) - 1), ?_, ?_⟩⟩,
      hoff₁ (by simpa using hnext)⟩
    · have := h.step_mem (j := ((2 * i : ℕ) : ℤ)) (by omega) (by omega)
      rwa [F.crossingEnds_eq_of_stripPart (hpar (k + ((2 * i : ℕ) : ℤ)) k (by omega))] at this
    · simpa using h.step_mem (j := ((2 * i : ℕ) : ℤ) - 1) (by omega) (by omega)
    · omega
  · -- a step of the second
    have hprev : ∃ x j, (x, (c' (s' ((2 * i + 1 : ℕ)))).im) ∈ F.crossingEnds γ j ∧
        j % 2 ≠ k % 2 := ⟨(c' (s' (2 * i : ℕ))).im, k' + (2 * i : ℕ), by
      rw [← hE]; simpa using h'.step_mem (j := ((2 * i : ℕ) : ℤ)) (by omega) (by omega), by
      omega⟩
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with hiN | hiN
    · refine .inr ⟨0, ?_⟩
      rw [waveHeights_of_mem (by omega) (by omega),
        show ((2 * i + 1 : ℕ) : ℤ) = 2 * P - 1 by omega, waveHeights, if_neg (by omega),
        if_pos (by omega), ← h'.right_im_eq]
      simp
    rw [waveHeights_of_mem (by omega) (by omega), waveHeights_of_mem (by omega) (by omega)]
    refine .inl ⟨.inl ⟨?_, hoff₀ hprev⟩,
      hoff₁ ⟨(c' (s' ((2 * i + 2 : ℕ) + 1))).im, k' + (2 * i + 2 : ℕ), ?_, ?_⟩⟩
    · have := h'.step_mem (j := ((2 * i + 1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [hE, show ((2 * i + 1 : ℕ) : ℤ) + 1 = (2 * i + 2 : ℕ) by omega] at this
      rwa [F.crossingEnds_eq_of_stripPart (hpar (k' + ((2 * i + 1 : ℕ) : ℤ)) k (by omega))] at this
    · rw [← hE]
      exact h'.step_mem (by omega) (by omega)
    · omega

/-- **The paths of two waves.** Waves in classes of the two kinds are paths of chords from spot
to spot in two systems of disjoint chords, real where they join gaps. -/
theorem exists_stripPaths {γ' : C(ℝ, L)} {a' a₁' b₁' b' : ℝ} {c' : ℝ → ℂ} {k' α₀' : ℤ}
    {s' : ℤ → ℝ} (h' : F.IsStraightWave γ' a' a₁' b₁' b' c' k' P α₀' s')
    (hT' : F.IsTautCircle γ') (hE : ∀ i, F.crossingEnds γ' i = F.crossingEnds γ i)
    (hkk : stripPart k' = stripPart (k + 1)) {N : ℕ} (hN : (N : ℤ) = P) :
    ∃ S T : Set (ℝ × ℝ), IsStripRel S ∧ IsStripRel T ∧
      (∀ p ∈ S, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k) ∧
      (∀ p ∈ T, IsGap p.1 → IsGap p.2 → p ∈ F.crossingEnds γ k') ∧
      IsStripPath S T N (waveHeights c a b P s) ∧
      IsStripPath T S N (waveHeights c' a' b' P s') := by
  obtain ⟨S, hS, hSr, hSe, hSo⟩ := h.exists_slid hT h' hT' hE hkk hN
  have hkk' : stripPart k = stripPart (k' + 1) := by
    simp only [stripPart, Int.even_add_one] at hkk ⊢
    split_ifs at hkk ⊢ <;> simp_all
  obtain ⟨T, hTr, hTreal, hTe, hTo⟩ := h'.exists_slid hT' h hT (fun i => (hE i).symm) hkk' hN
  have hpath : ∀ {γ₁ : C(ℝ, L)} {x x₁ y₁ y : ℝ} {d : ℝ → ℂ} {j α₁ : ℤ} {t : ℤ → ℝ}
      {X Y : Set (ℝ × ℝ)}, F.IsStraightWave γ₁ x x₁ y₁ y d j P α₁ t →
      (∀ i < N, (waveHeights d x y P t (2 * i), waveHeights d x y P t (2 * i + 1)) ∈ X) →
      (∀ i < N, (waveHeights d x y P t (2 * i + 1), waveHeights d x y P t (2 * i + 2)) ∈ Y) →
      IsStripPath X Y N (waveHeights d x y P t) := fun hw he ho =>
    ⟨he, ho, fun i h0 h1 => by
      rw [waveHeights_of_mem h0 (by omega)]
      exact hw.isGap (by omega) (by omega),
    by
      rw [waveHeights, if_pos rfl, hw.left_im_eq]
      simp [IsGap],
    by
      have := hw.one_le
      rw [waveHeights, if_neg (by omega), if_pos (by omega), hw.right_im_eq]
      simp [IsGap]⟩
  exact ⟨S, T, hS, hTr, hSr, fun p hp g1 g2 => by rw [← hE]; exact hTreal p hp g1 g2,
    hpath h hSe hTo, hpath h' hTe hSo⟩

end IsStraightWave

end LevelFrame

end Manifold3.SeifertIsotopy
