/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.FanLoop

/-!
# The parts of the two boundary sides at a cusp

The detour through the depth of a cusp covers an interval of each of the two boundary sides at
the cusp, and an arc between these sides is continued beyond its ends along further intervals.
Points with parameters in disjoint intervals are different, also when the two sides are one and
the intervals of the first lie before those of the last.

## Main definitions and statements

* `Surface.IdealRealization.endParts`: points with given parameters on the two sides.
* `Surface.IdealRealization.disjoint_endParts`: disjoint parameters give disjoint sets.
* `Surface.IdealRealization.image_fanDetour_runs`: the two runs of the detour.
* `Surface.IdealRealization.exists_sideExtension`: the arc continued beyond its ends.
-/

open scoped Manifold Topology
open Set Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The points with a parameter in `U` on the first and in `V` on the last boundary side of a
fan. -/
def endParts (side : F → Fin 3 → E) (a : ℕ → F) (k : ℕ → Fin 3) (n : ℕ) (U V : Set ℝ) :
    Set (IdealRealization side) :=
  sidePt side (a 0) (k 0) '' U ∪ sidePt side (a (n - 1)) (k (n - 1) + 2) '' V

/-- A number between two others is a convex combination of them. -/
theorem exists_lineParam {x y u : ℝ} (h : x < y) (hu : u ∈ Icc x y) :
    ∃ s ∈ Icc (0 : ℝ) 1, u = x + s * (y - x) := by
  refine ⟨(u - x) / (y - x), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
  rw [div_mul_cancel₀ _ (by linarith)]
  ring

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)] {c r A B A' B' : ℝ}
  {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side} (h : IsBoundaryFan hs.out c₀ n a k)

omit [Nonempty F] in
include h in
/-- Disjoint parameters give disjoint points, if the parameters on the first side stay below
those on the last one where the two sides are one. -/
theorem disjoint_endParts (hsep : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A' < B')
    {U U' V V' : Set ℝ} (hU : U ⊆ Ioo 0 1) (hU' : U' ⊆ Ioo 0 1) (hV : V ⊆ Ioo 0 1)
    (hV' : V' ⊆ Ioo 0 1) (hA : U ∪ U' ⊆ Iic A') (hB : V ∪ V' ⊆ Ici B') (hUU : Disjoint U U')
    (hVV : Disjoint V V') : Disjoint (endParts side a k n U V) (endParts side a k n U' V') := by
  rw [disjoint_left]
  rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
  · obtain ⟨-, rfl⟩ := eq_of_sidePt_eq h.first (hU hu) (hU' hv) e
    exact disjoint_left.1 hUU hu hv
  · obtain ⟨e', rfl⟩ := eq_of_sidePt_eq h.first (hU hu) (hV' hv) e
    have h1 : v ≤ A' := hA (Or.inl hu)
    have h2 : B' ≤ v := hB (Or.inr hv)
    linarith [hsep e'.symm]
  · obtain ⟨e', rfl⟩ := eq_of_sidePt_eq h.last (hV hu) (hU' hv) e
    have h1 : v ≤ A' := hA (Or.inr hv)
    have h2 : B' ≤ v := hB (Or.inl hu)
    linarith [hsep e']
  · obtain ⟨-, rfl⟩ := eq_of_sidePt_eq h.last (hV hu) (hV' hv) e
    exact disjoint_left.1 hVV hu hv

include h in
/-- The two runs of the detour. -/
theorem image_fanDetour_runs (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hr : 0 < r) (hr' : r ≤ c / 2) (hA : A ∈ Ioo r 1) (hB : B ∈ Ioo 0 (1 - r)) :
    fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B ''
        {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 ≤ |t|} = endParts side a k n (Icc r A) (Icc B (1 - r)) := by
  obtain ⟨e₀, -, e₂⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ⟨ht, ht1⟩, rfl⟩
    rcases le_abs.1 ht1 with ht1 | ht1
    · rw [e₂ t ht1]
      exact Or.inr (mem_image_of_mem _ ⟨by nlinarith [hB.2, ht.2], by nlinarith [hB.2]⟩)
    · rw [e₀ t (by linarith)]
      exact Or.inl (mem_image_of_mem _ ⟨by nlinarith [hA.1], by nlinarith [hA.1, ht.1]⟩)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := exists_lineParam hA.1 hu
      refine ⟨-1 - 2 * s, ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inr (by linarith))⟩, ?_⟩
      rw [e₀ _ (by linarith)]
      congr 1
      ring
    · obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := exists_lineParam hB.2 hu
      refine ⟨3 - 2 * s, ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inl (by linarith))⟩, ?_⟩
      rw [e₂ _ (by linarith)]
      congr 1
      ring

omit [Nonempty F] in
include h in
/-- **The arc continued along the sides beyond its ends.** -/
theorem exists_sideExtension {γ : ℝ → IdealRealization side} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (h0 : γ 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B) (hA : 0 < A) (hA' : A < A')
    (hA'1 : A' < 1) (hB'0 : 0 < B') (hB' : B' < B) (hB : B < 1)
    (hsep : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A' < B') :
    ∃ p : ℝ → IdealRealization side, ContinuousOn p (Icc (-3) 3) ∧ InjOn p (Icc (-3) 3) ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, (p t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ 1 ≤ |t|)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, p t = γ ((t + 1) / 2)) ∧
      p '' {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 < |t|} ⊆ endParts side a k n (Ioc A A') (Ico B' B) ∧
      endParts side a k n (Icc A A') (Icc B' B) ⊆
        p '' {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 ≤ |t|} ∧
      ∀ t ∈ Ioo (-3 : ℝ) 3, 1 ≤ |t| →
        p t ∈ endParts side a k n (Ico A A') (Ioc B' B) := by
  classical
  set p : ℝ → IdealRealization side := fun t =>
    if t < -1 then sidePt side (a 0) (k 0) (A + (-1 - t) / 2 * (A' - A))
    else if t ≤ 1 then γ ((t + 1) / 2)
    else sidePt side (a (n - 1)) (k (n - 1) + 2) (B + (t - 1) / 2 * (B' - B))
  have hp₁ : ∀ t ∈ Icc (-1 : ℝ) 1, p t = γ ((t + 1) / 2) := fun t ht => by
    simp only [p, if_neg (not_lt.2 ht.1), if_pos ht.2]
  have hp₀ : ∀ t ≤ (-1 : ℝ), p t = sidePt side (a 0) (k 0) (A + (-1 - t) / 2 * (A' - A)) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h'
    · rw [hp₁ (-1) (by norm_num)]
      norm_num [h0]
    · exact if_pos h'
  have hp₂ : ∀ t, (1 : ℝ) ≤ t →
      p t = sidePt side (a (n - 1)) (k (n - 1) + 2) (B + (t - 1) / 2 * (B' - B)) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h'
    · rw [hp₁ 1 (by norm_num)]
      norm_num [h1]
    · simp only [p, if_neg (show ¬ t < -1 by linarith), if_neg (not_le.2 h')]
  have hpA : ∀ t ∈ Icc (-3 : ℝ) (-1), A + (-1 - t) / 2 * (A' - A) ∈ Icc A A' := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hpB : ∀ t ∈ Icc (1 : ℝ) 3, B + (t - 1) / 2 * (B' - B) ∈ Icc B' B := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hIA : Icc A A' ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hA.trans_le hu.1, hu.2.trans_lt hA'1⟩
  have hIB : Icc B' B ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hB'0.trans_le hu.1, hu.2.trans_lt hB⟩
  have hhalf : ∀ t ∈ Icc (-1 : ℝ) 1, (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbd : ∀ t ∈ Icc (-3 : ℝ) 3,
      (p t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ 1 ≤ |t|) := by
    intro t ht
    rcases le_total t (-1) with h' | h'
    · rw [hp₀ t h']
      exact iff_of_true (sidePt_mem_boundary h.first (hIA (hpA t ⟨ht.1, h'⟩)))
        (le_abs.2 (Or.inr (by linarith)))
    rcases le_total 1 t with h'' | h''
    · rw [hp₂ t h'']
      exact iff_of_true (sidePt_mem_boundary h.last (hIB (hpB t ⟨h'', ht.2⟩)))
        (le_abs.2 (Or.inl h''))
    · rw [hp₁ t ⟨h', h''⟩, hγb _ (hhalf t ⟨h', h''⟩)]
      constructor
      · rintro (e | e)
        · rw [show t = -1 by linarith]; norm_num
        · rw [show t = 1 by linarith]; norm_num
      · intro e
        rcases le_abs.1 e with e' | e'
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
  refine ⟨p, ?_, ?_, hbd, hp₁, ?_, ?_, ?_⟩
  · have a₀ : ContinuousOn p (Icc (-3) (-1)) :=
      ((continuousOn_sidePt (a 0) (k 0)).comp (by fun_prop) fun t ht => hIA (hpA t ht)).congr
        fun t ht => hp₀ t ht.2
    have a₁ : ContinuousOn p (Icc (-1) 1) := (hγ.comp (by fun_prop) hhalf).congr hp₁
    have a₂ : ContinuousOn p (Icc 1 3) :=
      ((continuousOn_sidePt (a (n - 1)) (k (n - 1) + 2)).comp (by fun_prop)
        fun t ht => hIB (hpB t ht)).congr fun t ht => hp₂ t ht.1
    have := (a₀.union_of_isClosed a₁ isClosed_Icc isClosed_Icc).union_of_isClosed a₂
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  · intro s hs' t ht e
    have hiff : 1 ≤ |s| ↔ 1 ≤ |t| := by rw [← hbd s hs', ← hbd t ht, e]
    by_cases hb : 1 ≤ |s|
    swap
    · obtain ⟨s1, s2⟩ := abs_lt.1 (not_le.1 hb)
      obtain ⟨t1, t2⟩ := abs_lt.1 (not_le.1 (mt hiff.2 hb))
      rw [hp₁ s ⟨s1.le, s2.le⟩, hp₁ t ⟨t1.le, t2.le⟩] at e
      linarith [hγi (hhalf s ⟨s1.le, s2.le⟩) (hhalf t ⟨t1.le, t2.le⟩) e]
    rcases le_abs.1 hb with a' | a' <;> rcases le_abs.1 (hiff.1 hb) with b' | b'
    · rw [hp₂ s a', hp₂ t b'] at e
      obtain ⟨-, e'⟩ := eq_of_sidePt_eq h.last (hIB (hpB t ⟨b', ht.2⟩))
        (hIB (hpB s ⟨a', hs'.2⟩)) e
      nlinarith
    · rw [hp₂ s a', hp₀ t (by linarith)] at e
      obtain ⟨e', e''⟩ := eq_of_sidePt_eq h.first (hIA (hpA t ⟨ht.1, by linarith⟩))
        (hIB (hpB s ⟨a', hs'.2⟩)) e
      linarith [hsep e'.symm, (hpA t ⟨ht.1, by linarith⟩).2, (hpB s ⟨a', hs'.2⟩).1]
    · rw [hp₀ s (by linarith), hp₂ t b'] at e
      obtain ⟨e', e''⟩ := eq_of_sidePt_eq h.last (hIB (hpB t ⟨b', ht.2⟩))
        (hIA (hpA s ⟨hs'.1, by linarith⟩)) e
      linarith [hsep e', (hpA s ⟨hs'.1, by linarith⟩).2, (hpB t ⟨b', ht.2⟩).1]
    · rw [hp₀ s (by linarith), hp₀ t (by linarith)] at e
      obtain ⟨-, e'⟩ := eq_of_sidePt_eq h.first (hIA (hpA t ⟨ht.1, by linarith⟩))
        (hIA (hpA s ⟨hs'.1, by linarith⟩)) e
      nlinarith
  · rintro _ ⟨t, ⟨ht, ht1⟩, rfl⟩
    rcases lt_abs.1 ht1 with h' | h'
    · rw [hp₂ t h'.le]
      exact Or.inr (mem_image_of_mem _ ⟨(hpB t ⟨h'.le, ht.2⟩).1, by nlinarith⟩)
    · rw [hp₀ t (by linarith)]
      exact Or.inl (mem_image_of_mem _ ⟨by nlinarith, (hpA t ⟨ht.1, by linarith⟩).2⟩)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := exists_lineParam hA' hu
      refine ⟨-1 - 2 * s, ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inr (by linarith))⟩, ?_⟩
      rw [hp₀ _ (by linarith)]
      congr 1
      ring
    · obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := exists_lineParam hB' hu
      refine ⟨3 - 2 * s, ⟨⟨by linarith, by linarith⟩, le_abs.2 (Or.inl (by linarith))⟩, ?_⟩
      rw [hp₂ _ (by linarith)]
      congr 1
      ring
  · intro t ht ht1
    rcases le_abs.1 ht1 with h' | h'
    · rw [hp₂ t h']
      exact Or.inr (mem_image_of_mem _ ⟨by nlinarith [ht.2], (hpB t ⟨h', ht.2.le⟩).2⟩)
    · rw [hp₀ t (by linarith)]
      exact Or.inl (mem_image_of_mem _ ⟨(hpA t ⟨ht.1.le, by linarith⟩).1, by nlinarith [ht.1]⟩)

end Surface.IdealRealization
