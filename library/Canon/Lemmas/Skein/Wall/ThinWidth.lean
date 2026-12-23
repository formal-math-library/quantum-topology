/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistWindow
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# Thinner bands across the wall

The thin bands of a germ of a tangle which cross the wall `W × ℝ` vertically and transversally,
with distinct heights, do so for every smaller width, and the tangles of two widths are joined
by a wall isotopy.  So a statement on the thin bands of all small widths
(`Skein.KRel.ThinWallEquiv`) gives the equivalence of the thin bands of any width at which both
germs cross the wall vertically.

## Main results

* `Skein.KRel.isTangleParam_thinBand_of_le`: thinner bands of a tangle are a tangle.
* `Skein.KRel.isVerticalCrossing_thinBand_of_le`: thinner bands cross the wall vertically
  where the given ones do.
* `Skein.KRel.isExactAtWall_of_isVerticalCrossing`: a germ whose thin bands of the width `w`
  cross the wall vertically is exactly vertical at the wall up to the width `w`.
* `Skein.KRel.isWallIsotopic_thinBand_of_le`: the thin bands of two widths are joined by a wall
  isotopy.
* `Skein.KRel.ThinWallEquiv.wallEquiv`: from the thin bands of all small widths to those of a
  given width.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Exact verticality at the wall up to a width holds up to every smaller width. -/
theorem IsExactAtWall.mono {τ τ' : ℝ} (h : IsExactAtWall W c a τ) (hle : τ' ≤ τ) :
    IsExactAtWall W c a τ' :=
  fun k s hs hW => ⟨fun t ht => (h k s hs hW).1 t (ht.trans hle),
    (h k s hs hW).2.mono (Icc_subset_Icc (neg_le_neg hle) hle)⟩

/-- The bands of the width `w'` are the bands of the width `w` made thinner by the factor
`w' / w`. -/
theorem thinBand_eq_comp_thinMap {M : Type*} {k : ℕ} (b : Fin k → ℝ × ℝ → M) {w : ℝ}
    (hw : w ≠ 0) (w' : ℝ) :
    thinBand w' b = fun i => thinBand w b i ∘ thinMap fun _ => w' / w := by
  funext i p
  simp only [thinBand, comp_apply, thinMap, widthAffine, zero_add]
  rw [← mul_assoc, mul_div_cancel₀ _ hw]

/-- **Thinner bands of a tangle are a tangle.** -/
theorem isTangleParam_thinBand_of_le {X : Set S} {w w' : ℝ} (hw' : 0 < w') (hle : w' ≤ w)
    (hT : IsTangleParam I X (thinBand w c) (thinBand w a)) :
    IsTangleParam I X (thinBand w' c) (thinBand w' a) := by
  have hw : 0 < w := hw'.trans_le hle
  have hρ : w' / w ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hw' hw, (div_le_one hw).2 hle⟩
  have habs : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → w' / w * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    have h1 : |w' / w * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ.1]
      exact mul_le_one₀ hρ.2 (abs_nonneg _) (abs_le.2 hs)
    exact abs_le.1 h1
  rw [thinBand_eq_comp_thinMap c hw.ne' w', thinBand_eq_comp_thinMap a hw.ne' w']
  obtain ⟨h1, h2, h3, h4⟩ := hT
  have hsub : bandSystemSet (fun i => thinBand w c i ∘ thinMap fun _ => w' / w)
      (fun j => thinBand w a j ∘ thinMap fun _ => w' / w) ⊆
      bandSystemSet (thinBand w c) (thinBand w a) :=
    union_subset_union (bandSet_thin_subset fun _ _ => hρ) (arcBandSet_thin_subset fun _ _ => hρ)
  refine ⟨h1.thin (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => hρ)
    (fun _ => contDiff_const) (fun _ _ => hρ), fun j t ht s hs => ?_, fun j t ht => ?_,
    fun p hp q hq => h4 p (hsub hp) q (hsub hq)⟩
  · have e1 := h2 j t ht (w' / w * s) (habs s hs)
    simp only [comp_apply, thinMap, mul_zero]
    exact e1
  · intro s hs s' hs' hss
    simp only [comp_apply, thinMap]
    exact h3 j t ht (habs s hs) (habs s' hs') (mul_lt_mul_of_pos_left hss hρ.1)

/-- **Thinner bands cross the wall vertically where the given ones do.** -/
theorem isVerticalCrossing_thinBand_of_le {k : ℕ} {b : Fin k → ℝ × ℝ → S × ℝ} {w w' : ℝ}
    (hw' : 0 < w') (hle : w' ≤ w) {i : Fin k} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W (thinBand w b i) (p.1, w' / w * p.2)) :
    IsVerticalCrossing I W (thinBand w' b i) p := by
  have hw : 0 < w := hw'.trans_le hle
  have hρ : w' / w ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hw' hw, (div_le_one hw).2 hle⟩
  have habs : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → w' / w * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    have h1 : |w' / w * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ.1]
      exact mul_le_one₀ hρ.2 (abs_nonneg _) (abs_le.2 hs)
    exact abs_le.1 h1
  have hb : ∀ q : ℝ × ℝ, thinBand w' b i q = thinBand w b i (q.1, w' / w * q.2) := fun q => by
    rw [thinBand_eq_comp_thinMap b hw.ne' w']
    rfl
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun s hs => ?_, fun s hs s' hs' hss => ?_, ?_⟩
  · rw [hb, hb]
    exact h1 _ (habs s hs)
  · simp only [hb]
    exact h2 (habs s hs) (habs s' hs') (mul_lt_mul_of_pos_left hss hρ.1)
  · have e : (fun t => (thinBand w' b i (t, p.2)).1) =
        fun t => (thinBand w b i (t, (p.1, w' / w * p.2).2)).1 := by
      funext t
      rw [hb]
    rw [e]
    exact h3

/-- The three clauses of vertical transversality of the thin bands of the width `w` give those
of every smaller width. -/
theorem isVerticalCrossing_thinBand_of_le_all {w w' : ℝ} (hw' : 0 < w') (hle : w' ≤ w)
    (hvert : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
        ∀ q ∈ bandSystemSet (thinBand w c) (thinBand w a), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q) :
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w' c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w' c i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w' a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w' a j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w' c) (thinBand w' a),
        ∀ q ∈ bandSystemSet (thinBand w' c) (thinBand w' a), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  have hw : 0 < w := hw'.trans_le hle
  have hρ : w' / w ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hw' hw, (div_le_one hw).2 hle⟩
  have habs : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → w' / w * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    have h1 : |w' / w * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ.1]
      exact mul_le_one₀ hρ.2 (abs_nonneg _) (abs_le.2 hs)
    exact abs_le.1 h1
  have hsub : bandSystemSet (thinBand w' c) (thinBand w' a) ⊆
      bandSystemSet (thinBand w c) (thinBand w a) := by
    rw [thinBand_eq_comp_thinMap c hw.ne' w', thinBand_eq_comp_thinMap a hw.ne' w']
    exact union_subset_union (bandSet_thin_subset fun _ _ => hρ)
      (arcBandSet_thin_subset fun _ _ => hρ)
  obtain ⟨h1, h2, h3⟩ := hvert
  refine ⟨fun i p hp hpW => ?_, fun j p hp hpW => ?_, fun p hp q hq => h3 p (hsub hp) q (hsub hq)⟩
  · refine isVerticalCrossing_thinBand_of_le hw' hle (h1 i _ (habs _ hp) ?_)
    rw [thinBand_eq_comp_thinMap c hw.ne' w'] at hpW
    exact hpW
  · refine isVerticalCrossing_thinBand_of_le hw' hle (h2 j _ ⟨hp.1, habs _ hp.2⟩ ?_)
    rw [thinBand_eq_comp_thinMap a hw.ne' w'] at hpW
    exact hpW

omit [ChartedSpace H S] in
/-- **From vertical crossings to exact verticality.**  A germ whose thin bands of the width `w`
cross `W × ℝ` vertically at all their points over `W` is exactly vertical at the wall up to the
width `w`. -/
theorem isExactAtWall_of_isVerticalCrossing [ChartedSpace H S] {w : ℝ} (hw : 0 < w)
    (h₁ : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
      IsVerticalCrossing I W (thinBand w c i) p)
    (h₂ : ∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
      IsVerticalCrossing I W (thinBand w a j) p) : IsExactAtWall W c a w := by
  have key : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → S × ℝ) (i : Fin k) (s : ℝ),
      IsVerticalCrossing I W (thinBand w b i) (s, 0) →
      (∀ t, |t| ≤ w → (b i (s, t)).1 = (b i (s, 0)).1) ∧
        StrictMonoOn (fun t => (b i (s, t)).2) (Icc (-w) w) := by
    rintro k b i s ⟨h1, h2, -⟩
    have hmem : ∀ t : ℝ, |t| ≤ w → t / w ∈ Icc (-1 : ℝ) 1 := fun t ht => by
      have : |t / w| ≤ 1 := by
        rw [abs_div, abs_of_pos hw]
        exact (div_le_one hw).2 ht
      exact abs_le.1 this
    have hb : ∀ t : ℝ, thinBand w b i (s, t / w) = b i (s, t) := fun t => by
      rw [thinBand_apply, mul_div_cancel₀ _ hw.ne']
    have hb0 : thinBand w b i (s, 0) = b i (s, 0) := by
      rw [thinBand_apply, mul_zero]
    refine ⟨fun t ht => ?_, fun t ht t' ht' htt => ?_⟩
    · have := h1 (t / w) (hmem t ht)
      rwa [hb, hb0] at this
    · have := h2 (hmem t (abs_le.2 ht)) (hmem t' (abs_le.2 ht')) (div_lt_div_of_pos_right htt hw)
      simpa only [hb] using this
  rintro (i | j) s hs hW
  · exact key c i s (h₁ i (s, 0) (by simp) (by rwa [thinBand_apply, mul_zero]))
  · exact key a j s (h₂ j (s, 0) ⟨hs, by simp⟩ (by rwa [thinBand_apply, mul_zero]))

variable [IsManifold I ∞ S]

/-- **The thin bands of two widths are joined by a wall isotopy**, when the bands of the larger
width are a tangle crossing `W × ℝ` vertically and transversally with distinct heights. -/
theorem isWallIsotopic_thinBand_of_le (hg : IsTangleGerm I (I.boundary S) c a) {w w' : ℝ}
    (hw' : 0 < w') (hle : w' ≤ w)
    (hT : IsTangleParam I (I.boundary S) (thinBand w c) (thinBand w a))
    (hvert : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
        ∀ q ∈ bandSystemSet (thinBand w c) (thinBand w a), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ))
    (h1 : T'.1 = (bandSystemSet (thinBand w' c) (thinBand w' a), bandEnds (thinBand w' a) σ)) :
    StatedTangle.IsWallIsotopic W T T' := by
  have hfam := hg.isTangleGermFamily_const
  have hwd : ContDiff ℝ ∞ fun u : ℝ => w + u * (w' - w) := by fun_prop
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < w + u * (w' - w) ∧ w + u * (w' - w) ≤ w := by
    intro u hu
    constructor
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
  refine isWallIsotopic_of_thinBand_family (C := fun _ => c) (A := fun _ => a)
    (wd := fun u => w + u * (w' - w)) hfam.contMDiff hfam.contMDiffOn hwd
    (fun u hu => isTangleParam_thinBand_of_le (hpos u hu).1 (hpos u hu).2 hT)
    (fun u hu => isVerticalCrossing_thinBand_of_le_all (hpos u hu).1 (hpos u hu).2 hvert) σ ?_ ?_
  · simpa using h0
  · have : w + 1 * (w' - w) = w' := by ring
    simpa [this] using h1

/-- **From all small widths to a given width.**  If the thin bands of all small widths of two
germs of tangles are equivalent under the moves of the wall presentation, so are their thin
bands of a width at which both are tangles crossing `W × ℝ` vertically and transversally with
distinct heights. -/
theorem ThinWallEquiv.wallEquiv [FiniteDimensional ℝ E] [T2Space S]
    {o : Manifold.Orientation I S} {c' : Fin n → ℝ × ℝ → S × ℝ} {a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : ThinWallEquiv o W c c' a a') (hg : IsTangleGerm I (I.boundary S) c a)
    (hg' : IsTangleGerm I (I.boundary S) c' a') {w : ℝ} (hw : 0 < w)
    (hT : IsTangleParam I (I.boundary S) (thinBand w c) (thinBand w a))
    (hvert : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
        ∀ q ∈ bandSystemSet (thinBand w c) (thinBand w a), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (hT' : IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a'))
    (hvert' : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c' i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a' j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c') (thinBand w a'),
        ∀ q ∈ bandSystemSet (thinBand w c') (thinBand w a'), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h0 : T.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ))
    (h1 : T'.1 = (bandSystemSet (thinBand w c') (thinBand w a'), bandEnds (thinBand w a') σ)) :
    WallEquiv o W T T' := by
  obtain ⟨w₀, hw₀, h⟩ := h
  have hw'pos : 0 < min w w₀ := lt_min hw hw₀
  have hT₀ := isTangleParam_thinBand_of_le hw'pos (min_le_left w w₀) hT
  have hT₁ := isTangleParam_thinBand_of_le hw'pos (min_le_left w w₀) hT'
  have e₀ := isWallIsotopic_thinBand_of_le hg hw'pos (min_le_left w w₀) hT hvert σ h0
    (T' := StatedTangle.ofParam hT₀ σ) rfl
  have e₁ := isWallIsotopic_thinBand_of_le hg' hw'pos (min_le_left w w₀) hT' hvert' σ h1
    (T' := StatedTangle.ofParam hT₁ σ) rfl
  exact ((wallEquiv_of_isWallIsotopic o e₀).trans
    (h _ hw'pos (min_le_right w w₀) σ _ _ rfl rfl)).trans (wallEquiv_of_isWallIsotopic o e₁).symm

end Skein.KRel
