/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.ColumnGeometry
import Canon.Lemmas.Skein.Kauffman.CutClosing
import Canon.Lemmas.Skein.Kauffman.CutReverse
import Canon.Lemmas.Skein.Kauffman.CutWindows
import Canon.Lemmas.Skein.Kauffman.SameSide
import Canon.Lemmas.Skein.Kauffman.SmoothingPairing

/-!
# The bands of a smoothing of a crossing seen through a chart

A family of bands in standard position at a crossing is cut, outside the box of the crossing,
into the bands which miss the box and two strips (`Skein.KauffmanSphere.IsCrossingCut`); the two
strips are closed up again by the two bands of a smoothing
(`Skein.KauffmanSphere.IsCrossingCut.exists_bands`).  The crossing is seen through any chart of
`ℝ³` into a normed space which is smooth and, on the standard ball, injective with injective
derivative.

## Main results

* `Skein.KauffmanSphere.exists_bands_of_smoothing_box`: the bands of a smoothing with the box of
  the crossing replaced, and the pieces of the old bands outside the box as pieces of the new
  ones.
* `Skein.KauffmanSphere.exists_bands_of_smoothing_chart`: the bands of a smoothing with the image
  of the standard ball replaced: the set they sweep out, their cores, and their form near each
  point of a core.
-/

open scoped Manifold ContDiff Topology

open Diagram Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The bands of a smoothing of a crossing, in a chart.**  Let `φ` be a smooth map of `ℝ³`
into a normed space which is injective, with injective derivative, on the standard ball, and let
the family of bands `b` meet the image of the box in the standard
crossing, the two bands of the crossing being lengthwise pieces of bands of `b`, with the same
side of the band up on both strands if they lie on one band.  Replacing the crossing, in the box,
by one of its two standard smoothings gives a set which is again swept out by a family of bands;
the cores of the new bands are the old cores outside the box and the cores of the smoothing
inside; near every point of a core a new band is an old band, up to an affine change of the
lengthwise parameter and a sign of the transverse one, or the point lies in the box and the new
band is there a band of the smoothing, seen through the chart.  Moreover every lengthwise piece
of an old band whose core misses the box is, in its full width, a lengthwise piece of a new
band, run through at constant speed `w` with a transverse sign `e`; and `w e` is positive unless
the old band passes the crossing with its face down. -/
theorem exists_bands_of_smoothing_box {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) (hder : ∀ p ∈ standardBall, Injective (fderiv ℝ φ p))
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' crossBox = φ '' (crossingTangle ∩ crossBox))
    (hside : SameSideUp b φ) {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b' ∧
      bandSet b' = (bandSet b \ φ '' crossBox) ∪ φ '' (T ∩ crossBox) ∧
      (∀ x, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ∨ x ∈ φ '' (C ∩ crossBox)) ∧
      (∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
        (b' i (s, 0) ∈ φ '' crossBox ∧ ∃ (d d' : Fin 4) (θ : ℝ → ℝ),
          (d' = d + 1 ∨ d' = d + 3) ∧ ContDiff ℝ ∞ θ ∧ deriv θ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, q.2)))) ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t)) ∧
          (w * e < 0 → FaceDown b φ i) := by
  -- the outside of the crossing
  obtain ⟨m, bZ, Λ₀, len, lS₀, lE₀, dS₀, dE₀, hcut₀, hset₀, hcore₀, hZ, hΛ₀⟩ :=
    exists_isCrossingCut_of_chart hb hinj hover hunder hinter hside
  -- the pairing of the four directions by the smoothing
  obtain ⟨μ, hμμ, hμ, hpair⟩ := exists_pairing_of_smoothing hT
  have hμne : ∀ d, μ d ≠ d := by
    have h13 : ∀ d : Fin 4, d + 1 ≠ d ∧ d + 3 ≠ d := by decide
    intro d
    rcases hμ d with h | h <;> rw [h]
    · exact (h13 d).1
    · exact (h13 d).2
  -- the strips of the cut, directed so that the smoothing joins ends to beginnings
  obtain ⟨Λ, lS, lE, dS, dE, hcut, hrange, himg, hcoreΛ, hrev⟩ :=
    hcut₀.exists_reverse_of_involution hμne hμμ
  have haff : ∀ k, ∃ a w e : ℝ, w ≠ 0 ∧ |e| = 1 ∧
      ∀ q : ℝ × ℝ, Λ k q = Λ₀ k (a + w * q.1, e * q.2) := by
    intro k
    rcases hrev k with hk | hk
    · exact ⟨0, 1, 1, one_ne_zero, abs_one, fun q => by rw [hk, zero_add, one_mul, one_mul]⟩
    · refine ⟨len k, -1, -1, by norm_num, by norm_num, fun q => ?_⟩
      rw [hk, neg_one_mul, neg_one_mul, ← sub_eq_add_neg]
  choose f hf using hrange
  have hfinj : Injective f := by
    intro k k' h
    have h1 : μ (dE k) = μ (dE k') := by rw [← hf k, ← hf k', h]
    have h2 : dE k = dE k' := by rw [← hμμ (dE k), h1, hμμ]
    exact hcut.stop_injective h2
  let π : Equiv.Perm (Fin 2) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hπ : ∀ k, dS (π k) = μ (dE k) := hf
  have hperp : ∀ k, dS (π k) = dE k + 1 ∨ dS (π k) = dE k + 3 := fun k => by
    rw [hπ k]
    exact hμ _
  have h10 : dE 1 ≠ dE 0 := fun h => absurd (hcut.stop_injective h) (by decide)
  have h1μ : dE 1 ≠ μ (dE 0) := fun h => hcut.start_ne_stop (π 0) 1 (by rw [hπ 0, h])
  obtain ⟨hTeq, hCeq, hdisj⟩ := hpair (dE 0) (dE 1) h10 h1μ
  rw [← hπ 0, ← hπ 1] at hTeq hCeq hdisj
  -- the new bands
  obtain ⟨n', b', hb', hset, hcore, hlocal, hwZ, hwΛ⟩ :=
    hcut.exists_bands hφ hinj hder π hperp hdisj
  refine ⟨n', b', hb', ?_, fun x => ?_, fun i' s' => ?_, fun i α β hαβ hwin => ?_⟩
  · rw [hset, hset₀, hTeq, union_inter_distrib_right, image_union, iUnion_congr himg]
    congr 1
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  · rw [hcore x, hcore₀ x, hCeq, union_inter_distrib_right, image_union, mem_union, or_assoc]
    simp only [Fin.exists_fin_two, hcoreΛ]
  · rcases hlocal i' s' with ⟨j, a, w, hw, hev⟩ | ⟨k, a, w, hw, -, hev⟩ |
      ⟨hbox, k, θ, hθ, hθ', hmem, hev⟩
    · obtain ⟨i, hi⟩ := hZ j
      refine Or.inl ⟨i, a, w, 1, hw.ne', abs_one, ?_⟩
      filter_upwards [hev] with q hq
      rw [hq, hi, one_mul]
    · obtain ⟨a₁, w₁, e₁, hw₁, he₁, h1⟩ := haff k
      obtain ⟨i, a₂, w₂, e₂, hw₂, he₂, h2⟩ := hΛ₀ k
      refine Or.inl ⟨i, a₂ + w₂ * (a₁ + w₁ * a), w₂ * (w₁ * w), e₂ * e₁,
        mul_ne_zero hw₂ (mul_ne_zero hw₁ hw.ne'), by rw [abs_mul, he₂, he₁, one_mul], ?_⟩
      filter_upwards [hev] with q hq
      rw [hq, h1, h2]
      congr 2 <;> ring
    · exact Or.inr ⟨hbox, dE k, dS (π k), θ, hperp k, hθ, hθ', hmem, hev⟩
  · -- the windows of the old bands
    choose ι a w e hw he hΛ using hΛ₀
    rcases hcut₀.exists_of_window hb hset₀ hZ hw he hΛ hαβ hwin with ⟨j, hj⟩ | ⟨k, N, hk, hmem⟩
    · -- the band misses the box
      obtain ⟨i', a', h⟩ := hwZ j
      refine ⟨i', a', 1, 1, one_ne_zero, abs_one, fun s _ t ht => ?_,
        fun h => absurd h (by norm_num)⟩
      rw [one_mul, one_mul, h s t (abs_le.2 ht), hj]
    · -- the window lies on a strip of the cut
      obtain ⟨i', a', w', hw', h⟩ := hwΛ k
      have hwk := hw k
      have hee : e k * e k = 1 := by
        rcases (abs_eq zero_le_one).1 (he k) with h1 | h1 <;> rw [h1] <;> norm_num
      have het : ∀ t ∈ Icc (-1 : ℝ) 1, |e k * t| ≤ 1 := fun t ht => by
        rw [abs_mul, he k, one_mul]
        exact abs_le.2 ht
      have hstrip : ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1,
          Λ₀ k ((s - a k - N) / w k, e k * t) = b i (s, t) := by
        intro s _ t _
        rw [hΛ k, hk, mul_div_cancel₀ _ hwk, ← mul_assoc, hee, one_mul]
        have h1 := apply_add_int_of_periodic (hb.2.1 i) N (s - N) t
        rw [sub_add_cancel] at h1
        rw [h1]
        congr 2
        ring
      have hsign : w' / w k * e k < 0 → FaceDown b φ i := by
        intro hneg
        refine hk ▸ hcut₀.faceDown_of_mul_neg hb hover hunder (he k) (hΛ k) ?_
        have h2 : 0 < w k ^ 2 / w' := div_pos (by positivity) hw'
        have h3 : w k * e k = w' / w k * e k * (w k ^ 2 / w') := by
          field_simp
        rw [h3]
        exact mul_neg_of_neg_of_pos hneg h2
      rcases hrev k with hr | hr
      · refine ⟨i', a' - w' * (a k + N) / w k, w' / w k, e k, div_ne_zero hw'.ne' hwk, he k,
          fun s hs t ht => ?_, hsign⟩
        have hx := hmem s hs
        rw [← hstrip s hs t ht, ← hr, ← h _ _ hx.1.le hx.2.le (het t ht)]
        congr 2
        field_simp
        ring
      · refine ⟨i', a' + w' * len k + w' * (a k + N) / w k, -(w' / w k), -e k,
          neg_ne_zero.2 (div_ne_zero hw'.ne' hwk), by rw [abs_neg, he k],
          fun s hs t ht => ?_, fun hneg => hsign (by rwa [neg_mul_neg] at hneg)⟩
        have hx := hmem s hs
        have h1 : Λ₀ k ((s - a k - N) / w k, e k * t) =
            Λ k (len k - (s - a k - N) / w k, -(e k * t)) := by
          rw [hr]
          simp only [sub_sub_cancel, neg_neg]
        rw [← hstrip s hs t ht, h1, ← h _ _ (by linarith [hx.2]) (by linarith [hx.1])
          (by rw [abs_neg]; exact het t ht)]
        congr 2
        · field_simp
          ring
        · ring

/-- A point of the upper or of the lower band of the standard crossing in the standard ball is
a point of the standard crossing. -/
private theorem exists_of_mem_crossingTangle_standardBall {p : E3} (hp : p ∈ crossingTangle)
    (hball : p ∈ standardBall) :
    ∃ x ∈ Icc (-3 : ℝ) 3, ∃ u ∈ Icc (-1 : ℝ) 1, (p = overStrip (x, u) ∨ p = underStrip (x, u)) ∧
      (u = 0 → p ∈ crossArcs) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p 0, abs_le.1 (hball 0), 4 * p 1, abs_le.1 ?_, Or.inl (ext3 ?_ ?_ ?_), fun h0 => ?_⟩
    · rw [abs_mul, abs_of_pos h4]
      linarith
    · simp [overStrip]
    · simp [overStrip]
    · simpa [overStrip] using h2
    · exact Or.inl ⟨by linarith, h2⟩
  · refine ⟨p 1, abs_le.1 (hball 1), 4 * p 0, abs_le.1 ?_, Or.inr (ext3 ?_ ?_ ?_), fun h0 => ?_⟩
    · rw [abs_mul, abs_of_pos h4]
      linarith
    · simp [underStrip]
    · simp [underStrip]
    · simpa [underStrip] using h2
    · exact Or.inr ⟨by linarith, h2⟩

/-- A point of the cores of the standard crossing in the standard ball is a point of the core of
the upper or of the lower band. -/
private theorem exists_of_mem_crossArcs_standardBall {p : E3} (hp : p ∈ crossArcs)
    (hball : p ∈ standardBall) :
    ∃ x ∈ Icc (-3 : ℝ) 3, p = overStrip (x, 0) ∨ p = underStrip (x, 0) := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p 0, abs_le.1 (hball 0), Or.inl (ext3 ?_ ?_ ?_)⟩
    · simp [overStrip]
    · simpa [overStrip] using h1
    · simpa [overStrip] using h2
  · refine ⟨p 1, abs_le.1 (hball 1), Or.inr (ext3 ?_ ?_ ?_)⟩
    · simpa [underStrip] using h1
    · simp [underStrip]
    · simpa [underStrip] using h2

/-- Outside the box the cores of the two standard smoothings are the cores of the standard
crossing: the two coordinate axes. -/
theorem mem_arcs_iff_mem_crossArcs_of_notMem_crossBox {C : Set E3}
    (hC : C = zeroArcs ∨ C = inftyArcs) {p : E3} (hp : p ∉ crossBox) :
    p ∈ C ↔ p ∈ crossArcs := by
  by_cases h2 : 2 < |p 0| ∨ 2 < |p 1|
  · exact mem_smoothing_iff_mem_crossArcs hC h2
  · rw [not_or, not_lt, not_lt] at h2
    have h3 : 5 / 2 < |p 2| := by
      by_contra hcon
      refine hp fun k => ?_
      fin_cases k
      · exact h2.1.trans (by norm_num)
      · exact h2.2.trans (by norm_num)
      · exact not_lt.1 hcon
    have hnC : p ∉ C := by
      intro h
      have hz : p 2 = 0 := by
        rcases hC with rfl | rfl
        · exact h.1
        · exact h.1
      rw [hz, abs_zero] at h3
      linarith
    have hnA : p ∉ crossArcs := by
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · rw [h] at h3
        linarith [abs_hill_le (p 0)]
      · rw [h, abs_neg] at h3
        linarith [abs_hill_le (p 1)]
    exact ⟨fun h => absurd h hnC, fun h => absurd h hnA⟩

/-- The points of the cores of a family of bands in the image of the standard ball of a chart in
which the family is the standard crossing are the images of the cores of the standard
crossing. -/
theorem core_mem_image_standardBall_iff {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V}
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) (x : V) :
    ((∃ i s, b i (s, 0) = x) ∧ x ∈ φ '' standardBall) ↔ x ∈ φ '' (crossArcs ∩ standardBall) := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, ho⟩ := hover
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hu⟩ := hunder
  have hne : ∀ {e : ℝ}, |e| = 1 → e ≠ 0 := fun he h0 => by
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨⟨i, s, rfl⟩, hx⟩
    have hmem : b i (s, 0) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, s, 0, by simp, rfl⟩, hx⟩
    rw [hinter] at hmem
    obtain ⟨p, ⟨hp, hball⟩, hpe⟩ := hmem
    obtain ⟨y, hy, u, hu', hpy, hcross⟩ := exists_of_mem_crossingTangle_standardBall hp hball
    refine ⟨p, ⟨hcross ?_, hball⟩, hpe⟩
    rcases hpy with hpy | hpy
    · rw [hpy, ← ho y hy u hu'] at hpe
      obtain ⟨-, htt, -⟩ := hb.2.2.2.1 _ _ _ _ _ _
        (by rw [abs_mul, he₁, one_mul]; exact abs_le.2 hu') (by simp) hpe
      exact (mul_eq_zero.1 htt).resolve_left (hne he₁)
    · rw [hpy, ← hu y hy u hu'] at hpe
      obtain ⟨-, htt, -⟩ := hb.2.2.2.1 _ _ _ _ _ _
        (by rw [abs_mul, he₂, one_mul]; exact abs_le.2 hu') (by simp) hpe
      exact (mul_eq_zero.1 htt).resolve_left (hne he₂)
  · rintro ⟨p, ⟨hp, hball⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hball⟩
    obtain ⟨y, hy, hpy | hpy⟩ := exists_of_mem_crossArcs_standardBall hp hball
    · exact ⟨i₁, t₁ + c₁ * y, by rw [hpy, ← ho y hy 0 h0, mul_zero]⟩
    · exact ⟨i₂, t₂ + c₂ * y, by rw [hpy, ← hu y hy 0 h0, mul_zero]⟩

/-- **The bands of a smoothing, in any chart.**  Let the family of bands `b` of a normed space
meet the image of the standard ball under a chart `φ` in the standard crossing, the two bands of
the crossing being lengthwise pieces of bands of `b`, with the same side up at a self-crossing.
Then each smoothing is swept out by a family of bands; its cores are the old cores outside the
ball and the cores of the smoothing inside; and near every point of a core a new band is an old
band or, at a point of the box `crossBox` inside the ball, a band of the smoothing, up to a
change of the lengthwise parameter. -/
theorem exists_bands_of_smoothing_chart {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) (hder : ∀ p ∈ standardBall, Injective (fderiv ℝ φ p))
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : SameSideUp b φ) {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b' ∧
      bandSet b' = (bandSet b \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ∧
      (∀ x, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) ∧
      ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
        ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
          ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) := by
  have hsubB : φ '' crossBox ⊆ φ '' standardBall := image_mono crossBox_subset_standardBall
  -- in the box the bands are the standard crossing
  have hinter' : bandSet b ∩ φ '' crossBox = φ '' (crossingTangle ∩ crossBox) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      have hmem : φ p ∈ bandSet b ∩ φ '' standardBall :=
        ⟨hx, mem_image_of_mem _ (crossBox_subset_standardBall hp)⟩
      rw [hinter] at hmem
      obtain ⟨p', ⟨hp', hball'⟩, hpe⟩ := hmem
      obtain rfl : p' = p := hinj hball' (crossBox_subset_standardBall hp) hpe
      exact ⟨p', ⟨hp', hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
      have hmem : φ p ∈ φ '' (crossingTangle ∩ standardBall) :=
        ⟨p, ⟨hp, crossBox_subset_standardBall hbox⟩, rfl⟩
      rw [← hinter] at hmem
      exact ⟨hmem.1, mem_image_of_mem _ hbox⟩
  obtain ⟨n', b', hb', hset, hcore, hlocal, -⟩ :=
    exists_bands_of_smoothing_box hb hφ hinj hder hover hunder hinter' hside hT
  have hTflat : ∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross) := by
    intro p hp
    rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact mem_zeroSmoothing_iff_of_notMem_crossBox hp
    · exact mem_inftySmoothing_iff_of_notMem_crossBox hp
  have hC : C = zeroArcs ∨ C = inftyArcs := by
    rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨n', b', hb', ?_, fun x => ?_, fun i s => ?_⟩
  · -- the set swept out
    rw [hset, ← sdiff_union_inter ((bandSet b \ φ '' crossBox) ∪ φ '' (T ∩ crossBox))
      (φ '' standardBall), refill_diff_image_standardBall,
      refill_inter_image_standardBall hinj hinter hTflat]
  · -- the cores
    have hcoreB := core_mem_image_standardBall_iff hb hover hunder hinter
    rw [hcore x]
    constructor
    · rintro (⟨hx, hn⟩ | ⟨p, ⟨hp, hbox⟩, rfl⟩)
      · by_cases hxB : x ∈ φ '' standardBall
        · obtain ⟨p, ⟨hp, hball⟩, rfl⟩ := (hcoreB x).1 ⟨hx, hxB⟩
          have hpn : p ∉ crossBox := fun h => hn (mem_image_of_mem _ h)
          exact Or.inr ⟨p, ⟨(mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hpn).2 hp, hball⟩,
            rfl⟩
        · exact Or.inl ⟨hx, hxB⟩
      · exact Or.inr ⟨p, ⟨hp, crossBox_subset_standardBall hbox⟩, rfl⟩
    · rintro (⟨hx, hn⟩ | ⟨p, ⟨hp, hball⟩, rfl⟩)
      · exact Or.inl ⟨hx, fun h => hn (hsubB h)⟩
      · by_cases hbox : p ∈ crossBox
        · exact Or.inr ⟨p, ⟨hp, hbox⟩, rfl⟩
        · have hpA : p ∈ crossArcs := (mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hbox).1 hp
          refine Or.inl ⟨((hcoreB (φ p)).2 ⟨p, ⟨hpA, hball⟩, rfl⟩).1, ?_⟩
          rintro ⟨p', hp', hpe⟩
          exact hbox (hinj (crossBox_subset_standardBall hp') hball hpe ▸ hp')
  · -- the local form
    rcases hlocal i s with h | ⟨-, d, d', θ, hd, hθ, hθ', hmem, hev⟩
    · exact Or.inl h
    · refine Or.inr ⟨d, d', θ, 1, hd, abs_one, hθ.contDiffAt, hθ', hmem, ?_⟩
      filter_upwards [hev] with q hq
      rw [hq, one_mul]
end KauffmanSphere

end Skein
