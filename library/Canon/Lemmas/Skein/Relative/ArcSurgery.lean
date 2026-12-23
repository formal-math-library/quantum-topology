/-
Strip surgery in a window of a rectangle of a relative framed link.
-/
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Strip surgery in a window of a rectangle

Let a rectangle `a j₀` of a parametrised relative framed link run through an oriented
coordinate ball `φ` in the interior of the region as the flat strip, the link meeting the ball in
this strip only (`Skein.ArcSurgery.IsArcWide`).  The *surgery* along a strip `S` and loops `ℓ j`
of the standard ball of `ℝ³` (`Skein.StripSurgery.IsStripOn`, the notions of the surgery on a
closed band, `Canon.Lemmas.Skein.StripSurgery`) replaces the flat strip by the image of `S` and
adds the images of the loops as closed bands.  This file is the twin, for a band with two ends,
of the surgery on a closed band; since a rectangle is only asked to be smooth on
`[0, 1] × [-1, 1]`, no clamping of the transverse parameter is needed.

## Main definitions

* `Skein.ArcSurgery.IsArcWide I o N ξ b a φ j₀ t₀ c e`: the rectangle `a j₀` runs through the
  ball `φ` as the flat strip, `a j₀ (t₀ + c * t, e * s) = φ (t, s / 4, 0)`.
* `Skein.ArcSurgery.arcs`, `Skein.ArcSurgery.bands`, `Skein.ArcSurgery.surgerySet`: the
  rectangles and the closed bands of the surgery, and the subset they sweep out.

## Main results

* `Skein.ArcSurgery.isRelLinkParamOn_surgery`: for strips and loops which are bands at the
  parameters `|s| ≤ w`, the surgery is a relative framed link on the bands of width `w`
  (`Skein.IsRelLinkParamOn`); `Skein.ArcSurgery.isRelLinkParam_surgery` is the case `w = 1`.
* `Skein.ArcSurgery.surgerySet_eq`, `Skein.ArcSurgery.surgerySet_inter`,
  `Skein.ArcSurgery.surgerySet_diff`, `Skein.ArcSurgery.surgerySet_flat`: the subset swept out
  by the surgery.
* `Skein.ArcSurgery.mk_surgerySet_eq_of_stripIsotopic`: strips and loops joined by a family of
  germs of strips give surgeries with the same class in the relative skein module.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.ArcSurgery

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m m' : ℕ} {ξ : Fin k → ℝ → W}

variable (I) in
/-- The rectangle `a j₀` of the parametrised relative framed link `b`, `a` runs through the
oriented coordinate ball `φ` as the flat strip: the point `a j₀ (t₀ + c * t, e * s)` is the image
under `φ` of the point `(t, s / 4, 0)`, for `(t, s)` in `[-3, 3] × [-1, 1]`; the image of the
standard ball lies in the interior of the region, and the link meets it only in the image of
this strip. -/
structure IsArcWide (o : Manifold.Orientation I W) (N : Set W) (ξ : Fin k → ℝ → W)
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (φ : EuclideanSpace ℝ (Fin 3) → W)
    (j₀ : Fin m) (t₀ c e : ℝ) : Prop where
  /-- The closed bands and the rectangles parametrise a relative framed link. -/
  isRelLinkParam : IsRelLinkParam I N ξ b a
  /-- The map `φ` is an oriented coordinate ball. -/
  isOrientedBall : IsOrientedBall o φ
  /-- The image of the standard ball lies in the interior of the region. -/
  subset : φ '' standardBall ⊆ interior N
  /-- The speed of the flat strip along the rectangle is not zero. -/
  c_ne : c ≠ 0
  /-- The flat strip runs across the rectangle in one of its two directions. -/
  abs_e : |e| = 1
  /-- The flat strip is a piece of the rectangle `a j₀`, run through lengthwise. -/
  strip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    0 ≤ t₀ + c * t ∧ t₀ + c * t ≤ 1 ∧ a j₀ (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0]
  /-- The link meets the image of the standard ball in the image of the flat strip only. -/
  inter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall =
    φ '' ((fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))

/-- The rectangles of the surgery: the rectangle `a j₀` is replaced, on the window `|t| ≤ 9/4`
of the flat strip, by the image under `φ` of the strip `S`. -/
def arcs (a : Fin m → ℝ × ℝ → W) (φ : EuclideanSpace ℝ (Fin 3) → W) (j₀ : Fin m) (t₀ c e : ℝ)
    (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin m) (p : ℝ × ℝ) : W :=
  open Classical in
  if j = j₀ ∧ |(p.1 - t₀) / c| ≤ 9 / 4 then φ (S ((p.1 - t₀) / c, e * p.2)) else a j p

/-- The closed bands of the surgery: the closed bands `b i` and the images under `φ` of the
loops `ℓ j`. -/
def bands (b : Fin n → ℝ × ℝ → W) (φ : EuclideanSpace ℝ (Fin 3) → W)
    (ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Fin (n + m') → ℝ × ℝ → W :=
  Fin.append b fun j p => φ (ℓ j p)

section

variable {o : Manifold.Orientation I W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {φ : EuclideanSpace ℝ (Fin 3) → W} {j₀ : Fin m} {t₀ c e : ℝ}
  {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- The first closed bands of the surgery are the old closed bands. -/
theorem bands_castAdd (i : Fin n) : bands b φ ℓ (Fin.castAdd m' i) = b i := by
  unfold bands
  exact Fin.append_left _ _ i

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- The last closed bands of the surgery are the images of the loops. -/
theorem bands_natAdd (j : Fin m') : bands b φ ℓ (Fin.natAdd n j) = fun p => φ (ℓ j p) := by
  unfold bands
  exact Fin.append_right _ _ j

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- On the window `|t| ≤ 9/4` the rectangle `j₀` of the surgery is the image of the strip. -/
theorem arcs_of_le {p : ℝ × ℝ} (hp : |(p.1 - t₀) / c| ≤ 9 / 4) :
    arcs a φ j₀ t₀ c e S j₀ p = φ (S ((p.1 - t₀) / c, e * p.2)) := by
  unfold arcs
  rw [if_pos ⟨rfl, hp⟩]

omit [T2Space W] [IsManifold I ∞ W] [TopologicalSpace W] [ChartedSpace H W] in
/-- Off the window `|t| ≤ 9/4` the rectangles of the surgery are the old rectangles. -/
theorem arcs_of_not {j : Fin m} {p : ℝ × ℝ} (hp : ¬(j = j₀ ∧ |(p.1 - t₀) / c| ≤ 9 / 4)) :
    arcs a φ j₀ t₀ c e S j p = a j p := by
  unfold arcs
  rw [if_neg hp]

/-- The sign `e` has square `1`. -/
theorem IsArcWide.e_mul_e (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) : e * e = 1 := by
  rcases (abs_eq (zero_le_one' ℝ)).1 h.abs_e with rfl | rfl <;> norm_num

/-- The sign `e` is not zero. -/
theorem IsArcWide.e_ne (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) : e ≠ 0 := by
  intro he
  have := h.e_mul_e
  rw [he, mul_zero] at this
  exact zero_ne_one this

/-- The points of the old rectangle over the window are the images of the points of the flat
strip, and their parameters are parameters of the rectangle. -/
theorem IsArcWide.apply_eq (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) {σ s : ℝ}
    (hσ : |(σ - t₀) / c| ≤ 3) (hs : |s| ≤ 1) :
    σ ∈ Icc (0 : ℝ) 1 ∧ a j₀ (σ, s) = φ !₂[(σ - t₀) / c, e * s / 4, 0] := by
  have hes : e * s ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.1
    rwa [abs_mul, h.abs_e, one_mul]
  obtain ⟨h0, h1, h2⟩ := h.strip _ (abs_le.1 hσ) _ hes
  have e1 : t₀ + c * ((σ - t₀) / c) = σ := by
    field_simp [h.c_ne]
    ring
  rw [e1, ← mul_assoc, h.e_mul_e, one_mul] at h2
  rw [e1] at h0 h1
  exact ⟨⟨h0, h1⟩, h2⟩

/-- The points of the image of the standard ball are off the boundary of the region. -/
theorem IsArcWide.notMem_regionBoundary (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall) : φ x ∉ regionBoundary I N :=
  (mem_diff_regionBoundary_iff.2 ⟨h.subset (mem_image_of_mem φ hx),
    isInteriorPoint_of_isOrientedBall h.isOrientedBall x⟩).2

/-- The window lies strictly inside the parameter interval of the rectangle. -/
theorem IsArcWide.mem_Ioo (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) {σ : ℝ}
    (hσ : |(σ - t₀) / c| ≤ 3) : σ ∈ Ioo (0 : ℝ) 1 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨hmem, heq⟩ := h.apply_eq hσ h0
  have hball : (!₂[(σ - t₀) / c, e * 0 / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    flat_mem_standardBall hσ (by simp)
  have hnot := h.notMem_regionBoundary hball
  rw [← heq] at hnot
  have hbd := (h.isRelLinkParam.2.2.2.2.2.2.1 j₀ (σ, 0) ⟨hmem, by norm_num⟩).2
  refine ⟨lt_of_le_of_ne hmem.1 fun h0' => hnot (hbd.2 (Or.inl h0'.symm)),
    lt_of_le_of_ne hmem.2 fun h1' => hnot (hbd.2 (Or.inr h1'))⟩

/-- The window keeps a positive distance from the two ends of the rectangle. -/
theorem IsArcWide.exists_margin (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, |(σ - t₀) / c| ≤ 3 → δ < σ ∧ σ < 1 - δ := by
  have hc := abs_pos.2 h.c_ne
  have e1 : |(t₀ - 3 * |c| - t₀) / c| ≤ 3 := by
    rw [abs_div, sub_sub_cancel_left, abs_neg, abs_mul, abs_abs, div_le_iff₀ hc]
    norm_num
  have e2 : |(t₀ + 3 * |c| - t₀) / c| ≤ 3 := by
    rw [abs_div, add_sub_cancel_left, abs_mul, abs_abs, div_le_iff₀ hc]
    norm_num
  have m1 := h.mem_Ioo e1
  have m2 := h.mem_Ioo e2
  refine ⟨min (t₀ - 3 * |c|) (1 - (t₀ + 3 * |c|)) / 2, by
    have := lt_min m1.1 (sub_pos.2 m2.2)
    positivity, fun σ hσ => ?_⟩
  rw [abs_div, div_le_iff₀ hc] at hσ
  have h3 := abs_le.1 hσ
  have h4 := min_le_left (t₀ - 3 * |c|) (1 - (t₀ + 3 * |c|))
  have h5 := min_le_right (t₀ - 3 * |c|) (1 - (t₀ + 3 * |c|))
  have h6 := lt_min m1.1 (sub_pos.2 m2.2)
  constructor <;> linarith [h3.1, h3.2]

/-- The points of the rectangles of the surgery are of two kinds: images under `φ` of points of
the strip `S`, on the rectangle `j₀` over the window, and points of the old rectangles outside
the image of the standard ball. -/
theorem arcs_cases (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (j : Fin m) {σ s : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : |s| ≤ 1) :
    (j = j₀ ∧ |(σ - t₀) / c| ≤ 3 ∧
        arcs a φ j₀ t₀ c e S j (σ, s) = φ (S ((σ - t₀) / c, e * s))) ∨
      (¬(j = j₀ ∧ |(σ - t₀) / c| ≤ 3) ∧ arcs a φ j₀ t₀ c e S j (σ, s) = a j (σ, s) ∧
        a j (σ, s) ∉ φ '' standardBall) := by
  by_cases h1 : j = j₀ ∧ |(σ - t₀) / c| ≤ 9 / 4
  · obtain ⟨rfl, h1⟩ := h1
    exact Or.inl ⟨rfl, by linarith, arcs_of_le h1⟩
  · have harc : arcs a φ j₀ t₀ c e S j (σ, s) = a j (σ, s) := arcs_of_not h1
    by_cases h2 : j = j₀ ∧ |(σ - t₀) / c| ≤ 3
    · obtain ⟨rfl, h2⟩ := h2
      have h3 : 2 ≤ |(σ - t₀) / c| := by
        have := not_le.1 fun hle => h1 ⟨rfl, hle⟩
        linarith
      refine Or.inl ⟨rfl, h2, ?_⟩
      rw [harc, (h.apply_eq h2 hs).2, hend _ _ h3]
    · refine Or.inr ⟨h2, harc, ?_⟩
      rintro ⟨x, hx, hxe⟩
      have hmem : a j (σ, s) ∈ (bandSet b ∪ arcSet a) ∩ φ '' standardBall :=
        ⟨Or.inr ⟨j, σ, s, hσ.1, hσ.2, hs, rfl⟩, x, hx, hxe⟩
      rw [h.inter] at hmem
      obtain ⟨_, ⟨⟨t', s'⟩, ⟨ht', hs'⟩, rfl⟩, hq⟩ := hmem
      obtain ⟨g0, g1, g2⟩ := h.strip t' ht' s' hs'
      have hes' : e * s' ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.1
        rw [abs_mul, h.abs_e, one_mul]
        exact abs_le.2 hs'
      obtain ⟨hj, hp⟩ := h.isRelLinkParam.2.2.2.2.1 j₀ j (t₀ + c * t', e * s') ⟨⟨g0, g1⟩, hes'⟩
        (σ, s) ⟨hσ, abs_le.1 hs⟩ (by rw [g2]; exact hq)
      refine h2 ⟨hj.symm, ?_⟩
      have hσe : t₀ + c * t' = σ := congrArg Prod.fst hp
      rw [← hσe, add_sub_cancel_left, mul_div_cancel_left₀ _ h.c_ne]
      exact abs_le.2 ht'


/-- The closed bands of the link miss the image of the standard ball. -/
theorem IsArcWide.band_notMem (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (i : Fin n) (τ : ℝ)
    {s : ℝ} (hs : |s| ≤ 1) : b i (τ, s) ∉ φ '' standardBall := by
  rintro ⟨x, hx, hxe⟩
  have hmem : b i (τ, s) ∈ (bandSet b ∪ arcSet a) ∩ φ '' standardBall :=
    ⟨Or.inl ⟨i, τ, s, hs, rfl⟩, x, hx, hxe⟩
  rw [h.inter] at hmem
  obtain ⟨_, ⟨⟨t', s'⟩, ⟨ht', hs'⟩, rfl⟩, hq⟩ := hmem
  obtain ⟨g0, g1, g2⟩ := h.strip t' ht' s' hs'
  have hes' : e * s' ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.1
    rw [abs_mul, h.abs_e, one_mul]
    exact abs_le.2 hs'
  exact h.isRelLinkParam.2.2.2.2.2.1 i j₀ τ s hs (t₀ + c * t', e * s') ⟨⟨g0, g1⟩, hes'⟩
    (by rw [g2]; exact hq.symm)

/-- On the window the rectangle `j₀` of the surgery is the image of the strip, in the
parameters of the strip. -/
theorem arcs_strip_apply (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    arcs a φ j₀ t₀ c e S j₀ (t₀ + c * t, e * s) = φ (S (t, s)) := by
  have hco : (t₀ + c * t - t₀) / c = t := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.c_ne]
  by_cases h94 : |t| ≤ 9 / 4
  · rw [arcs_of_le (by simpa only [hco] using h94)]
    simp only [hco]
    rw [← mul_assoc, h.e_mul_e, one_mul]
  · rw [arcs_of_not (fun hc' => h94 (by simpa only [hco] using hc'.2)), (h.strip t ht s hs).2.2,
      hend t s (by linarith [not_le.1 h94])]

/-- The rectangles of the surgery depend smoothly on the parameters of the rectangles and on the
parameter of a smooth family of strips. -/
theorem contMDiffOn_arcs (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    {S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2)
    (hend : ∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0]) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => arcs a φ j₀ t₀ c e (S q.1) j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hold : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := fun j =>
    (h.isRelLinkParam.2.2.1 j).comp
      (contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2).contMDiff.contMDiffOn
      fun q hq => hq.2
  by_cases hj : j = j₀
  · subst hj
    have hnew : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
        fun q : ℝ × ℝ × ℝ => φ (S q.1 ((q.2.1 - t₀) / c, e * q.2.2)) := by
      have h1 : ContDiff ℝ ∞
          fun q : ℝ × ℝ × ℝ => ((q.1, ((q.2.1 - t₀) / c, e * q.2.2)) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (((contDiff_snd.fst.sub contDiff_const).div_const c).prodMk
          (contDiff_const.mul contDiff_snd.snd))
      exact h.isOrientedBall.1.comp (hS.comp h1).contMDiff
    have hcont : Continuous fun q : ℝ × ℝ × ℝ => |(q.2.1 - t₀) / c| := by fun_prop
    refine contMDiffOn_of_locally_contMDiffOn fun q hq => ?_
    by_cases hq3 : |(q.2.1 - t₀) / c| < 3
    · refine ⟨{q : ℝ × ℝ × ℝ | |(q.2.1 - t₀) / c| < 3}, isOpen_lt hcont continuous_const, hq3,
        hnew.contMDiffOn.congr fun q' hq' => ?_⟩
      obtain ⟨⟨-, -, hs'⟩, hq'3⟩ := hq'
      by_cases h94 : |(q'.2.1 - t₀) / c| ≤ 9 / 4
      · exact arcs_of_le h94
      · have hq'3' : |(q'.2.1 - t₀) / c| ≤ 3 := le_of_lt hq'3
        rw [arcs_of_not (fun hc' => h94 hc'.2), hend _ _ _ (by linarith [not_le.1 h94])]
        exact (h.apply_eq hq'3' (abs_le.2 hs')).2
    · have hq94 : 9 / 4 < |(q.2.1 - t₀) / c| := by linarith [not_lt.1 hq3]
      refine ⟨{q : ℝ × ℝ × ℝ | 9 / 4 < |(q.2.1 - t₀) / c|}, isOpen_lt continuous_const hcont,
        hq94, ((hold j).mono inter_subset_left).congr fun q' hq' => ?_⟩
      exact arcs_of_not fun hc' => absurd hc'.2 (not_le.2 hq'.2)
  · exact (hold j).congr fun q _ => arcs_of_not fun hc' => hj hc'.1

/-- The closed bands of the surgery depend smoothly on the parameters of the bands and on the
parameter of a smooth family of loops. -/
theorem contMDiff_bands (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    {ℓ : ℝ → Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hℓ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ℓ p.1 j p.2) (i : Fin (n + m')) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => bands b φ (ℓ q.1) i q.2 := by
  induction i using Fin.addCases with
  | left i =>
    simp only [bands_castAdd]
    exact (h.isRelLinkParam.1.1 i).comp
      (contDiff_snd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2).contMDiff
  | right j =>
    simp only [bands_natAdd]
    exact h.isOrientedBall.1.comp (hℓ j).contMDiff

/-- The rectangles of the surgery are immersed where the old rectangles and the strip are. -/
theorem injective_mfderivWithin_arcs (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    (hS : ContDiff ℝ ∞ S) (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (j : Fin m)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hinj : j = j₀ → |(p.1 - t₀) / c| < 3 →
      Function.Injective (fderiv ℝ S ((p.1 - t₀) / c, e * p.2))) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (arcs a φ j₀ t₀ c e S j)
      (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hcont : Continuous fun q : ℝ × ℝ => |(q.1 - t₀) / c| := by fun_prop
  by_cases hj : j = j₀ ∧ |(p.1 - t₀) / c| < 3
  · obtain ⟨rfl, hp3⟩ := hj
    have hev : arcs a φ j t₀ c e S j =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p]
        fun q => φ (S ((q.1 - t₀) / c, e * q.2)) := by
      have hopen : IsOpen {q : ℝ × ℝ | |(q.1 - t₀) / c| < 3} := isOpen_lt hcont continuous_const
      filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds hp3)] with q hq
      by_cases h94 : |(q.1 - t₀) / c| ≤ 9 / 4
      · exact arcs_of_le h94
      · have hq3 : |(q.1 - t₀) / c| ≤ 3 := le_of_lt hq.2
        rw [arcs_of_not (fun hc' => h94 hc'.2), hend _ _ (by linarith [not_le.1 h94])]
        exact (h.apply_eq hq3 (abs_le.2 hq.1.2)).2
    rw [hev.mfderivWithin_eq_of_mem hp]
    have h1 := injective_fderiv_comp_affine (S := S) (a := t₀) h.c_ne h.e_ne (p := p)
      ((hS.differentiable (by simp)).differentiableAt) (hinj rfl hp3)
    have h2 := injective_mfderiv_comp_of_isOrientedBall h.isOrientedBall h1.1 h1.2
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
        (fun q : ℝ × ℝ => φ (S ((q.1 - t₀) / c, e * q.2))) p :=
      (h.isOrientedBall.1.mdifferentiableAt (by simp)).comp p h1.1.mdifferentiableAt
    rw [mfderivWithin_eq_mfderiv (hD p hp).uniqueMDiffWithinAt hmd]
    exact h2
  · have hev : arcs a φ j₀ t₀ c e S j =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p] a j := by
      by_cases hjj : j = j₀
      · have hp3 : 9 / 4 < |(p.1 - t₀) / c| := by
          have := not_lt.1 fun hlt => hj ⟨hjj, hlt⟩
          linarith
        have hopen : IsOpen {q : ℝ × ℝ | 9 / 4 < |(q.1 - t₀) / c|} :=
          isOpen_lt continuous_const hcont
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp3)] with q hq
        exact arcs_of_not fun hc' => absurd hc'.2 (not_le.2 hq)
      · exact Filter.Eventually.of_forall fun q => arcs_of_not fun hc' => hjj hc'.1
    rw [hev.mfderivWithin_eq_of_mem hp]
    exact h.isRelLinkParam.2.2.2.1 j p hp


/-- **The surgery is a relative framed link on the bands of width `w`.**  Let the strip `S` and
the loops `ℓ j` be pieces of bands of the standard ball at the parameters `|s| ≤ w` across them
(`Skein.StripSurgery.IsStripOn`), `w ≤ 1`, and let `δ` be a margin between the window and the
two ends of the rectangle.  Then the closed bands and the rectangles of the surgery satisfy the
conditions of a parametrisation of a relative framed link on the bands of width `w` with
collars of size `δ`. -/
theorem isRelLinkParamOn_surgery (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) {δ : ℝ}
    (hδ : ∀ σ : ℝ, |(σ - t₀) / c| ≤ 3 → δ < σ ∧ σ < 1 - δ) {w : ℝ} (hw : w ≤ 1)
    (hS : IsStripOn w S ℓ) :
    IsRelLinkParamOn I N ξ δ w (bands b φ ℓ) (arcs a φ j₀ t₀ c e S) := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hends, hall⟩ := h.isRelLinkParam
  -- the width of the strip at the parameters of the window
  have hwid : ∀ {p : ℝ × ℝ}, p ∈ rectNear δ w → |(p.1 - t₀) / c| ≤ 3 → |e * p.2| ≤ w := by
    intro p hp h3
    rw [abs_mul, h.abs_e, one_mul]
    rcases hp.2 with h' | h' | h'
    · exact h'
    · exact absurd (hδ p.1 h3).1 (not_lt.2 h')
    · exact absurd (hδ p.1 h3).2 (not_lt.2 h')
  -- the two kinds of points of the rectangles
  have hcases : ∀ (j : Fin m) {p : ℝ × ℝ}, p ∈ rectNear δ w →
      (j = j₀ ∧ |(p.1 - t₀) / c| ≤ 3 ∧ S ((p.1 - t₀) / c, e * p.2) ∈ standardBall ∧
          |e * p.2| ≤ w ∧ arcs a φ j₀ t₀ c e S j p = φ (S ((p.1 - t₀) / c, e * p.2))) ∨
        (arcs a φ j₀ t₀ c e S j p = a j p ∧ a j p ∉ φ '' standardBall) := by
    intro j p hp
    rcases arcs_cases h hS.flat j (σ := p.1) (s := p.2) hp.1.1 (abs_le.2 hp.1.2) with
      ⟨hj, h3, heq⟩ | ⟨-, heq, hnot⟩
    · exact Or.inl ⟨hj, h3, hS.mem _ (abs_le.1 h3) _ (hwid hp h3), hwid hp h3, heq⟩
    · exact Or.inr ⟨heq, hnot⟩
  -- the ends of the rectangles are not on the window
  have hend0 : ∀ (j : Fin m) (t : ℝ), arcs a φ j₀ t₀ c e S j (0, t) = a j (0, t) := fun j t =>
    arcs_of_not fun hc' => lt_irrefl (0 : ℝ) (h.mem_Ioo (hc'.2.trans (by norm_num))).1
  have hend1 : ∀ (j : Fin m) (t : ℝ), arcs a φ j₀ t₀ c e S j (1, t) = a j (1, t) := fun j t =>
    arcs_of_not fun hc' => lt_irrefl (1 : ℝ) (h.mem_Ioo (hc'.2.trans (by norm_num))).2
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [bands_castAdd]
      exact hb.1 i
    | right j =>
      rw [bands_natAdd]
      exact h.isOrientedBall.1.comp (hS.contDiff_loop j).contMDiff
  · induction i using Fin.addCases with
    | left i =>
      rw [bands_castAdd]
      exact hb.2.1 i s t
    | right j =>
      rw [bands_natAdd]
      simp only [hS.loop_add_one]
  · induction i using Fin.addCases with
    | left i =>
      rw [bands_castAdd]
      exact hb.2.2.1 i s t (ht.trans hw)
    | right j =>
      rw [bands_natAdd]
      exact injective_mfderiv_comp_of_isOrientedBall h.isOrientedBall
        ((hS.contDiff_loop j).differentiable (by simp)).differentiableAt
        (hS.loop_injective_fderiv j s t ht)
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [bands_castAdd, bands_castAdd] at heq
        obtain ⟨h1, h2, h3⟩ := hb.2.2.2.1 i j s t s' t' (ht.trans hw) (ht'.trans hw) heq
        exact ⟨by rw [h1], h2, h3⟩
      | right j =>
        rw [bands_castAdd, bands_natAdd] at heq
        exact absurd ⟨_, hS.loop_mem j s' t' ht', heq.symm⟩ (h.band_notMem i s (ht.trans hw))
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [bands_castAdd, bands_natAdd] at heq
        exact absurd ⟨_, hS.loop_mem i s t ht, heq⟩ (h.band_notMem j s' (ht'.trans hw))
      | right j =>
        rw [bands_natAdd, bands_natAdd] at heq
        obtain ⟨h1, h2, h3⟩ := hS.loop_inj i j s t s' t' ht ht'
          (h.isOrientedBall.2.2 (hS.loop_mem i s t ht) (hS.loop_mem j s' t' ht') heq)
        exact ⟨by rw [h1], h2, h3⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [bands_castAdd]
      exact ⟨hbN i s t (ht.trans hw), hb.2.2.2.2 i s t (ht.trans hw)⟩
    | right j =>
      rw [bands_natAdd]
      exact ⟨h.subset ⟨_, hS.loop_mem j s t ht, rfl⟩,
        isInteriorPoint_of_isOrientedBall h.isOrientedBall _⟩
  · have h1 := contMDiffOn_arcs h (S := fun _ => S)
      (hS.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2))
      (fun _ => hS.flat) j
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
    exact h1.comp h2.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq⟩
  · exact injective_mfderivWithin_arcs h hS.contDiff hS.flat j hp.1 fun _ h3 =>
      hS.injective_fderiv _ (abs_le.1 h3.le) _ (hwid hp h3.le)
  · rcases hcases j hp with ⟨rfl, h3, hx, hes, hix⟩ | ⟨hia, hnot⟩
    · rcases hcases j' hp' with ⟨rfl, h3', hx', hes', hix'⟩ | ⟨hia', hnot'⟩
      · have hxx := h.isOrientedBall.2.2 hx hx' (by rw [← hix, ← hix', heq])
        obtain ⟨g1, g2⟩ := hS.inj _ (abs_le.1 h3) _ (abs_le.1 h3') _ _ hes hes' hxx
        refine ⟨rfl, Prod.ext ?_ (mul_left_cancel₀ h.e_ne g2)⟩
        have g3 := (div_left_inj' h.c_ne).1 g1
        linarith
      · exact absurd ⟨_, hx, by rw [← hix, heq, hia']⟩ hnot'
    · rcases hcases j' hp' with ⟨rfl, h3', hx', hes', hix'⟩ | ⟨hia', hnot'⟩
      · exact absurd ⟨_, hx', by rw [← hix', ← heq, hia]⟩ hnot
      · exact hinj j j' p hp.1 p' hp'.1 (by rw [← hia, ← hia', heq])
  · induction i using Fin.addCases with
    | left i =>
      rw [bands_castAdd]
      rcases hcases j hp with ⟨rfl, h3, hx, hes, hix⟩ | ⟨hia, hnot⟩
      · intro heq
        exact h.band_notMem i s (ht.trans hw) ⟨_, hx, by rw [heq, hix]⟩
      · rw [hia]
        exact hba i j s t (ht.trans hw) p hp.1
    | right i =>
      rw [bands_natAdd]
      rcases hcases j hp with ⟨rfl, h3, hx, hes, hix⟩ | ⟨hia, hnot⟩
      · intro heq
        exact hS.loop_ne i s t _ (abs_le.1 h3) _ ht hes
          (h.isOrientedBall.2.2 (hS.loop_mem i s t ht) hx (heq.trans hix))
      · intro heq
        exact hnot ⟨_, hS.loop_mem i s t ht, heq.trans hia⟩
  · rcases hcases j hp with ⟨rfl, h3, hx, hes, hix⟩ | ⟨hia, hnot⟩
    · rw [hix]
      have hI := h.mem_Ioo h3
      refine ⟨interior_subset (h.subset (mem_image_of_mem φ hx)), ?_⟩
      constructor
      · intro hbdy
        exact absurd hbdy (h.notMem_regionBoundary hx)
      · rintro (h0 | h1)
        · exact absurd h0 hI.1.ne'
        · exact absurd h1 hI.2.ne
    · rw [hia]
      exact hbd j p hp.1
  · obtain ⟨i, i', hii⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    rw [hend0, hend1]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    rw [hend0, hend1]
    exact hj


/-- The subset swept out by the surgery: the closed bands and the rectangles of the surgery. -/
def surgerySet (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (φ : EuclideanSpace ℝ (Fin 3) → W) (j₀ : Fin m) (t₀ c e : ℝ)
    (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set W :=
  bandSet (bands b φ ℓ) ∪ arcSet (arcs a φ j₀ t₀ c e S)

/-- **The surgery parametrises a relative framed link.**  The surgery along pairwise disjoint
embedded bands of the standard ball parametrises a relative framed link with the same framed
points. -/
theorem isRelLinkParam_surgery (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    IsRelLinkParam I N ξ (bands b φ ℓ) (arcs a φ j₀ t₀ c e S) := by
  obtain ⟨δ, -, hδ⟩ := h.exists_margin
  have key := isRelLinkParamOn_surgery h hδ le_rfl hS
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p ∈ rectNear δ 1 := fun p hp =>
    ⟨hp, Or.inl (abs_le.2 hp.2)⟩
  exact ⟨⟨key.contMDiff, key.periodic, key.injective_mfderiv, key.band_injective,
    fun i s t ht => (key.band_mem i s t ht).2⟩, fun i s t ht => (key.band_mem i s t ht).1,
    key.contMDiffOn, fun j p hp => key.injective_mfderivWithin j p (hmem p hp),
    fun j j' p hp p' hp' => key.arc_injective j j' p (hmem p hp) p' (hmem p' hp'),
    fun i j s t ht p hp => key.band_ne_arc i j s t ht p (hmem p hp),
    fun j p hp => key.arc_mem j p (hmem p hp), key.ends, key.surjective⟩

/-- The surgery along pairwise disjoint embedded bands of the standard ball sweeps out a
relative framed link. -/
theorem isRelLink_surgerySet (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    Directed.IsRelLink I N ξ (surgerySet b a φ j₀ t₀ c e S ℓ) :=
  ⟨n + m', m, _, _, isRelLinkParam_surgery h hS, rfl⟩

/-- The subset swept out by the surgery: the old link outside the image of the standard ball,
and the image of the strip and the loops. -/
theorem surgerySet_eq (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    surgerySet b a φ j₀ t₀ c e S ℓ =
      ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' stripSet S ℓ := by
  ext x
  constructor
  · rintro (⟨i, τ, s, hs, rfl⟩ | ⟨j, σ, s, h0, h1, hs, rfl⟩)
    · induction i using Fin.addCases with
      | left i =>
        rw [bands_castAdd]
        exact Or.inl ⟨Or.inl ⟨i, τ, s, hs, rfl⟩, h.band_notMem i τ hs⟩
      | right j =>
        rw [bands_natAdd]
        exact Or.inr ⟨_, Or.inr (mem_iUnion.2 ⟨j, (τ, s), hs, rfl⟩), rfl⟩
    · rcases arcs_cases h hS.flat j ⟨h0, h1⟩ hs with ⟨-, h3, heq⟩ | ⟨-, heq, hnot⟩
      · refine Or.inr ⟨_, Or.inl ⟨_, ⟨abs_le.1 h3, abs_le.1 ?_⟩, rfl⟩, heq.symm⟩
        rwa [abs_mul, h.abs_e, one_mul]
      · rw [heq]
        exact Or.inl ⟨Or.inr ⟨j, σ, s, h0, h1, hs, rfl⟩, hnot⟩
  · rintro (⟨⟨i, τ, s, hs, rfl⟩ | ⟨j, σ, s, h0, h1, hs, rfl⟩, hnot⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨Fin.castAdd m' i, τ, s, hs, by rw [bands_castAdd]⟩
    · rcases arcs_cases h hS.flat j ⟨h0, h1⟩ hs with ⟨rfl, h3, -⟩ | ⟨-, heq, -⟩
      · have hes : |e * s| ≤ 1 := by rwa [abs_mul, h.abs_e, one_mul]
        refine absurd ⟨_, flat_mem_standardBall h3 hes, ?_⟩ hnot
        rw [(h.apply_eq h3 hs).2]
      · exact Or.inr ⟨j, σ, s, h0, h1, hs, heq⟩
    · rcases hx with ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | hx
      · have hes : |e * s| ≤ 1 := by
          rw [abs_mul, h.abs_e, one_mul]
          exact abs_le.2 hs
        obtain ⟨g0, g1, -⟩ := h.strip t ht s hs
        exact Or.inr ⟨j₀, t₀ + c * t, e * s, g0, g1, hes, arcs_strip_apply h hS.flat ht hs⟩
      · obtain ⟨j, ⟨τ, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
        exact Or.inl ⟨Fin.natAdd n j, τ, s, hs, by rw [bands_natAdd]⟩

/-- The part of the surgery in the image of a subset of the standard ball. -/
theorem surgerySet_inter (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (hS : IsStripOn 1 S ℓ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ standardBall) :
    surgerySet b a φ j₀ t₀ c e S ℓ ∩ φ '' T = φ '' (stripSet S ℓ ∩ T) := by
  rw [surgerySet_eq h hS]
  ext x
  constructor
  · rintro ⟨⟨-, hnot⟩ | ⟨y, hy, rfl⟩, ⟨z, hz, hzx⟩⟩
    · exact absurd ⟨z, hT hz, hzx⟩ hnot
    · have hyz : z = y := h.isOrientedBall.2.2 (hT hz) (hS.stripSet_subset hy) hzx
      exact ⟨y, ⟨hy, hyz ▸ hz⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact ⟨Or.inr ⟨y, hy, rfl⟩, y, hyT, rfl⟩

/-- The part of the surgery outside the image of a subset of the standard ball. -/
theorem surgerySet_diff (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (hS : IsStripOn 1 S ℓ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ standardBall) :
    surgerySet b a φ j₀ t₀ c e S ℓ \ φ '' T =
      ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (stripSet S ℓ \ T) := by
  rw [surgerySet_eq h hS]
  ext x
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, hnot⟩
    · exact Or.inl hx
    · exact Or.inr ⟨y, ⟨hy, fun hyT => hnot ⟨y, hyT, rfl⟩⟩, rfl⟩
  · rintro (⟨hx, hnot⟩ | ⟨y, ⟨hy, hyT⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hx, hnot⟩, fun ⟨z, hz, hzx⟩ => hnot ⟨z, hT hz, hzx⟩⟩
    · refine ⟨Or.inr ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => hyT ?_⟩
      have hyz : z = y := h.isOrientedBall.2.2 (hT hz) (hS.stripSet_subset hy) hzy
      exact hyz ▸ hz

/-- The surgery along the flat strip, without loops, gives back the link. -/
theorem surgerySet_flat (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    surgerySet b a φ j₀ t₀ c e
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ =
        bandSet b ∪ arcSet a := by
  rw [surgerySet_eq h (isStripOn_flat ℓ), stripSet, iUnion_of_empty, union_empty, ← h.inter]
  exact sdiff_union_inter _ _

/-! ### Families of germs of strips -/

/-- **Isotopy of surgeries, with given ends.**  Let the strips and loops `S₀`, `ℓ₀` and `S₁`,
`ℓ₁` be joined by a family of germs of strips (`Skein.StripSurgery.StripIsotopic`), and let the
two surgeries parametrise relative framed links.  Then these have the same class in the relative
skein module. -/
theorem mk_surgerySet_eq_of_isRelLinkParam (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsRelLinkParam I N ξ (bands b φ ℓ₀) (arcs a φ j₀ t₀ c e S₀))
    (h1 : IsRelLinkParam I N ξ (bands b φ ℓ₁) (arcs a φ j₀ t₀ c e S₁)) :
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S₀ ℓ₀) =
      Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S₁ ℓ₁) := by
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := hiso
  obtain ⟨δ, hδ, hm⟩ := h.exists_margin
  exact Directed.RelSkeinModule.mk_eq_mk_of_germ_family o R A (b := fun u => bands b φ (ℓ u))
    (a := fun u => arcs a φ j₀ t₀ c e (S u)) (contMDiff_bands h hℓ) (contMDiffOn_arcs h hS hend)
    hδ (fun u hu => isRelLinkParamOn_surgery h hm zero_le_one (hgerm u hu)) h0 h1

/-- **Isotopy of surgeries.**  Strips and loops of the standard ball which are pairwise
disjoint embedded bands and are joined by a family of germs of strips give surgeries with the
same class in the relative skein module. -/
theorem mk_surgerySet_eq_of_stripIsotopic (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsStripOn 1 S₀ ℓ₀) (h1 : IsStripOn 1 S₁ ℓ₁) :
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S₀ ℓ₀) =
      Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S₁ ℓ₁) :=
  mk_surgerySet_eq_of_isRelLinkParam h R A hiso (isRelLinkParam_surgery h h0)
    (isRelLinkParam_surgery h h1)

end

end Skein.ArcSurgery
