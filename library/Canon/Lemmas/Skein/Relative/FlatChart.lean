/-
Flat charts of a three-manifold at a point of a parametrised relative framed link.
-/
import Canon.Lemmas.Skein.IsotopyExtension.BandChart
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension
import Canon.Lemmas.Skein.ComponentCount
import Canon.Skein.Relative

/-!
# Flat charts of a relative framed link

Let `b`, `a` parametrise the annuli and the rectangles of a relative framed link in a region of
a Hausdorff three-manifold `W` (`Skein.IsRelLinkParam`), and let `x₀` be a point of an annulus, or
a point of a rectangle which is not on one of its two ends.  Around `x₀` there is an injective
local diffeomorphism `χ : ℝ³ → W` in which the band through `x₀` is the plane `z = 0` and which
meets the link in this plane only.  The chart can be taken off any closed set not containing
`x₀`.

At a point of a long edge of a rectangle the band does not fill the plane of the chart; there
the plane is filled by an extension of the rectangle beyond its long edges.

## Main results

* `Skein.exists_contMDiff_eq_on_slab`: a map which is smooth on a closed rectangle
  `[u, v] × [-1, 1]` agrees on a slab `|s - s₀| < δ`, `|t| ≤ 1` across the rectangle with a map
  which is smooth on the plane.
* `Skein.IsRelLinkParam.eq_of_sumElim_eq`: two parameters naming the same point of a relative
  framed link belong to the same band, and differ by an integer translation along an annulus.
* `Skein.IsRelLinkParam.exists_flatChart`: the flat chart, with a smooth map `β` of the plane
  extending the band across the full width of a slab around the point.
-/

open scoped Manifold ContDiff Topology

open Set Function

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- **Extension of a rectangle across a slab.**  Let `f` be smooth on the closed rectangle
`[u, v] × [-1, 1]`, let `s₀` lie strictly between `u` and `v`, and let the two points
`f (s₀, 1)`, `f (s₀, -1)` be interior points of the manifold.  Then there are a smooth map `β` of
the whole plane and a width `δ > 0`, with `u ≤ s₀ - δ` and `s₀ + δ ≤ v`, such that `β` agrees
with `f` at all points `(s, t)` with `|s - s₀| < δ` and `|t| ≤ 1`. -/
theorem exists_contMDiff_eq_on_slab [FiniteDimensional ℝ E] [IsManifold I ∞ W] {f : ℝ × ℝ → W}
    {u v : ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (Icc u v ×ˢ Icc (-1) 1)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo u v) (hint : I.IsInteriorPoint (f (s₀, 1)))
    (hint' : I.IsInteriorPoint (f (s₀, -1))) :
    ∃ (β : ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ δ ≤ s₀ - u ∧ δ ≤ v - s₀ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧ ∀ q : ℝ × ℝ, |q.1 - s₀| < δ → |q.2| ≤ 1 → β q = f q := by
  -- the two extensions beyond the long edges
  obtain ⟨O₁, hO₁, R₁, hR₁, hfR₁⟩ := RibbonSurgery.exists_extension_of_contMDiffOn_rect hf hs₀
    (t := 1) ⟨by norm_num, le_rfl⟩ hint
  obtain ⟨O₂, hO₂, R₂, hR₂, hfR₂⟩ := RibbonSurgery.exists_extension_of_contMDiffOn_rect hf hs₀
    (t := -1) ⟨le_rfl, by norm_num⟩ hint'
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hO₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1 hO₂
  -- the half-width of a box around the segment `{s₀} × [-1, 1]` on which they can be glued
  obtain ⟨d, hd0, hdr₁, hdr₂, hdu, hdv⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ r₁ ∧ d ≤ r₂ ∧ d ≤ s₀ - u ∧
      d ≤ v - s₀ :=
    ⟨min (min r₁ r₂) (min (s₀ - u) (v - s₀)),
      lt_min (lt_min hr₁ hr₂) (lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ × ℝ → W,
      β₀ = fun q => if |q.2| ≤ 1 then f q else if 1 < q.2 then R₁ q else R₂ q := ⟨_, rfl⟩
  have hβ₀s : ∀ q : ℝ × ℝ, |q.1 - s₀| < d → |q.2| < 1 + d →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ β₀ q := by
    intro q hq1 hq2
    rw [abs_lt] at hq1 hq2
    rcases lt_or_ge q.2 1 with hlt | hge
    · rcases lt_or_ge (-1) q.2 with hgt | hle
      · -- a point inside the rectangle
        have hnhds : Icc u v ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 q :=
          prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds hgt hlt)
        refine (hf.contMDiffAt hnhds).congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with q' hq'
        rw [hβ₀]
        exact if_pos (abs_le.2 hq'.2)
      · -- a point at or below the lower edge
        have hqb : q ∈ Metric.ball ((s₀, -1) : ℝ × ℝ) r₂ := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt,
            abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ R₂ q :=
          hR₂.contMDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hqb) hb₂)
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hqb,
          (isOpen_lt continuous_snd continuous_const).mem_nhds
            (show q.2 < (1 : ℝ) by linarith)] with q' hq' hq'2
        replace hq'2 : q'.2 < 1 := hq'2
        rw [hβ₀]
        simp only
        split_ifs with h2 h3
        · exact hfR₂ q' (hb₂ hq') h2
        · exact absurd h3 (not_lt.2 hq'2.le)
        · rfl
    · -- a point at or above the upper edge
      have hqb : q ∈ Metric.ball ((s₀, 1) : ℝ × ℝ) r₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt,
          abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ R₁ q :=
        hR₁.contMDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hqb) hb₁)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hqb,
        (isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (-1 : ℝ) < q.2 by linarith)] with q' hq' hq'2
      replace hq'2 : -1 < q'.2 := hq'2
      rw [hβ₀]
      simp only
      split_ifs with h2 h3
      · exact hfR₁ q' (hb₁ hq') h2
      · rfl
      · exact absurd (abs_le.2 ⟨hq'2.le, not_lt.1 h3⟩) h2
  -- the compression of the plane into the box
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ × ℝ → ℝ × ℝ, ρ = fun q =>
      (s₀ + d / 4 * compressLine 1 ((q.1 - s₀) / (d / 4)),
        compressLine (3 * d) (3 * q.2) / 3) := ⟨_, rfl⟩
  have hρs : ContDiff ℝ ∞ ρ := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => compressLine 1 ((q.1 - s₀) / (d / 4)) :=
      (contDiff_compressLine 1).comp ((contDiff_fst.sub contDiff_const).div_const _)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => compressLine (3 * d) (3 * q.2) :=
      (contDiff_compressLine (3 * d)).comp (contDiff_const.mul contDiff_snd)
    rw [hρ]
    exact (contDiff_const.add (contDiff_const.mul h1)).prodMk (h2.div_const 3)
  have hρbox : ∀ q : ℝ × ℝ, |(ρ q).1 - s₀| < d ∧ |(ρ q).2| < 1 + d := by
    intro q
    have h1 := abs_compressLine_lt one_pos ((q.1 - s₀) / (d / 4))
    have h2 := abs_compressLine_lt (show (0 : ℝ) < 3 * d by positivity) (3 * q.2)
    rw [hρ]
    simp only
    constructor
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < d / 4 by positivity)]
      nlinarith
    · rw [abs_div, abs_of_pos (show (0 : ℝ) < 3 by norm_num), div_lt_iff₀ (by norm_num)]
      linarith
  have hρid : ∀ q : ℝ × ℝ, |q.1 - s₀| < d / 2 → |q.2| ≤ 1 → ρ q = q := by
    intro q hq1 hq2
    have h1 : compressLine 1 ((q.1 - s₀) / (d / 4)) = (q.1 - s₀) / (d / 4) := by
      apply compressLine_of_abs_le one_pos
      rw [abs_div, abs_of_pos (show (0 : ℝ) < d / 4 by positivity), div_le_iff₀ (by positivity)]
      linarith
    have h2 : compressLine (3 * d) (3 * q.2) = 3 * q.2 := by
      apply compressLine_of_abs_le (by positivity)
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith
    rw [hρ]
    simp only
    rw [h1, h2]
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
      ring
    · simp only
      field_simp
  refine ⟨β₀ ∘ ρ, d / 2, by positivity, by linarith, by linarith, fun q => ?_, fun q hq1 hq2 => ?_⟩
  · exact (hβ₀s (ρ q) (hρbox q).1 (hρbox q).2).comp q hρs.contMDiff.contMDiffAt
  · rw [comp_apply, hρid q hq1 hq2, hβ₀]
    exact if_pos hq2

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Two parameters of the rectangles `[0, 1] × [-1, 1]` which name the same point of a relative
framed link belong to the same band and have the same second coordinate, and their first
coordinates differ by an integer, which is zero when the band is a rectangle. -/
theorem IsRelLinkParam.eq_of_sumElim_eq (h : IsRelLinkParam I N ξ b a) {c c' : Fin n ⊕ Fin m}
    {q q' : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (heq : Sum.elim b a c q = Sum.elim b a c' q') :
    c = c' ∧ ∃ z : ℤ, q' = (q.1 + z, q.2) ∧ ((∃ j, c' = Sum.inr j) → z = 0) := by
  obtain ⟨hb, -, -, -, haemb, hba, -⟩ := h
  rcases c with i | j <;> rcases c' with i' | j'
  · obtain ⟨hi, ht, z, hz⟩ :=
      hb.2.2.2.1 i i' q.1 q.2 q'.1 q'.2 (abs_le.2 hq.2) (abs_le.2 hq'.2) heq
    refine ⟨by rw [hi], z, Prod.ext hz ht.symm, ?_⟩
    rintro ⟨j, hj⟩
    exact absurd hj (by simp)
  · exact absurd heq (hba i j' q.1 q.2 (abs_le.2 hq.2) q' hq')
  · exact absurd heq.symm (hba i' j q'.1 q'.2 (abs_le.2 hq'.2) q hq)
  · obtain ⟨hj, hqq⟩ := haemb j j' q hq q' hq' heq
    exact ⟨by rw [hj], 0, by rw [← hqq]; simp, fun _ => rfl⟩

/-- **Flat charts of a relative framed link, with separation.**  Let `b`, `a` parametrise a
relative framed link in a region of a Hausdorff three-manifold `W`, let `Z` be a closed set and
let `x₀` be the point of the parameter `q₀ ∈ [0, 1] × [-1, 1]` of the band `c₀`, where `q₀` is
not on the two ends `s = 0`, `s = 1` if the band is a rectangle, and `x₀ ∉ Z`.  Then there are an
injective local diffeomorphism `χ : ℝ³ → W` with `χ 0 = x₀` whose image is disjoint from `Z`,
a smooth map `κ` of the plane, a smooth map `β` of the plane into `W` and a width `δ > 0` such
that:

* `χ` sends the point `p` of the plane `z = 0` to `β (κ p)`, and the first coordinate of `κ p`
  is at distance less than `δ` from that of `q₀`;
* `β` agrees with the band `c₀` at all parameters `(s, t)` with `|s - s₀| < δ` and `|t| ≤ 1`,
  across the full width of the band;
* every point of the link in the image of `χ`, named by a parameter `q ∈ [0, 1] × [-1, 1]` of a
  band `c`, lies on the band `c₀` and is the point `χ p` of the plane `z = 0` with
  `κ p = q + (z, 0)` for an integer `z`, which is zero if the band is a rectangle. -/
theorem IsRelLinkParam.exists_flatChart (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) {Z : Set W} (hZ : IsClosed Z) (c₀ : Fin n ⊕ Fin m)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hc₀ : ∀ j, c₀ = Sum.inr j → q₀.1 ∈ Ioo (0 : ℝ) 1) (hZ₀ : Sum.elim b a c₀ q₀ ∉ Z) :
    ∃ (χ : E3 → W) (κ : ℝ × ℝ → ℝ × ℝ) (β : ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ Injective χ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ Disjoint (range χ) Z ∧ ContDiff ℝ ∞ κ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧ χ 0 = Sum.elim b a c₀ q₀ ∧
      (∀ p : ℝ × ℝ, χ (planeIncl p) = β (κ p)) ∧ (∀ p : ℝ × ℝ, |(κ p).1 - q₀.1| < δ) ∧
      (∀ q : ℝ × ℝ, |q.1 - q₀.1| < δ → |q.2| ≤ 1 → β q = Sum.elim b a c₀ q) ∧
      ∀ (c : Fin n ⊕ Fin m) (q : ℝ × ℝ), q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
        Sum.elim b a c q ∈ range χ → c = c₀ ∧ ∃ (p : ℝ × ℝ) (z : ℤ),
          Sum.elim b a c q = χ (planeIncl p) ∧ κ p = (q.1 + z, q.2) ∧
            ((∃ j, c₀ = Sum.inr j) → z = 0) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hrel := h
  obtain ⟨hb, -, has, hainj, -, -, haN, -, -⟩ := h
  have hq₀t : |q₀.2| ≤ 1 := abs_le.2 hq₀.2
  -- a smooth map of the plane which is the band `c₀` across a slab around `q₀`
  obtain ⟨β, δ, hδ, hβ, hβeq, hβint, hβinj⟩ : ∃ (β : ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧
      (∀ q : ℝ × ℝ, |q.1 - q₀.1| < δ → |q.2| ≤ 1 → β q = Sum.elim b a c₀ q) ∧
      I.IsInteriorPoint (β q₀) ∧ Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β q₀) := by
    rcases c₀ with i | j
    · exact ⟨b i, 1, one_pos, hb.1 i, fun q _ _ => rfl, hb.2.2.2.2 i q₀.1 q₀.2 hq₀t,
        hb.2.2.1 i q₀.1 q₀.2 hq₀t⟩
    · have hs₀ : q₀.1 ∈ Ioo (0 : ℝ) 1 := hc₀ j rfl
      -- the points of the rectangle off its two ends are interior points of the manifold
      have hint : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ∈ Ioo (0 : ℝ) 1 →
          I.IsInteriorPoint (a j p) := by
        intro p hp hp1
        obtain ⟨hN, hbd⟩ := haN j p hp
        by_contra hcon
        have h1 : a j p ∈ I.boundary W :=
          (I.isInteriorPoint_or_isBoundaryPoint (a j p)).resolve_left hcon
        rcases hbd.1 (Or.inr ⟨hN, h1⟩) with h2 | h2
        · exact absurd h2 hp1.1.ne'
        · exact absurd h2 hp1.2.ne
      obtain ⟨β, δ, hδ, hδ0, hδ1, hβ, hβeq⟩ := exists_contMDiff_eq_on_slab (has j) hs₀
        (hint (q₀.1, 1) ⟨⟨hs₀.1.le, hs₀.2.le⟩, by norm_num, le_rfl⟩ hs₀)
        (hint (q₀.1, -1) ⟨⟨hs₀.1.le, hs₀.2.le⟩, le_rfl, by norm_num⟩ hs₀)
      have hβq₀ : β q₀ = a j q₀ := hβeq q₀ (by simpa using hδ) hq₀t
      refine ⟨β, δ, hδ, hβ, hβeq, ?_, ?_⟩
      · rw [hβq₀]
        exact hint q₀ hq₀ hs₀
      · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀ := by
          rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) q₀ hq₀
        have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I β (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀ =
            mfderiv 𝓘(ℝ, ℝ × ℝ) I β q₀ :=
          mfderivWithin_eq_mfderiv hu (hβ.mdifferentiableAt (by simp))
        have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I β (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀ =
            mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q₀ := by
          refine Filter.EventuallyEq.mfderivWithin_eq ?_ hβq₀
          have h3 : {q : ℝ × ℝ | |q.1 - q₀.1| < δ} ∈ 𝓝 q₀ :=
            (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ)
          filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with q hq hqR
          exact hβeq q hq (abs_le.2 hqR.2)
        rw [← h1, h2]
        exact hainj j q₀ hq₀
  have hx₀ : β q₀ = Sum.elim b a c₀ q₀ := hβeq q₀ (by simpa using hδ) hq₀t
  -- a flat chart near the point
  obtain ⟨χ₀, S, hSo, h0S, hχ₀inj, hχ₀loc, hχ₀plane⟩ := exists_flatChart_at hE hβ hβint hβinj
  have hχ₀0 : χ₀ 0 = Sum.elim b a c₀ q₀ := by
    have h1 := hχ₀plane 0 h0S (by simp)
    rwa [map_zero, add_zero, hx₀] at h1
  -- the parameters near `q₀` lie in the chart and in the slab
  obtain ⟨r, hr, hrδ, hrS⟩ : ∃ r > 0, r ≤ δ ∧ ∀ p : ℝ × ℝ, ‖p‖ < r → planeIncl p ∈ S := by
    have h1 : planeIncl ⁻¹' S ∈ 𝓝 (0 : ℝ × ℝ) :=
      planeIncl.continuous.continuousAt.preimage_mem_nhds
        (by rw [map_zero]; exact hSo.mem_nhds h0S)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨min r δ, lt_min hr hδ, min_le_right _ _, fun p hp =>
      hsub (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩
  -- the parameters of the link away from `q₀` stay away from the point
  obtain ⟨C, hCdef⟩ : ∃ C : Set ((Fin n ⊕ Fin m) × ℝ × ℝ),
      C = univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hCdef]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨Nr, hNrdef⟩ : ∃ Nr : Set ((Fin n ⊕ Fin m) × ℝ × ℝ), Nr = {x | x.1 = c₀ ∧
      ∃ z : ℤ, ((∃ j, c₀ = Sum.inr j) → z = 0) ∧
        ((x.2.1 + z, x.2.2) : ℝ × ℝ) ∈ Metric.ball q₀ r} := ⟨_, rfl⟩
  have hNro : IsOpen Nr := by
    have h1 : IsOpen {x : (Fin n ⊕ Fin m) × ℝ × ℝ | x.1 = c₀} :=
      (isOpen_discrete {c₀}).preimage continuous_fst
    have h2 : IsOpen {x : (Fin n ⊕ Fin m) × ℝ × ℝ | ∃ z : ℤ, ((∃ j, c₀ = Sum.inr j) → z = 0) ∧
        ((x.2.1 + z, x.2.2) : ℝ × ℝ) ∈ Metric.ball q₀ r} := by
      have h3 : {x : (Fin n ⊕ Fin m) × ℝ × ℝ | ∃ z : ℤ, ((∃ j, c₀ = Sum.inr j) → z = 0) ∧
          ((x.2.1 + z, x.2.2) : ℝ × ℝ) ∈ Metric.ball q₀ r} =
          ⋃ z : ℤ, {x : (Fin n ⊕ Fin m) × ℝ × ℝ | (∃ j, c₀ = Sum.inr j) → z = 0} ∩
            {x | ((x.2.1 + z, x.2.2) : ℝ × ℝ) ∈ Metric.ball q₀ r} := by
        ext x
        simp
      rw [h3]
      exact isOpen_iUnion fun z => isOpen_const.inter (Metric.isOpen_ball.preimage (by fun_prop))
    rw [hNrdef]
    exact h1.inter h2
  have hcont : ContinuousOn (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) C := by
    rw [continuousOn_prod_of_discrete_left]
    rintro (i | j)
    · exact (hb.1 i).continuous.continuousOn
    · refine (has j).continuousOn.mono fun q hq => ?_
      rw [hCdef] at hq
      exact hq.2
  have hKc : IsCompact ((fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) '' (C \ Nr)) :=
    (hCc.diff hNro).image_of_continuousOn (hcont.mono sdiff_subset)
  have hsep : ∀ (c : Fin n ⊕ Fin m) (q : ℝ × ℝ), q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      Sum.elim b a c q ∉ (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) '' (C \ Nr) →
      c = c₀ ∧ ∃ z : ℤ, ((∃ j, c₀ = Sum.inr j) → z = 0) ∧
        ((q.1 + z, q.2) : ℝ × ℝ) ∈ Metric.ball q₀ r := by
    intro c q hq hnot
    have hmemC : (c, q) ∈ C := by
      rw [hCdef]
      exact ⟨mem_univ _, hq⟩
    have hN : (c, q) ∈ Nr := by
      by_contra hN
      exact hnot ⟨(c, q), ⟨hmemC, hN⟩, rfl⟩
    rw [hNrdef] at hN
    exact hN
  obtain ⟨V, hVdef⟩ : ∃ V : Set W, V =
      ((fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) '' (C \ Nr))ᶜ ∩ Zᶜ := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hVdef]
    exact hKc.isClosed.isOpen_compl.inter hZ.isOpen_compl
  have hx₀V : Sum.elim b a c₀ q₀ ∈ V := by
    rw [hVdef]
    refine ⟨?_, hZ₀⟩
    rintro ⟨⟨c, q⟩, ⟨hxC, hxN⟩, hx⟩
    rw [hCdef] at hxC
    have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hxC.2
    obtain ⟨hc, z, hz, hz0⟩ := hrel.eq_of_sumElim_eq hq hq₀ hx
    apply hxN
    rw [hNrdef]
    refine ⟨hc, z, hz0, ?_⟩
    change ((q.1 + z, q.2) : ℝ × ℝ) ∈ Metric.ball q₀ r
    rw [← hz]
    exact Metric.mem_ball_self hr
  have hχ₀cont : ContinuousOn χ₀ S := fun y hy =>
    (hχ₀loc y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hS'o : IsOpen (S ∩ χ₀ ⁻¹' V) := hχ₀cont.isOpen_inter_preimage hSo hVo
  have h0S' : (0 : E3) ∈ S ∩ χ₀ ⁻¹' V := ⟨h0S, by rw [mem_preimage, hχ₀0]; exact hx₀V⟩
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hS'o 0 h0S'
  -- the compression of `ℝ³` into a small cube
  obtain ⟨c, hc, hcδ, hcS⟩ : ∃ c : ℝ, 0 < c ∧ 4 * c ≤ δ ∧
      ∀ y : E3, c • ballCompress 1 y ∈ S ∩ χ₀ ⁻¹' V := by
    refine ⟨min (ρ / 8) (δ / 4), lt_min (by positivity) (by positivity),
      by linarith [min_le_right (ρ / 8) (δ / 4)], fun y => hρS ?_⟩
    have h1 : ‖ballCompress 1 y‖ < 8 := by
      have hk : ∀ k, ‖ballCompress 1 y k‖ ^ 2 < 16 := fun k => by
        have := abs_ballCompress_lt one_pos y k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (ballCompress 1 y k)]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
      linarith [hk 0, hk 1, hk 2]
    have h2 : 0 < min (ρ / 8) (δ / 4) := lt_min (by positivity) (by positivity)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h2.le]
    nlinarith [min_le_left (ρ / 8) (δ / 4), norm_nonneg (ballCompress 1 y)]
  obtain ⟨χ, hχdef⟩ : ∃ χ : E3 → W, χ = fun y => χ₀ (c • ballCompress 1 y) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ × ℝ → ℝ × ℝ,
      κ = fun p => q₀ + c • (compressLine 1 p.1, compressLine 1 p.2) := ⟨_, rfl⟩
  have hcl0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by simp)
  have hclinj : Injective (compressLine 1) :=
    (strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t).injective
  have hproj : ∀ y : E3, planeProj (c • ballCompress 1 y) =
      c • (compressLine 1 (y 0), compressLine 1 (y 1)) := fun y => by
    simp [planeProj_apply]
  have hplane : ∀ y : E3, y 2 = 0 → χ y = β (κ (planeProj y)) := by
    intro y hy
    have h2 : (c • ballCompress 1 y) 2 = 0 := by
      simp [hy, hcl0]
    rw [hχdef, hκdef]
    simp only
    rw [hχ₀plane _ (hcS y).1 h2, hproj]
    rfl
  refine ⟨χ, κ, β, δ, hδ, ?_, ?_, ?_, ?_, hβ, ?_, ?_, ?_, hβeq, ?_⟩
  · intro y y' h
    rw [hχdef] at h
    exact injective_ballCompress one_pos
      (smul_right_injective E3 hc.ne' (hχ₀inj (hcS y).1 (hcS y').1 h))
  · intro y
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress 1) y :=
      isLocalDiffeomorph_of_preserves (contDiff_ballCompress 1).contMDiff
        (preserves_ballCompress one_pos) y
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        (ballCompress 1 y) :=
      (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        |>.isLocalDiffeomorph _
    have h3 := (h1.comp 𝓘(ℝ, E3) E3 h2).comp I W (hχ₀loc _ (hcS y).1)
    rw [hχdef]
    exact h3
  · rw [Set.disjoint_left]
    rintro x ⟨y, rfl⟩ hxZ
    have h1 : χ y ∈ V := by
      rw [hχdef]
      exact (hcS y).2
    rw [hVdef] at h1
    exact h1.2 hxZ
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (compressLine 1 p.1, compressLine 1 p.2) :=
      ((contDiff_compressLine 1).comp contDiff_fst).prodMk
        ((contDiff_compressLine 1).comp contDiff_snd)
    rw [hκdef]
    exact contDiff_const.add (h1.const_smul c)
  · have h1 : ballCompress 1 (0 : E3) = 0 := by
      ext k
      simp [hcl0]
    rw [hχdef]
    simp only
    rw [h1, smul_zero, hχ₀0]
  · intro p
    rw [hplane _ (planeIncl_apply_two p), planeProj_planeIncl]
  · intro p
    have h1 := abs_compressLine_lt one_pos p.1
    rw [hκdef]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos hc]
    nlinarith
  · intro c' q hq hrange
    obtain ⟨y, hy⟩ := hrange
    have hy' : χ₀ (c • ballCompress 1 y) = Sum.elim b a c' q := by
      rw [← hy, hχdef]
    have hyV : Sum.elim b a c' q ∈ V := by
      rw [← hy']
      exact (hcS y).2
    rw [hVdef] at hyV
    obtain ⟨hc', z, hz0, hzball⟩ := hsep c' q hq hyV.1
    refine ⟨hc', ?_⟩
    -- the parameter `q' = q + (z, 0)` near `q₀` names the same point
    obtain ⟨q', hq'def⟩ : ∃ q' : ℝ × ℝ, q' = (q.1 + z, q.2) := ⟨_, rfl⟩
    rw [← hq'def] at hzball
    have hq'2 : |q'.2| ≤ 1 := by
      rw [hq'def]
      exact abs_le.2 hq.2
    have hq'1 : |q'.1 - q₀.1| < δ := by
      have h1 : dist q' q₀ < r := Metric.mem_ball.1 hzball
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h1
      exact h1.1.trans_le hrδ
    have hsame : Sum.elim b a c₀ q' = Sum.elim b a c' q := by
      rw [hc', hq'def]
      rcases c₀ with i | j
      · exact hb.apply_add_int i q.1 q.2 z
      · rw [hz0 ⟨j, rfl⟩]
        simp
    have hmem : planeIncl (q' - q₀) ∈ S :=
      hrS _ (by rwa [← dist_eq_norm, ← Metric.mem_ball])
    have h1 : χ₀ (planeIncl (q' - q₀)) = Sum.elim b a c' q := by
      rw [hχ₀plane _ hmem (planeIncl_apply_two _), planeProj_planeIncl, add_sub_cancel,
        hβeq q' hq'1 hq'2, hsame]
    have h3 : c • ballCompress 1 y = planeIncl (q' - q₀) :=
      hχ₀inj (hcS y).1 hmem (hy'.trans h1.symm)
    have hy2 : y 2 = 0 := by
      have h4 := congrArg (fun z : E3 => z 2) h3
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_two, smul_eq_mul,
        mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact hclinj (h4.trans hcl0.symm)
    have h5 : κ (planeProj y) = q' := by
      have h6 := congrArg planeProj h3
      rw [planeProj_planeIncl, hproj] at h6
      rw [hκdef]
      simp only [planeProj_apply]
      rw [h6, add_sub_cancel]
    refine ⟨planeProj y, z, ?_, ?_, hz0⟩
    · rw [planeIncl_planeProj hy2, hy]
    · rw [h5, hq'def]

end Skein
