/-
The collar of a flat simple closed curve on a surface: the closing of a strip along the curve.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.LoopPath
import Canon.Lemmas.MarkedSurface.Parallel.Admissible
import Canon.Lemmas.MarkedSurface.Parallel.StripChain
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The collar of a flat simple closed curve

A simple closed curve `γ : Circle → S` on a surface is *flat* if near each of its points it is
the real axis in a chart with values in the plane.  A *collar* of the curve is a continuous
injective map `c` of the annulus `Circle × [-1, 1]` with `c (z, 0) = γ z` whose image of the open
annulus is open.  This file closes a strip along the curve, which is standard at its two ends in
one chart at the base point of the curve, to a collar.

* `MarkedSurface.exists_circle_glue`: a map of the strip over `[-3 ε, 3 ε]` and a map of the
  strip over `[ε, 1 - ε]` which agree on the two overlaps, read modulo `1`, are the two pieces
  of a map of the annulus.
* `MarkedSurface.exists_chart_loopPath`: a chart at the base point which carries the curve to
  the real axis, meets the curve in a connected set, and in which the path runs to the right.
* `MarkedSurface.exists_collar_circle_of_strip`: a strip over `[ε, 1 - ε]` which at its two ends
  is a rectangle in one chart at the base point is closed to a collar by a *bead* round the base
  point: a rectangle in that chart whose height varies linearly from the height of the end of
  the strip at its left edge to the height of the beginning of the strip at its right edge.
* `MarkedSurface.exists_collar_circle`: a flat simple closed curve of an oriented surface has a
  collar inside any given neighbourhood.
-/

open Set Topology Filter
open scoped Real

noncomputable section

namespace MarkedSurface

/-! ### Gluing on the circle -/

/-- The map `(t, y) ↦ (exp (2 π t), y)` of the plane onto the cylinder is open. -/
theorem isOpenMap_circleExp_prodMap :
    IsOpenMap (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) (id : ℝ → ℝ)) := by
  refine IsOpenMap.prodMap ?_ IsOpenMap.id
  exact isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isOpenMap

/-- A map is continuous on a set if its composite with an open surjection is continuous on the
preimage of the set. -/
theorem continuousOn_of_comp_isOpenMap {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {q : X → Y} (hq : IsOpenMap q) (hsurj : Function.Surjective q)
    {c : Y → Z} {s : Set Y} (h : ContinuousOn (c ∘ q) (q ⁻¹' s)) : ContinuousOn c s := by
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  have h1 : Tendsto (c ∘ q) (𝓝[q ⁻¹' s] x) (𝓝 (c (q x))) := h x hy
  have h2 : 𝓝[s] (q x) ≤ map q (𝓝[q ⁻¹' s] x) := by
    rw [nhdsWithin, nhdsWithin, Filter.map_inf_principal_preimage]
    exact inf_le_inf_right _ (hq.nhds_le x)
  exact (tendsto_map'_iff.2 h1).mono_left h2

/-- **Gluing on the circle.**  A map `β` of the strip over `[-3 ε, 3 ε]` and a map `σ` of the
strip over `[ε, 1 - ε]` which agree over `[ε, 3 ε]` and, after the shift by the period `1`, over
`[-3 ε, -ε]` are the two pieces of one map of the annulus. -/
theorem exists_circle_glue {X : Type*} {ε : ℝ} (hε : 0 < ε) (hε6 : ε < 1 / 6)
    {β σ : ℝ × ℝ → X}
    (h₁ : ∀ t ∈ Icc ε (3 * ε), ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = β (t, y))
    (h₂ : ∀ t ∈ Icc (-(3 * ε)) (-ε), ∀ y ∈ Icc (-1 : ℝ) 1, σ (t + 1, y) = β (t, y)) :
    ∃ c : Circle × ℝ → X,
      (∀ t ∈ Icc (-(3 * ε)) (3 * ε), ∀ y ∈ Icc (-1 : ℝ) 1,
        c (Circle.exp (2 * π * t), y) = β (t, y)) ∧
      ∀ t ∈ Icc ε (1 - ε), ∀ y ∈ Icc (-1 : ℝ) 1, c (Circle.exp (2 * π * t), y) = σ (t, y) := by
  choose τ hτ hτe using fun z : Circle => exists_mem_Ico_circleExp_eq z (-(3 * ε))
  refine ⟨fun q => if τ q.1 ≤ 3 * ε then β (τ q.1, q.2) else σ (τ q.1, q.2), ?_, ?_⟩
  · intro t ht y hy
    obtain ⟨n, hn⟩ := circleExp_eq_iff.1 (hτe (Circle.exp (2 * π * t)))
    have hmem := hτ (Circle.exp (2 * π * t))
    have h3 : (-1 : ℝ) < n := by linarith [hmem.1, ht.2]
    have h4 : (n : ℝ) < 1 := by linarith [hmem.2, ht.1]
    have h5 : -1 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    have h7 : n = 0 := by omega
    have h8 : τ (Circle.exp (2 * π * t)) = t := by rw [hn, h7]; simp
    show (if τ (Circle.exp (2 * π * t)) ≤ 3 * ε then _ else _) = _
    rw [h8, if_pos ht.2]
  · intro t ht y hy
    obtain ⟨n, hn⟩ := circleExp_eq_iff.1 (hτe (Circle.exp (2 * π * t)))
    have hmem := hτ (Circle.exp (2 * π * t))
    have h3 : (-2 : ℝ) < n := by linarith [hmem.1, ht.2]
    have h4 : (n : ℝ) < 1 := by linarith [hmem.2, ht.1]
    have h5 : -2 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    show (if τ (Circle.exp (2 * π * t)) ≤ 3 * ε then _ else _) = _
    obtain h7 | h7 : n = 0 ∨ n = -1 := by omega
    · have h8 : τ (Circle.exp (2 * π * t)) = t := by rw [hn, h7]; simp
      rw [h8]
      split_ifs with h9
      · exact (h₁ t ⟨ht.1, h9⟩ y hy).symm
      · rfl
    · have h8 : τ (Circle.exp (2 * π * t)) = t - 1 := by rw [hn, h7]; push_cast; ring
      rw [h8, if_pos (by linarith [ht.2])]
      have h9 := h₂ (t - 1) ⟨by linarith [hmem.1, h8], by linarith [ht.2]⟩ y hy
      rw [sub_add_cancel] at h9
      exact h9.symm

/-! ### Charts that carry the curve to the real axis -/

section Chart

variable {S : Type*} [TopologicalSpace S] {γ : Circle → S} {e : OpenPartialHomeomorph S ℂ}

/-- In a chart that carries the curve to the real axis the points of the path are real. -/
theorem chart_loopPath_eq_re
    (hflat : e '' (range γ ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target) {t : ℝ}
    (ht : loopPath γ t ∈ e.source) : e (loopPath γ t) = ((e (loopPath γ t)).re : ℂ) := by
  have h1 : e (loopPath γ t) ∈ {w : ℂ | w.im = 0} ∩ e.target := by
    rw [← hflat]
    exact mem_image_of_mem _ ⟨loopPath_mem_range γ t, ht⟩
  exact Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact h1.1)

/-- In a chart that carries a simple closed curve to the real axis the coordinate along the
axis is injective on each interval of the path shorter than the period. -/
theorem injOn_re_chart_loopPath (hγ : Function.Injective γ)
    (hflat : e '' (range γ ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target) {a b : ℝ}
    (hab : b - a < 1) (hsrc : loopPath γ '' Icc a b ⊆ e.source) :
    InjOn (fun t => (e (loopPath γ t)).re) (Icc a b) := by
  intro s hs t ht hst
  have hs' := hsrc (mem_image_of_mem _ hs)
  have ht' := hsrc (mem_image_of_mem _ ht)
  have h1 : e (loopPath γ s) = e (loopPath γ t) := by
    rw [chart_loopPath_eq_re hflat hs', chart_loopPath_eq_re hflat ht']
    exact congrArg _ hst
  exact injOn_loopPath hγ hab hs ht (e.injOn hs' ht' h1)

theorem continuousOn_re_chart_loopPath (hγ : Continuous γ) {a b : ℝ}
    (hsrc : loopPath γ '' Icc a b ⊆ e.source) :
    ContinuousOn (fun t => (e (loopPath γ t)).re) (Icc a b) :=
  Complex.continuous_re.comp_continuousOn
    (e.continuousOn.comp (continuous_loopPath hγ).continuousOn
      fun _ ht => hsrc (mem_image_of_mem _ ht))

/-- A chart round the base point of a simple closed curve, which carries the curve to the real
axis and in which the path runs to the right through the base point, has a restriction to a
disc round the base point which meets the curve in a connected set and in which every piece of
the path over `(0, 1)` runs to the right. -/
theorem exists_chart_loopPath_of_strictMonoOn [T2Space S] (hγ : IsEmbedding γ)
    (hflat : e '' (range γ ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ ≤ 1 / 8) (hsrc : loopPath γ '' Icc (-ε₀) ε₀ ⊆ e.source)
    (hmono : StrictMonoOn (fun t => (e (loopPath γ t)).re) (Icc (-ε₀) ε₀)) :
    ∃ e₀ : OpenPartialHomeomorph S ℂ, loopPath γ 0 ∈ e₀.source ∧
      e₀ '' (range γ ∩ e₀.source) = {w : ℂ | w.im = 0} ∩ e₀.target ∧
      IsPreconnected (range γ ∩ e₀.source) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < 1 → loopPath γ '' Icc s t ⊆ e₀.source →
        (e₀ (loopPath γ s)).re < (e₀ (loopPath γ t)).re := by
  have h0 : loopPath γ 0 ∈ e.source := hsrc (mem_image_of_mem _ ⟨by linarith, hε₀.le⟩)
  have hCc : IsClosed (loopPath γ '' Icc ε₀ (1 - ε₀)) :=
    (isCompact_Icc.image (continuous_loopPath hγ.continuous)).isClosed
  have h0C : loopPath γ 0 ∉ loopPath γ '' Icc ε₀ (1 - ε₀) := by
    rintro ⟨t, ht, hte⟩
    obtain ⟨n, hn⟩ := (loopPath_eq_iff hγ.injective).1 hte
    have h3 : (0 : ℝ) < n := by linarith [ht.1]
    have h4 : (n : ℝ) < 1 := by linarith [ht.2]
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  have hN : IsOpen (e.target ∩ e.symm ⁻¹' (loopPath γ '' Icc ε₀ (1 - ε₀))ᶜ) :=
    e.symm.isOpen_inter_preimage hCc.isOpen_compl
  have hw₀ : e (loopPath γ 0) ∈ e.target ∩ e.symm ⁻¹' (loopPath γ '' Icc ε₀ (1 - ε₀))ᶜ :=
    ⟨e.map_source h0, by
      show e.symm (e (loopPath γ 0)) ∉ _
      rw [e.left_inv h0]
      exact h0C⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hN _ hw₀
  set B : Set ℂ := Metric.ball (e (loopPath γ 0)) r with hB
  set e₀ : OpenPartialHomeomorph S ℂ :=
    e.trans (OpenPartialHomeomorph.ofSet B Metric.isOpen_ball) with he₀
  have hsource : ∀ q, q ∈ e₀.source ↔ q ∈ e.source ∧ e q ∈ B := fun q => by
    simp [he₀]
  have htarget : e₀.target = B := by
    ext w
    simp only [he₀, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, mem_inter_iff,
      mem_preimage, id]
    exact ⟨fun h => h.1, fun h => ⟨h, (hball h).1⟩⟩
  have hBt : B ⊆ e.target := fun w hw => (hball hw).1
  refine ⟨e₀, (hsource _).2 ⟨h0, Metric.mem_ball_self hr⟩, ?_, ?_, ?_⟩
  · rw [htarget]
    apply Subset.antisymm
    · rintro _ ⟨q, ⟨hqK, hq⟩, rfl⟩
      have h1 : e q ∈ {w : ℂ | w.im = 0} ∩ e.target := by
        rw [← hflat]
        exact mem_image_of_mem _ ⟨hqK, ((hsource q).1 hq).1⟩
      exact ⟨h1.1, ((hsource q).1 hq).2⟩
    · rintro w ⟨hw0, hwB⟩
      have h1 : w ∈ e '' (range γ ∩ e.source) := by
        rw [hflat]
        exact ⟨hw0, hBt hwB⟩
      obtain ⟨q, ⟨hqK, hq⟩, rfl⟩ := h1
      exact ⟨q, ⟨hqK, (hsource q).2 ⟨hq, hwB⟩⟩, rfl⟩
  · have h1 : range γ ∩ e₀.source = e.symm '' ({w : ℂ | w.im = 0} ∩ B) := by
      apply Subset.antisymm
      · rintro q ⟨hqK, hq⟩
        have h2 : e q ∈ {w : ℂ | w.im = 0} ∩ e.target := by
          rw [← hflat]
          exact mem_image_of_mem _ ⟨hqK, ((hsource q).1 hq).1⟩
        exact ⟨e q, ⟨h2.1, ((hsource q).1 hq).2⟩, e.left_inv ((hsource q).1 hq).1⟩
      · rintro _ ⟨w, ⟨hw0, hwB⟩, rfl⟩
        have h2 : w ∈ e '' (range γ ∩ e.source) := by
          rw [hflat]
          exact ⟨hw0, hBt hwB⟩
        obtain ⟨q, ⟨hqK, hq⟩, rfl⟩ := h2
        rw [e.left_inv hq]
        exact ⟨hqK, (hsource q).2 ⟨hq, hwB⟩⟩
    rw [h1]
    have hconv : Convex ℝ ({w : ℂ | w.im = 0} ∩ B) := by
      refine Convex.inter ?_ (convex_ball _ _)
      intro z hz w hw a b _ _ _
      have hz' : z.im = 0 := hz
      have hw' : w.im = 0 := hw
      simp [hz', hw']
    exact hconv.isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_right.trans hBt))
  · intro s t hs hst ht hsub
    have hout : ∀ u ∈ Icc s t, u < ε₀ ∨ 1 - ε₀ < u := by
      intro u hu
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      have h1 := (hsource _).1 (hsub (mem_image_of_mem _ hu))
      have h2 := (hball h1.2).2
      have h3 : e.symm (e (loopPath γ u)) ∉ loopPath γ '' Icc ε₀ (1 - ε₀) := h2
      rw [e.left_inv h1.1] at h3
      exact h3 (mem_image_of_mem _ ⟨hcon.1, hcon.2⟩)
    show (e (loopPath γ s)).re < (e (loopPath γ t)).re
    rcases hout s ⟨le_rfl, hst.le⟩ with h1 | h1
    · rcases hout t ⟨hst.le, le_rfl⟩ with h2 | h2
      · exact hmono ⟨by linarith, h1.le⟩ ⟨by linarith, h2.le⟩ hst
      · rcases hout (1 / 2) ⟨by linarith, by linarith⟩ with h3 | h3 <;> linarith
    · have h2 : 1 - ε₀ < t := h1.trans hst
      have h3 := hmono (a := s - 1) (b := t - 1) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
      have h4 := loopPath_sub_intCast γ s 1
      have h5 := loopPath_sub_intCast γ t 1
      rw [Int.cast_one] at h4 h5
      simp only [h4, h5] at h3
      exact h3

/-- **The chart at the base point.**  A flat simple closed curve has a chart round its base
point which carries the curve to the real axis, meets the curve in a connected set, and in
which every piece of the path over `(0, 1)` runs to the right. -/
theorem exists_chart_loopPath [T2Space S] (hγ : IsEmbedding γ)
    (hflat : PlanarAt (range γ) (γ 1) {w | w.im = 0}) :
    ∃ e₀ : OpenPartialHomeomorph S ℂ, loopPath γ 0 ∈ e₀.source ∧
      e₀ '' (range γ ∩ e₀.source) = {w : ℂ | w.im = 0} ∩ e₀.target ∧
      IsPreconnected (range γ ∩ e₀.source) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < 1 → loopPath γ '' Icc s t ⊆ e₀.source →
        (e₀ (loopPath γ s)).re < (e₀ (loopPath γ t)).re := by
  obtain ⟨e, h1, -, hfl⟩ := hflat
  have hp := continuous_loopPath hγ.continuous
  have h0 : loopPath γ 0 ∈ e.source := by rw [loopPath_zero]; exact h1
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (e.open_source.preimage hp) 0 h0
  obtain ⟨ε₀, hε₀, hε₀', hε₀δ⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ ε₀ < δ :=
    ⟨min (δ / 2) (1 / 8), lt_min (by linarith) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hsrc : loopPath γ '' Icc (-ε₀) ε₀ ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩
    refine hδs (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases (continuousOn_re_chart_loopPath hγ.continuous hsrc).strictMonoOn_of_injOn_Icc'
    (by linarith) (injOn_re_chart_loopPath hγ.injective hfl (by linarith) hsrc) with hm | hm
  · exact exists_chart_loopPath_of_strictMonoOn hγ hfl hε₀ hε₀' hsrc hm
  · -- the path runs to the left: turn the chart by a half turn
    refine exists_chart_loopPath_of_strictMonoOn (e := e.transHomeomorph (Homeomorph.neg ℂ)) hγ
      ?_ hε₀ hε₀' hsrc ?_
    · apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        have h2 : e q ∈ {w : ℂ | w.im = 0} ∩ e.target := by
          rw [← hfl]
          exact mem_image_of_mem _ hq
        refine ⟨?_, ?_⟩
        · show (-(e q)).im = 0
          rw [Complex.neg_im, h2.1, neg_zero]
        · show -(-(e q)) ∈ e.target
          rw [neg_neg]
          exact h2.2
      · rintro w ⟨hw0, hwt⟩
        have hw0' : w.im = 0 := hw0
        have hwt' : -w ∈ e.target := hwt
        have h2 : -w ∈ e '' (range γ ∩ e.source) := by
          rw [hfl]
          exact ⟨by show (-w).im = 0; rw [Complex.neg_im, hw0', neg_zero], hwt'⟩
        obtain ⟨q, hq, hqe⟩ := h2
        exact ⟨q, hq, by show -(e q) = w; rw [hqe, neg_neg]⟩
    · intro s hs t ht hst
      show (-(e (loopPath γ s))).re < (-(e (loopPath γ t))).re
      rw [Complex.neg_re, Complex.neg_re, neg_lt_neg_iff]
      exact hm hs ht hst

end Chart

/-! ### The collar -/

section Collar

variable {S : Type*} [TopologicalSpace S] {γ : Circle → S} {e : OpenPartialHomeomorph S ℂ}

/-- **Closing a strip to a collar.**  Let `e` be a chart round the base point of a simple closed
curve `γ` which carries the curve to the real axis, with the path running to the right, and
which contains the piece of the path over `[-3 ε, 3 ε]`.  Suppose that for every open set `W'`
round the piece of the path over `[3 ε, 1 - 3 ε]` there is a strip `σ` along the path over
`[ε, 1 - ε]`, as thin as we please, which over `[ε, 3 ε]` and over `[1 - 3 ε, 1 - ε]` is a
rectangle in the chart `e`, of the heights `κₐ` and `κ_b`, and which maps `[3 ε, 1 - 3 ε]` into
`W'`.  Then the curve has a collar inside any given neighbourhood `W`.

The strip is closed by a bead round the base point: the rectangle in `e` over `[-3 ε, 3 ε]`
whose height is `κ_b` on the left of the point over `-ε`, `κₐ` on the right of the point over
`ε`, and varies linearly in between; the strip is taken with `W'` the complement in `W` of the
closed rectangle over `[-2 ε, 2 ε]` which contains the middle of the bead. -/
theorem exists_collar_circle_of_strip [T2Space S] (hγ : IsEmbedding γ) {W : Set S}
    (hW : IsOpen W) (hγW : range γ ⊆ W) {ε : ℝ} (hε : 0 < ε) (hε6 : ε < 1 / 6)
    (hsrc : loopPath γ '' Icc (-(3 * ε)) (3 * ε) ⊆ e.source)
    (hflat : e '' (range γ ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target)
    (hdir : (e (loopPath γ ε)).re < (e (loopPath γ (3 * ε))).re)
    (hstrip : ∀ W' : Set S, IsOpen W' → loopPath γ '' Icc (3 * ε) (1 - 3 * ε) ⊆ W' →
      ∀ κ : ℝ, 0 < κ → ∃ κa κb : ℝ, 0 < κa ∧ κa ≤ κ ∧ 0 < κb ∧ κb ≤ κ ∧ ∃ σ : ℝ × ℝ → S,
        ContinuousOn σ (Icc ε (1 - ε) ×ˢ Icc (-1) 1) ∧ InjOn σ (Icc ε (1 - ε) ×ˢ Icc (-1) 1) ∧
        (∀ t ∈ Icc ε (1 - ε), σ (t, 0) = loopPath γ t) ∧
        (∀ t ∈ Icc ε (3 * ε), ∀ y ∈ Icc (-1 : ℝ) 1,
          e (loopPath γ t) + ((κa * y : ℝ) : ℂ) * Complex.I ∈ e.target ∧
            σ (t, y) = e.symm (e (loopPath γ t) + ((κa * y : ℝ) : ℂ) * Complex.I)) ∧
        (∀ t ∈ Icc (1 - 3 * ε) (1 - ε), ∀ y ∈ Icc (-1 : ℝ) 1,
          e (loopPath γ t) + ((κb * y : ℝ) : ℂ) * Complex.I ∈ e.target ∧
            σ (t, y) = e.symm (e (loopPath γ t) + ((κb * y : ℝ) : ℂ) * Complex.I)) ∧
        σ '' (Icc (3 * ε) (1 - 3 * ε) ×ˢ Icc (-1) 1) ⊆ W' ∧
        IsOpen (σ '' (Ioo ε (1 - ε) ×ˢ Ioo (-1) 1))) :
    ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
      InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
      c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z := by
  have hpinj : ∀ s t, loopPath γ s = loopPath γ t → ∃ n : ℤ, s = t + n := fun s t h =>
    (loopPath_eq_iff hγ.injective).1 h
  -- the coordinate along the axis
  set x : ℝ → ℝ := fun t => (e (loopPath γ t)).re with hx
  have hI : ∀ t ∈ Icc (-(3 * ε)) (3 * ε), loopPath γ t ∈ e.source := fun t ht =>
    hsrc (mem_image_of_mem _ ht)
  have hxe : ∀ t ∈ Icc (-(3 * ε)) (3 * ε), e (loopPath γ t) = (x t : ℂ) := fun t ht =>
    chart_loopPath_eq_re hflat (hI t ht)
  have hxc : ContinuousOn x (Icc (-(3 * ε)) (3 * ε)) :=
    continuousOn_re_chart_loopPath hγ.continuous hsrc
  have hxinj : InjOn x (Icc (-(3 * ε)) (3 * ε)) :=
    injOn_re_chart_loopPath hγ.injective hflat (by linarith) hsrc
  have hxmono : StrictMonoOn x (Icc (-(3 * ε)) (3 * ε)) := by
    rcases hxc.strictMonoOn_of_injOn_Icc' (by linarith) hxinj with h | h
    · exact h
    · exact absurd (h ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith : ε < 3 * ε)) (not_lt.2 hdir.le)
  have hmem : ∀ {t : ℝ}, -(3 * ε) ≤ t → t ≤ 3 * ε → t ∈ Icc (-(3 * ε)) (3 * ε) := fun h1 h2 =>
    ⟨h1, h2⟩
  have hx32 : x (-(3 * ε)) < x (-(2 * ε)) :=
    hxmono (hmem le_rfl (by linarith)) (hmem (by linarith) (by linarith)) (by linarith)
  have hx21 : x (-(2 * ε)) < x (-ε) :=
    hxmono (hmem (by linarith) (by linarith)) (hmem (by linarith) (by linarith)) (by linarith)
  have hx11 : x (-ε) < x ε :=
    hxmono (hmem (by linarith) (by linarith)) (hmem (by linarith) (by linarith)) (by linarith)
  have hx12 : x ε < x (2 * ε) :=
    hxmono (hmem (by linarith) (by linarith)) (hmem (by linarith) (by linarith)) (by linarith)
  have hx23 : x (2 * ε) < x (3 * ε) :=
    hxmono (hmem (by linarith) (by linarith)) (hmem (by linarith) le_rfl) (by linarith)
  have hxI : ∀ t ∈ Icc (-(3 * ε)) (3 * ε), x t ∈ Icc (x (-(3 * ε))) (x (3 * ε)) := fun t ht =>
    ⟨hxmono.monotoneOn (hmem le_rfl (by linarith)) ht ht.1,
      hxmono.monotoneOn ht (hmem (by linarith) le_rfl) ht.2⟩
  -- a rectangle round the axis inside the chart, over `W`
  have hΩo : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.symm.isOpen_inter_preimage hW
  have hxΩ : ∀ t ∈ Icc (-(3 * ε)) (3 * ε), (x t : ℂ) ∈ e.target ∩ e.symm ⁻¹' W := by
    intro t ht
    rw [← hxe t ht]
    refine ⟨e.map_source (hI t ht), ?_⟩
    show e.symm (e (loopPath γ t)) ∈ W
    rw [e.left_inv (hI t ht)]
    exact hγW (loopPath_mem_range γ t)
  have hLΩ : (fun ξ : ℝ => (ξ : ℂ)) '' Icc (x (-(3 * ε))) (x (3 * ε)) ⊆
      e.target ∩ e.symm ⁻¹' W := by
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by linarith) hxc hξ
    exact hxΩ u hu
  obtain ⟨δ, hδ, hδΩ⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hΩo hLΩ
  have hrect : ∀ ξ h : ℝ, ξ ∈ Icc (x (-(3 * ε))) (x (3 * ε)) → |h| ≤ δ / 2 →
      (ξ : ℂ) + (h : ℂ) * Complex.I ∈ e.target ∩ e.symm ⁻¹' W := by
    intro ξ h hξ hh
    refine hδΩ (Metric.mem_thickening_iff.2 ⟨(ξ : ℂ), mem_image_of_mem _ hξ, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  -- the closed rectangle round the middle of the bead
  set rect : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I with hrectdef
  have hrectc : Continuous rect := by fun_prop
  set R : Set ℂ := rect '' (Icc (x (-(2 * ε))) (x (2 * ε)) ×ˢ Icc (-(δ / 2)) (δ / 2)) with hR
  have hRt : R ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hrect q.1 q.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ (abs_le.2 hq.2)).1
  have hDc : IsClosed (e.symm '' R) :=
    (((isCompact_Icc.prod isCompact_Icc).image hrectc).image_of_continuousOn
      (e.continuousOn_symm.mono hRt)).isClosed
  have hγW' : loopPath γ '' Icc (3 * ε) (1 - 3 * ε) ⊆ W \ e.symm '' R := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hγW (loopPath_mem_range γ t), ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hqe⟩
    have hqt : rect q ∈ e.target := hRt (mem_image_of_mem _ hq)
    have h1 : rect q ∈ {w : ℂ | w.im = 0} ∩ e.target := by
      rw [← hflat]
      exact ⟨e.symm (rect q), ⟨hqe ▸ loopPath_mem_range γ t, e.map_target hqt⟩, e.right_inv hqt⟩
    have h2 : q.2 = 0 := by simpa [rect] using h1.1
    obtain ⟨u, hu, hux⟩ := intermediate_value_Icc (by linarith)
      (hxc.mono (Icc_subset_Icc (by linarith) (by linarith))) hq.1
    have hu3 : u ∈ Icc (-(3 * ε)) (3 * ε) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h3 : rect q = e (loopPath γ u) := by
      rw [hxe u hu3, hux]
      simp [rect, h2]
    have h4 : loopPath γ t = loopPath γ u := by rw [← hqe, h3, e.left_inv (hI u hu3)]
    obtain ⟨n, hn⟩ := hpinj t u h4
    have h5 : (0 : ℝ) < n := by linarith [ht.1, hu.2]
    have h6 : (n : ℝ) < 1 := by linarith [ht.2, hu.1]
    have h7 : 0 < n := by exact_mod_cast h5
    have h8 : n < 1 := by exact_mod_cast h6
    omega
  obtain ⟨κa, κb, hκa, hκa', hκb, hκb', σ, hσc, hσi, hσ0, hσa, hσb, hσW, hσo⟩ :=
    hstrip (W \ e.symm '' R) (hW.sdiff hDc) hγW' (δ / 2) (by linarith)
  -- the height of the bead
  set lam : ℝ → ℝ := fun ξ => max 0 (min 1 ((ξ - x (-ε)) / (x ε - x (-ε)))) with hlam
  set κ : ℝ → ℝ := fun ξ => κb + (κa - κb) * lam ξ with hκ
  have hlamc : Continuous lam := by fun_prop
  have hκc : Continuous κ := by fun_prop
  have hlam01 : ∀ ξ, 0 ≤ lam ξ ∧ lam ξ ≤ 1 := fun ξ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hκconv : ∀ ξ, κ ξ = (1 - lam ξ) * κb + lam ξ * κa := fun ξ => by
    simp only [hκ]
    ring
  have hκpos : ∀ ξ, 0 < κ ξ := by
    intro ξ
    rw [hκconv]
    rcases (hlam01 ξ).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hκb
    · have h1 : 0 ≤ (1 - lam ξ) * κb := mul_nonneg (by linarith [(hlam01 ξ).2]) hκb.le
      have h2 : 0 < lam ξ * κa := mul_pos h0 hκa
      linarith
  have hκle : ∀ ξ, κ ξ ≤ δ / 2 := by
    intro ξ
    rw [hκconv]
    have h1 := mul_le_mul_of_nonneg_left hκb' (sub_nonneg.2 (hlam01 ξ).2)
    have h2 := mul_le_mul_of_nonneg_left hκa' (hlam01 ξ).1
    linarith
  have hκa_eq : ∀ ξ, x ε ≤ ξ → κ ξ = κa := by
    intro ξ hξ
    have h1 : 1 ≤ (ξ - x (-ε)) / (x ε - x (-ε)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : lam ξ = 1 := by
      simp only [hlam]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    rw [hκconv, h2]
    ring
  have hκb_eq : ∀ ξ, ξ ≤ x (-ε) → κ ξ = κb := by
    intro ξ hξ
    have h1 : (ξ - x (-ε)) / (x ε - x (-ε)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h2 : lam ξ = 0 := by
      simp only [hlam]
      rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
    rw [hκconv, h2]
    ring
  -- the bead
  set ι : ℝ × ℝ → ℂ := fun q => rect (x q.1, κ (x q.1) * q.2) with hι
  set β : ℝ × ℝ → S := fun q => e.symm (ι q) with hβ
  have hιabs : ∀ t : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, |κ (x t) * y| ≤ δ / 2 := by
    intro t y hy
    rw [abs_mul, abs_of_pos (hκpos _)]
    calc κ (x t) * |y| ≤ κ (x t) * 1 := mul_le_mul_of_nonneg_left (abs_le.2 hy) (hκpos _).le
      _ ≤ δ / 2 := by rw [mul_one]; exact hκle _
  have hιΩ : ∀ t ∈ Icc (-(3 * ε)) (3 * ε), ∀ y ∈ Icc (-1 : ℝ) 1,
      ι (t, y) ∈ e.target ∩ e.symm ⁻¹' W := fun t ht y hy =>
    hrect (x t) (κ (x t) * y) (hxI t ht) (hιabs t y hy)
  have hιc : ContinuousOn ι (Icc (-(3 * ε)) (3 * ε) ×ˢ Icc (-1) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => x q.1) (Icc (-(3 * ε)) (3 * ε) ×ˢ Icc (-1) 1) :=
      hxc.comp continuous_fst.continuousOn fun q hq => hq.1
    exact hrectc.comp_continuousOn
      (h1.prodMk ((hκc.comp_continuousOn h1).mul continuous_snd.continuousOn))
  have hβc : ContinuousOn β (Icc (-(3 * ε)) (3 * ε) ×ˢ Icc (-1) 1) :=
    e.continuousOn_symm.comp hιc fun q hq => (hιΩ q.1 hq.1 q.2 hq.2).1
  have hιre : ∀ q : ℝ × ℝ, (ι q).re = x q.1 := fun q => by simp [ι, rect]
  have hιim : ∀ q : ℝ × ℝ, (ι q).im = κ (x q.1) * q.2 := fun q => by simp [ι, rect]
  have hβinj : InjOn β (Icc (-(3 * ε)) (3 * ε) ×ˢ Icc (-1) 1) := by
    rintro ⟨t, y⟩ hq ⟨t', y'⟩ hq' h
    have h0 : ι (t, y) = ι (t', y') :=
      e.symm.injOn (hιΩ t hq.1 y hq.2).1 (hιΩ t' hq'.1 y' hq'.2).1 h
    have h1 : x t = x t' := by
      have := congrArg Complex.re h0
      rwa [hιre, hιre] at this
    have h2 : t = t' := hxinj hq.1 hq'.1 h1
    subst h2
    have h3 : κ (x t) * y = κ (x t) * y' := by
      have := congrArg Complex.im h0
      rwa [hιim, hιim] at this
    rw [mul_left_cancel₀ (hκpos _).ne' h3]
  have hβσ₁ : ∀ t ∈ Icc ε (3 * ε), ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = β (t, y) := by
    intro t ht y hy
    have ht3 : t ∈ Icc (-(3 * ε)) (3 * ε) := ⟨by linarith [ht.1], ht.2⟩
    rw [(hσa t ht y hy).2]
    show _ = e.symm ((x t : ℂ) + ((κ (x t) * y : ℝ) : ℂ) * Complex.I)
    rw [hxe t ht3, hκa_eq (x t) (hxmono.monotoneOn (hmem (by linarith) (by linarith)) ht3 ht.1)]
  have hβσ₂ : ∀ t ∈ Icc (-(3 * ε)) (-ε), ∀ y ∈ Icc (-1 : ℝ) 1, σ (t + 1, y) = β (t, y) := by
    intro t ht y hy
    have ht3 : t ∈ Icc (-(3 * ε)) (3 * ε) := ⟨ht.1, by linarith [ht.2]⟩
    rw [(hσb (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy).2, loopPath_add_one]
    show _ = e.symm ((x t : ℂ) + ((κ (x t) * y : ℝ) : ℂ) * Complex.I)
    rw [hxe t ht3, hκb_eq (x t) (hxmono.monotoneOn ht3 (hmem (by linarith) (by linarith)) ht.2)]
  have hβD : ∀ t ∈ Icc (-(2 * ε)) (2 * ε), ∀ y ∈ Icc (-1 : ℝ) 1, β (t, y) ∈ e.symm '' R := by
    intro t ht y hy
    refine mem_image_of_mem _ (mem_image_of_mem _ ⟨⟨?_, ?_⟩, abs_le.1 (hιabs t y hy)⟩)
    · exact hxmono.monotoneOn (hmem (by linarith) (by linarith))
        (hmem (by linarith [ht.1]) (by linarith [ht.2])) ht.1
    · exact hxmono.monotoneOn (hmem (by linarith [ht.1]) (by linarith [ht.2]))
        (hmem (by linarith) (by linarith)) ht.2
  have hβo : IsOpen (β '' (Ioo (-(2 * ε)) (2 * ε) ×ˢ Ioo (-1) 1)) := by
    have hUo : IsOpen {w : ℂ | w.re ∈ Ioo (x (-(2 * ε))) (x (2 * ε)) ∧ |w.im| < κ w.re} :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) (hκc.comp Complex.continuous_re))
    have hUt : {w : ℂ | w.re ∈ Ioo (x (-(2 * ε))) (x (2 * ε)) ∧ |w.im| < κ w.re} ⊆
        e.target := by
      intro w hw
      rw [← Complex.re_add_im w]
      exact (hrect w.re w.im ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
        (hw.2.le.trans (hκle _))).1
    have himg : β '' (Ioo (-(2 * ε)) (2 * ε) ×ˢ Ioo (-1) 1) =
        e.symm '' {w : ℂ | w.re ∈ Ioo (x (-(2 * ε))) (x (2 * ε)) ∧ |w.im| < κ w.re} := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, y⟩, hq, rfl⟩
        refine ⟨ι (t, y), ⟨?_, ?_⟩, rfl⟩
        · rw [hιre]
          exact ⟨hxmono (hmem (by linarith) (by linarith))
              (hmem (by linarith [hq.1.1]) (by linarith [hq.1.2])) hq.1.1,
            hxmono (hmem (by linarith [hq.1.1]) (by linarith [hq.1.2]))
              (hmem (by linarith) (by linarith)) hq.1.2⟩
        · rw [hιre, hιim, abs_mul, abs_of_pos (hκpos _)]
          calc κ (x t) * |y| < κ (x t) * 1 :=
                mul_lt_mul_of_pos_left (abs_lt.2 hq.2) (hκpos _)
            _ = κ (x t) := mul_one _
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨t, ht, htx⟩ := intermediate_value_Icc (by linarith)
          (hxc.mono (Icc_subset_Icc (by linarith) (by linarith))) (Ioo_subset_Icc_self hw.1)
        have htx' : x t = w.re := htx
        have ht' : t ∈ Ioo (-(2 * ε)) (2 * ε) := by
          refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
          · rintro rfl
            exact hw.1.1.ne htx'
          · rintro rfl
            exact hw.1.2.ne htx'.symm
        refine ⟨(t, w.im / κ w.re), ⟨ht', ?_⟩, ?_⟩
        · rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (hκpos _), div_lt_one (hκpos _)]
          exact hw.2
        · show e.symm ((x t : ℂ) + ((κ (x t) * (w.im / κ w.re) : ℝ) : ℂ) * Complex.I) = e.symm w
          rw [htx', mul_div_cancel₀ _ (hκpos _).ne', Complex.re_add_im]
    rw [himg]
    exact e.symm.isOpen_image_of_subset_source hUo hUt
  -- the collar
  obtain ⟨c, hc₁, hc₂⟩ := exists_circle_glue hε hε6 hβσ₁ hβσ₂
  have hsurj : Function.Surjective fun t : ℝ => Circle.exp (2 * π * t) := fun z => by
    obtain ⟨t, -, ht⟩ := exists_mem_Ico_circleExp_eq z 0
    exact ⟨t, ht⟩
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_of_comp_isOpenMap isOpenMap_circleExp_prodMap
      (hsurj.prodMap Function.surjective_id) (continuousOn_of_locally_continuousOn ?_)
    rintro ⟨t₀, y₀⟩ -
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t₀ - n ∈ Ioo (-(3 * ε)) (3 * ε) ∨ t₀ - n ∈ Ioo ε (1 - ε) := by
      refine ⟨⌊t₀ + 2 * ε⌋, ?_⟩
      have h1 := Int.floor_le (t₀ + 2 * ε)
      have h2 := Int.lt_floor_add_one (t₀ + 2 * ε)
      rcases lt_or_ge (t₀ - ⌊t₀ + 2 * ε⌋) (3 * ε) with h | h
      · exact Or.inl ⟨by linarith, h⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rcases hn with hn | hn
    · refine ⟨{q : ℝ × ℝ | q.1 - n ∈ Ioo (-(3 * ε)) (3 * ε)},
        isOpen_Ioo.preimage (by fun_prop), hn, ?_⟩
      have h1 : ContinuousOn (fun q : ℝ × ℝ => β (q.1 - n, q.2))
          (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id ⁻¹' (univ ×ˢ Icc (-1) 1) ∩
            {q : ℝ × ℝ | q.1 - n ∈ Ioo (-(3 * ε)) (3 * ε)}) :=
        hβc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - (n : ℝ), q.2)).continuousOn
          fun q hq => ⟨Ioo_subset_Icc_self hq.2, hq.1.2⟩
      refine h1.congr fun q hq => ?_
      show c (Circle.exp (2 * π * q.1), q.2) = β (q.1 - n, q.2)
      rw [← hc₁ (q.1 - n) (Ioo_subset_Icc_self hq.2) q.2 hq.1.2, circleExp_sub_intCast]
    · refine ⟨{q : ℝ × ℝ | q.1 - n ∈ Ioo ε (1 - ε)},
        isOpen_Ioo.preimage (by fun_prop), hn, ?_⟩
      have h1 : ContinuousOn (fun q : ℝ × ℝ => σ (q.1 - n, q.2))
          (Prod.map (fun t : ℝ => Circle.exp (2 * π * t)) id ⁻¹' (univ ×ˢ Icc (-1) 1) ∩
            {q : ℝ × ℝ | q.1 - n ∈ Ioo ε (1 - ε)}) :=
        hσc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - (n : ℝ), q.2)).continuousOn
          fun q hq => ⟨Ioo_subset_Icc_self hq.2, hq.1.2⟩
      refine h1.congr fun q hq => ?_
      show c (Circle.exp (2 * π * q.1), q.2) = σ (q.1 - n, q.2)
      rw [← hc₂ (q.1 - n) (Ioo_subset_Icc_self hq.2) q.2 hq.1.2, circleExp_sub_intCast]
  · -- a point of the bead against any point
    have key : ∀ t ∈ Icc (-(2 * ε)) (2 * ε), ∀ t' ∈ Ico (-(2 * ε)) (-(2 * ε) + 1),
        ∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1,
        c (Circle.exp (2 * π * t), y) = c (Circle.exp (2 * π * t'), y') →
        Circle.exp (2 * π * t) = Circle.exp (2 * π * t') ∧ y = y' := by
      intro t ht t' ht' y hy y' hy' h
      have ht3 : t ∈ Icc (-(3 * ε)) (3 * ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hc₁ t ht3 y hy] at h
      rcases le_or_gt t' (3 * ε) with h1 | h1
      · have ht3' : t' ∈ Icc (-(3 * ε)) (3 * ε) := ⟨by linarith [ht'.1], h1⟩
        rw [hc₁ t' ht3' y' hy'] at h
        have h2 := hβinj (mk_mem_prod ht3 hy) (mk_mem_prod ht3' hy') h
        rw [Prod.mk.injEq] at h2
        exact ⟨by rw [h2.1], h2.2⟩
      · rcases lt_or_ge t' (1 - 3 * ε) with h2 | h2
        · rw [hc₂ t' ⟨by linarith, by linarith⟩ y' hy'] at h
          have h3 := (hσW ⟨(t', y'), ⟨⟨h1.le, h2.le⟩, hy'⟩, rfl⟩).2
          rw [← h] at h3
          exact absurd (hβD t ht y hy) h3
        · have ht3' : t' - 1 ∈ Icc (-(3 * ε)) (-ε) := ⟨by linarith, by linarith [ht'.2]⟩
          rw [hc₂ t' ⟨by linarith, by linarith [ht'.2]⟩ y' hy'] at h
          have h3 := hβσ₂ (t' - 1) ht3' y' hy'
          rw [sub_add_cancel] at h3
          rw [h3] at h
          have h4 := hβinj (mk_mem_prod ht3 hy)
            (mk_mem_prod ⟨ht3'.1, by linarith [ht3'.2]⟩ hy') h
          rw [Prod.mk.injEq] at h4
          refine ⟨?_, h4.2⟩
          rw [h4.1]
          have h5 := circleExp_sub_intCast t' 1
          rwa [Int.cast_one] at h5
    rintro ⟨z, y⟩ hzy ⟨z', y'⟩ hzy' h
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq z (-(2 * ε))
    obtain ⟨t', ht', rfl⟩ := exists_mem_Ico_circleExp_eq z' (-(2 * ε))
    have hy : y ∈ Icc (-1 : ℝ) 1 := hzy.2
    have hy' : y' ∈ Icc (-1 : ℝ) 1 := hzy'.2
    rcases le_or_gt t (2 * ε) with h1 | h1
    · obtain ⟨h2, h3⟩ := key t ⟨ht.1, h1⟩ t' ht' y hy y' hy' h
      rw [h2, h3]
    · rcases le_or_gt t' (2 * ε) with h2 | h2
      · obtain ⟨h3, h4⟩ := key t' ⟨ht'.1, h2⟩ t ht y' hy' y hy h.symm
        rw [h3, h4]
      · rw [hc₂ t ⟨by linarith, by linarith [ht.2]⟩ y hy,
          hc₂ t' ⟨by linarith, by linarith [ht'.2]⟩ y' hy'] at h
        have h3 := hσi (mk_mem_prod ⟨by linarith, by linarith [ht.2]⟩ hy)
          (mk_mem_prod ⟨by linarith, by linarith [ht'.2]⟩ hy') h
        rw [Prod.mk.injEq] at h3
        rw [h3.1, h3.2]
  · have himg : c '' (univ ×ˢ Ioo (-1) 1) =
        β '' (Ioo (-(2 * ε)) (2 * ε) ×ˢ Ioo (-1) 1) ∪ σ '' (Ioo ε (1 - ε) ×ˢ Ioo (-1) 1) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨z, y⟩, hzy, rfl⟩
        obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq z (-ε)
        have hy : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hzy.2
        rcases lt_or_ge t (2 * ε) with h | h
        · exact Or.inl ⟨(t, y), ⟨⟨by linarith [ht.1], h⟩, hzy.2⟩,
            (hc₁ t ⟨by linarith [ht.1], by linarith⟩ y hy).symm⟩
        · exact Or.inr ⟨(t, y), ⟨⟨by linarith, by linarith [ht.2]⟩, hzy.2⟩,
            (hc₂ t ⟨by linarith, by linarith [ht.2]⟩ y hy).symm⟩
      · rintro _ (⟨⟨t, y⟩, hq, rfl⟩ | ⟨⟨t, y⟩, hq, rfl⟩)
        · exact ⟨(Circle.exp (2 * π * t), y), ⟨mem_univ _, hq.2⟩,
            hc₁ t ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ y (Ioo_subset_Icc_self hq.2)⟩
        · exact ⟨(Circle.exp (2 * π * t), y), ⟨mem_univ _, hq.2⟩,
            hc₂ t (Ioo_subset_Icc_self hq.1) y (Ioo_subset_Icc_self hq.2)⟩
    rw [himg]
    exact hβo.union hσo
  · rintro _ ⟨⟨z, y⟩, hzy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq z (-(3 * ε))
    have hy : y ∈ Icc (-1 : ℝ) 1 := hzy.2
    rcases le_or_gt t (3 * ε) with h | h
    · rw [hc₁ t ⟨ht.1, h⟩ y hy]
      exact (hιΩ t ⟨ht.1, h⟩ y hy).2
    · rw [hc₂ t ⟨by linarith, by linarith [ht.2]⟩ y hy]
      exact (hσW ⟨(t, y), ⟨⟨h.le, by linarith [ht.2]⟩, hy⟩, rfl⟩).1
  · intro z
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq z (-(3 * ε))
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases le_or_gt t (3 * ε) with h | h
    · rw [hc₁ t ⟨ht.1, h⟩ 0 h0]
      show e.symm ((x t : ℂ) + ((κ (x t) * 0 : ℝ) : ℂ) * Complex.I) = _
      rw [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, ← hxe t ⟨ht.1, h⟩,
        e.left_inv (hI t ⟨ht.1, h⟩)]
      rfl
    · rw [hc₂ t ⟨by linarith, by linarith [ht.2]⟩ 0 h0, hσ0 t ⟨by linarith, by linarith [ht.2]⟩]
      rfl

end Collar

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold I 1 S] {γ : Circle → S}

/-- **The collar of a flat simple closed curve.**  A flat simple closed curve of an oriented
surface has a collar inside any given neighbourhood.

The chart at the base point in which the path runs to the right belongs to the admissible family
of charts along the path over `[ε, 1 - ε]` (`MarkedSurface.exists_isAdmissible`), itself or after
complex conjugation; the strip over `[ε, 1 - ε]` which begins and ends as a rectangle in this
chart (`MarkedSurface.exists_strip_of_isAdmissible`) is closed by a bead round the base point. -/
theorem exists_collar_circle (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hγ : IsEmbedding γ) (hflat : ∀ z, PlanarAt (range γ) (γ z) {w | w.im = 0}) {W : Set S}
    (hW : IsOpen W) (hγW : range γ ⊆ W) :
    ∃ c : Circle × ℝ → S, ContinuousOn c (univ ×ˢ Icc (-1) 1) ∧
      InjOn c (univ ×ˢ Icc (-1) 1) ∧ IsOpen (c '' (univ ×ˢ Ioo (-1) 1)) ∧
      c '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, c (z, 0) = γ z := by
  obtain ⟨e₀, h0, hfl, hconn, hdir⟩ := exists_chart_loopPath hγ (hflat 1)
  have hp := continuous_loopPath hγ.continuous
  -- the piece of the path round the base point inside the chart
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (e₀.open_source.preimage hp) 0 h0
  obtain ⟨ε, hε, hε6, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 6 ∧ 3 * ε < δ :=
    ⟨min (δ / 6) (1 / 12), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num),
      by linarith [min_le_left (δ / 6) (1 / 12)]⟩
  have hsrc : loopPath γ '' Icc (-(3 * ε)) (3 * ε) ⊆ e₀.source := by
    rintro _ ⟨t, ht, rfl⟩
    refine hδs (Metric.mem_ball.2 ?_)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the admissible family over `[ε, 1 - ε]`
  have hinj : InjOn (loopPath γ) (Icc ε (1 - ε)) := injOn_loopPath hγ.injective (by linarith)
  have hK : loopPath γ '' Icc ε (1 - ε) ⊆ range γ := by
    rintro _ ⟨t, -, rfl⟩
    exact loopPath_mem_range γ t
  obtain ⟨𝒜, h𝒜, h2, h3⟩ := exists_isAdmissible o hE (by linarith) hp.continuousOn hinj hK
  obtain ⟨e, he, hes⟩ : ∃ e ∈ 𝒜, e.source = e₀.source := by
    rcases h3 e₀ hfl hconn fun s t hs hst ht h => hdir s t (by linarith) hst (by linarith) h
      with h | h
    · exact ⟨e₀, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  have hcov : ∀ t ∈ Icc ε (1 - ε), ∃ e' ∈ 𝒜, loopPath γ t ∈ e'.source := by
    intro t ht
    obtain ⟨e₁, h1, -, h1f⟩ := hflat (Circle.exp (2 * π * t))
    obtain ⟨e', he', hte', -⟩ := h2 e₁ h1f t ht h1
    exact ⟨e', he', hte'⟩
  rw [← hes] at hsrc
  have hsa : loopPath γ '' Icc ε (3 * ε) ⊆ e.source :=
    (image_mono (Icc_subset_Icc (by linarith) le_rfl)).trans hsrc
  have hsb : loopPath γ '' Icc (1 - 3 * ε) (1 - ε) ⊆ e.source := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := loopPath_sub_intCast γ t 1
    rw [Int.cast_one] at h1
    rw [← h1]
    exact hsrc (mem_image_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact exists_collar_circle_of_strip hγ hW hγW hε hε6 hsrc (h𝒜.flat e he)
    (h𝒜.direction e he ε (3 * ε) le_rfl (by linarith) (by linarith) hsa)
    fun W' hW' hγW' κ hκ => exists_strip_of_isAdmissible (by linarith) (by linarith)
      (by linarith) hp.continuousOn hinj hK h𝒜 hcov he he hsa hsb hW' hγW' hκ

end Oriented

end MarkedSurface
