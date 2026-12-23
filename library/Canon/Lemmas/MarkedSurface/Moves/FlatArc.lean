/-
Arcs and circles of a surface are lines in planar charts at their inner points.
-/
import Canon.Lemmas.MarkedSurface.Moves.Straighten
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs and circles in a chart are locally flat

An arc of the plane is a line in a planar chart at each of its points other than the end points
(`MarkedSurface.planarAt_of_isArc`).  This file carries the statement to a space with planar
charts: an arc is a line in a planar chart at each of its inner points that lies in the domain
of some planar chart, and so is a simple closed curve at each of its points there.

## Main results

* `MarkedSurface.PlanarAt.of_image_chart`: a local shape of the picture of a set in a planar
  chart is a local shape of the set.
* `MarkedSurface.planarAt_of_isArc_of_mem_source`: an arc is a line in a planar chart at each
  of its inner points in the domain of a planar chart.
* `MarkedSurface.planarAt_range_circle_of_mem_source`: so is a simple closed curve.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- If the picture of `X` in a planar chart `E` is locally the set `A` at the picture of the
point `x`, then `X` is locally the set `A` at `x`: the chart `E` followed by the chart of the
picture. -/
theorem PlanarAt.of_image_chart (E : OpenPartialHomeomorph S ℂ) {X : Set S} {x : S} {A : Set ℂ}
    (hx : x ∈ E.source) (h : PlanarAt (E '' (X ∩ E.source)) (E x) A) : PlanarAt X x A := by
  obtain ⟨f, hxf, hx0, hf⟩ := h
  rw [image_inter_source_eq_iff] at hf
  refine ⟨E.trans f, ⟨hx, hxf⟩, hx0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro y ⟨hy, hyf⟩
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hf (E y) hyf]
  exact ⟨fun hyX => ⟨y, ⟨hyX, hy⟩, rfl⟩, fun ⟨y', hy', he⟩ => E.injOn hy'.2 hy he ▸ hy'.1⟩

/-- **Arcs are locally flat.**  An arc of a Hausdorff space is a line in a planar chart at each
of its points, other than the end points, that lies in the domain of a planar chart: a shorter
arc around the point lies in the domain of the chart, its picture is an arc of the plane, and
the rest of the arc is closed and misses the point. -/
theorem planarAt_of_isArc_of_mem_source [T2Space S] (E : OpenPartialHomeomorph S ℂ)
    {γ : Set S} {c d x : S} (hγ : Jordan.IsArc γ c d) (hx : x ∈ γ) (hxc : x ≠ c) (hxd : x ≠ d)
    (hxE : x ∈ E.source) : PlanarAt γ x {w | w.im = 0} := by
  obtain ⟨g, hg, hinj, rfl, rfl, rfl⟩ := hγ
  obtain ⟨t₀, ht₀, rfl⟩ := hx
  have h0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h => hxc (by rw [← h])
  have h1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hxd (by rw [h])
  -- a parameter interval around `t₀` that is mapped into the domain of the chart
  obtain ⟨ε, hε, hεE⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg t₀ ht₀).preimage_mem_nhdsWithin (E.open_source.mem_nhds hxE))
  obtain ⟨δ, hδ, hδε, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < t₀ ∧ δ < 1 - t₀ := by
    refine ⟨min (ε / 2) (min (t₀ / 2) ((1 - t₀) / 2)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsrc : g '' Icc (t₀ - δ) (t₀ + δ) ⊆ E.source := by
    rintro _ ⟨t, ht, rfl⟩
    refine hεE ⟨?_, hsub ht⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_lt hδε
  have hmem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  -- the shorter arc and its picture
  have hσ : Jordan.IsArc (g '' Icc (t₀ - δ) (t₀ + δ)) (g (t₀ - δ)) (g (t₀ + δ)) :=
    Jordan.IsArc.of_Icc (by linarith) (hg.mono hsub) (hinj.mono hsub)
  have hl : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_rfl, by linarith⟩
  have hr : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, le_rfl⟩
  have hflat : PlanarAt (E '' (g '' Icc (t₀ - δ) (t₀ + δ))) (E (g t₀)) {w | w.im = 0} :=
    planarAt_of_isArc (hσ.image (E.continuousOn.mono hsrc) (E.injOn.mono hsrc))
      (mem_image_of_mem E (mem_image_of_mem g hmem))
      (fun he => by
        have := hinj ht₀ (hsub hl) (E.injOn hxE (hsrc (mem_image_of_mem g hl)) he)
        linarith)
      (fun he => by
        have := hinj ht₀ (hsub hr) (E.injOn hxE (hsrc (mem_image_of_mem g hr)) he)
        linarith)
  have hσx : PlanarAt (g '' Icc (t₀ - δ) (t₀ + δ)) (g t₀) {w | w.im = 0} :=
    PlanarAt.of_image_chart E hxE (by rwa [inter_eq_left.2 hsrc])
  -- the rest of the arc is closed and misses the point
  have hrest : Icc 0 (t₀ - δ) ∪ Icc (t₀ + δ) 1 ⊆ Icc (0 : ℝ) 1 :=
    union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
  have hcl : IsClosed (g '' (Icc 0 (t₀ - δ) ∪ Icc (t₀ + δ) 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hg.mono hrest)).isClosed
  refine PlanarAt.of_inter_eq hσx hcl.isOpen_compl ?_ ?_
  · rintro ⟨s, hs, he⟩
    have := hinj (hrest hs) ht₀ he
    rcases hs with hs | hs <;> linarith [hs.1, hs.2]
  · ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      exact ⟨⟨s, hsub hs, rfl⟩, hy⟩
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      refine ⟨⟨s, ⟨?_, ?_⟩, rfl⟩, hy⟩
      · by_contra hlt
        exact hy ⟨s, Or.inl ⟨hs.1, (not_le.1 hlt).le⟩, rfl⟩
      · by_contra hlt
        exact hy ⟨s, Or.inr ⟨(not_le.1 hlt).le, hs.2⟩, rfl⟩

/-- **Circles are locally flat.**  A simple closed curve of a Hausdorff space is a line in a planar
chart at each of its points that lies in the domain of a planar chart: half of the curve is an arc
around the point, and the other half is closed and misses it. -/
theorem planarAt_range_circle_of_mem_source [T2Space S] (E : OpenPartialHomeomorph S ℂ)
    {f : Circle → S} (hf : Continuous f) (hi : Function.Injective f) {z : Circle}
    (hz : f z ∈ E.source) : PlanarAt (range f) (f z) {w | w.im = 0} := by
  have hpi := Real.pi_pos
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let g : ℝ → S := fun t => f (Circle.exp (θ + Real.pi * t))
  have hg : Continuous g := by fun_prop
  have hginj : ∀ {s t : ℝ}, |s - t| < 2 → g s = g t → s = t := by
    intro s t hst h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi h)
    have hm' : s - t = 2 * m := mul_left_cancel₀ hpi.ne' (by linarith)
    have h0 : m = 0 := Int.abs_lt_one_iff.1 (by
      rw [hm', abs_mul, abs_two] at hst
      exact_mod_cast (by linarith : |(m : ℝ)| < 1))
    rw [h0, Int.cast_zero, mul_zero] at hm'
    exact sub_eq_zero.1 hm'
  have h0 : f (Circle.exp θ) = g 0 := by simp [g]
  rw [h0] at hz ⊢
  have hflat := planarAt_of_isArc_of_mem_source E
    (Jordan.IsArc.of_Icc (show (-1 / 2 : ℝ) < 1 / 2 by norm_num) hg.continuousOn
      fun s hs t ht => hginj (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩))
    (mem_image_of_mem g (show (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) by constructor <;> norm_num))
    (fun e => absurd (hginj (by norm_num) e) (by norm_num))
    (fun e => absurd (hginj (by norm_num) e) (by norm_num)) hz
  refine hflat.of_inter_eq (U := (g '' Icc (1 / 2) (3 / 2))ᶜ)
    (isCompact_Icc.image hg).isClosed.isOpen_compl ?_ ?_
  · rintro ⟨t, ht, e⟩
    linarith [hginj (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) e, ht.1]
  · ext y
    refine ⟨fun ⟨⟨t, _, e⟩, hy⟩ => ⟨⟨_, e⟩, hy⟩, fun ⟨⟨w, e⟩, hy⟩ => ⟨?_, hy⟩⟩
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico two_pos ((φ - θ) / Real.pi) (-1 / 2)
    have hg' : g ((φ - θ) / Real.pi + n • 2) = y := by
      rw [← e]
      refine congrArg f (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
      field_simp
      simp
      ring
    rcases le_or_gt ((φ - θ) / Real.pi + n • 2) (1 / 2) with h | h
    · exact ⟨_, ⟨hn.1, h⟩, hg'⟩
    · exact absurd ⟨_, ⟨h.le, by linarith [hn.2]⟩, hg'⟩ hy

end MarkedSurface
