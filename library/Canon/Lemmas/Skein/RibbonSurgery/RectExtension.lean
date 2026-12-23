/-
Local extension of a map which is smooth on a closed rectangle beyond its long edges.
-/
import Canon.Lemmas.Skein.Wall.StripSlice
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local extension of a smooth rectangle

A map of the plane into a manifold which is smooth on a closed rectangle `[u, v] × [-1, 1]` is,
near a point of the rectangle off the two sides `u`, `v` whose image is an interior point of the
manifold, the restriction to the strip `|t| ≤ 1` of a map which is smooth on a neighbourhood of
the point.  The map is read in a chart at the image, cut off by a bump function, extended from
the rectangle to the plane by Seeley's theorem and carried back by the inverse chart.

* `Skein.RibbonSurgery.exists_extension_of_contMDiffOn_rect`: the local extension.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace RibbonSurgery

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- **Local extension of a rectangle.**  A map which is smooth on a closed rectangle
`[u, v] × [-1, 1]` agrees, near every point of the rectangle which is not on the sides `u`, `v`
and is sent to an interior point of the manifold, with a smooth map on the part of a
neighbourhood in the strip `|t| ≤ 1`. -/
theorem exists_extension_of_contMDiffOn_rect {f : ℝ × ℝ → M} {u v : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f (Icc u v ×ˢ Icc (-1) 1)) {x t : ℝ} (hx : x ∈ Ioo u v)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hint : J.IsInteriorPoint (f (x, t))) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ R' O ∧
      ∀ q ∈ O, |q.2| ≤ 1 → f q = R' q := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have huv : u < v := hx.1.trans hx.2
  set D : Set (ℝ × ℝ) := Icc u v ×ˢ Icc (-1) 1 with hD
  set χ := extChartAt J (f (x, t)) with hχ
  have hp₀ : ((x, t) : ℝ × ℝ) ∈ D := ⟨⟨hx.1.le, hx.2.le⟩, ht⟩
  have hsrc : f (x, t) ∈ χ.source := mem_extChartAt_source (I := J) (f (x, t))
  -- the map read in the chart is smooth on the part of the rectangle cut out by an open set
  obtain ⟨O₁, hO₁, hOeq, hg⟩ := KRel.exists_isOpen_contDiffOn_extChartAt_comp hf (f (x, t))
  have hp₀O : ((x, t) : ℝ × ℝ) ∈ D ∩ O₁ := hOeq ▸ ⟨hp₀, hsrc⟩
  have hU : IsOpen (O₁ ∩ {q : ℝ × ℝ | q.1 ∈ Ioo u v}) :=
    hO₁.inter (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU (x, t) ⟨hp₀O.2, hx⟩
  -- cut off near the point: a smooth map on the whole rectangle
  let ρ : ContDiffBump ((x, t) : ℝ × ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set g : ℝ × ℝ → E' := fun q => ρ q • χ (f q) with hgdef
  have hgs : ContDiffOn ℝ ∞ g D := by
    refine contDiffOn_of_locally_contDiffOn fun q _ => ?_
    by_cases hqb : q ∈ Metric.ball ((x, t) : ℝ × ℝ) δ
    · refine ⟨Metric.ball (x, t) δ, Metric.isOpen_ball, hqb, ?_⟩
      have h1 : ContDiffOn ℝ ∞ (fun q => χ (f q)) (D ∩ Metric.ball (x, t) δ) :=
        hg.mono fun y hy => ⟨hy.1, (hball hy.2).1⟩
      exact ρ.contDiff.contDiffOn.smul h1
    · refine ⟨(Metric.closedBall (x, t) (δ / 2))ᶜ, Metric.isClosed_closedBall.isOpen_compl,
        fun hq' => hqb (Metric.closedBall_subset_ball (by linarith) hq'), ?_⟩
      refine (contDiffOn_const (c := (0 : E'))).congr fun y hy => ?_
      have hy' : δ / 2 ≤ dist y (x, t) := by
        have := hy.2
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at this
        exact this.le
      have h0 : ρ y = 0 := ρ.zero_of_le_dist hy'
      simp only [hgdef, h0, zero_smul]
  -- Seeley's theorem on the rectangle, rescaled to `[0, 1] × [-1, 1]`
  have hA : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (u + (v - u) * q.1, q.2)) := by fun_prop
  have hg' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g (u + (v - u) * q.1, q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hgs.comp hA.contDiffOn fun q hq =>
      ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, hq.2⟩
  obtain ⟨G', hG', hG'g⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ hg'
  have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 - u) / (v - u), q.2)) := by fun_prop
  set G : ℝ × ℝ → E' := fun q => G' ((q.1 - u) / (v - u), q.2) with hGdef
  have hG : ContDiff ℝ ∞ G := hG'.comp hB
  have hGg : ∀ q ∈ D, G q = g q := fun q hq => by
    have h1 : ((q.1 - u) / (v - u), q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨div_nonneg (by linarith [hq.1.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hq.1.2])⟩, hq.2⟩
    have h2 : u + (v - u) * ((q.1 - u) / (v - u)) = q.1 := by
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 huv.ne')]
      ring
    have h3 := hG'g _ h1
    simp only [h2] at h3
    exact h3
  have hnear : ∀ q ∈ D, q ∈ Metric.closedBall ((x, t) : ℝ × ℝ) (δ / 4) → G q = χ (f q) :=
    fun q hq hqb => by
      rw [hGg q hq]
      have h1 : ρ q = 1 := ρ.one_of_mem_closedBall hqb
      simp only [hgdef, h1, one_smul]
  have hG0 : G (x, t) = χ (f (x, t)) :=
    hnear _ hp₀ (Metric.mem_closedBall_self (by positivity))
  -- back through the chart
  have hT : χ (f (x, t)) ∈ interior χ.target := J.isInteriorPoint_iff.1 hint
  refine ⟨G ⁻¹' interior χ.target ∩ Metric.ball (x, t) (δ / 4), ?_, fun q => χ.symm (G q),
    ?_, ?_⟩
  · refine Filter.inter_mem (hG.continuous.continuousAt.preimage_mem_nhds ?_)
      (Metric.ball_mem_nhds _ (by positivity))
    rw [hG0]
    exact isOpen_interior.mem_nhds hT
  · have h1 : ContMDiffOn 𝓘(ℝ, E') J ∞ χ.symm χ.target := contMDiffOn_extChartAt_symm _
    exact h1.comp hG.contMDiff.contMDiffOn fun q hq =>
      show G q ∈ χ.target from interior_subset hq.1
  · intro q hq hq2
    have hqb : q ∈ Metric.ball ((x, t) : ℝ × ℝ) δ :=
      Metric.ball_subset_ball (by linarith) hq.2
    have hqD : q ∈ D := ⟨⟨(hball hqb).2.1.le, (hball hqb).2.2.le⟩, abs_le.1 hq2⟩
    have hqs : q ∈ D ∩ f ⁻¹' χ.source := hOeq ▸ ⟨hqD, (hball hqb).1⟩
    show f q = χ.symm (G q)
    rw [hnear q hqD (Metric.ball_subset_closedBall hq.2), χ.left_inv hqs.2]

end RibbonSurgery

end Skein
