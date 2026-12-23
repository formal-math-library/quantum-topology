/-
A ribbon diagram cut along tails stays at a distance from the right face of the cube.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutFigure
import Canon.Lemmas.RibbonGraph.Tail.Small

/-!
# A cut diagram stays away from the right face of the cube

The points of a ribbon diagram and of the bands of a system of tails form a compact set whose
second coordinates are less than `1`. So they lie on the side `y < c` of a plane with `c < 1`,
and for small splicing widths so do the spliced curves of the legs, hence the diagram cut along
the tails. This leaves room on the right for vertical ribbons beside the cut diagram.

* `RibbonGraphB.Diagram.Tail.chart_side_lt`: the bands lie on the left of the right face.
* `RibbonGraphB.Diagram.TailSystem.exists_side_lt`: the plane `y = c`.
* `RibbonGraphB.Diagram.TailSystem.exists_eventually_snd_lt`: the same plane, with the ends of
  the diagram and the points of its figure.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The square of the coupon and the band of a tail lie on the left of the right face of the
cube. -/
theorem chart_side_lt {q : ℝ × ℝ} (hq : q ∈ T.region) : (T.chart q).2.1 < 1 := by
  rcases hq with hq | hq
  · rw [T.chart_eq_plaque hq]
    exact (D.plaque_mem_openCube c q hq).1.2.2
  · rcases hq.2.1.eq_or_lt with h | h
    · rw [T.chart_foot q (by rw [← h]; linarith [T.margin_pos])]
      have := hq.1.2
      have := T.foot_lt
      show T.shift + q.1 < 1
      linarith
    · exact (T.chart_mem_openCube q hq h).1.2.2

/-- The image of the square of the coupon and of the rectangle of the band is compact. -/
theorem isCompact_image_region : IsCompact (T.chart '' T.region) :=
  ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).image
    T.chart_contDiff.continuous

end Tail

namespace TailSystem

/-- **A cut diagram stays away from the right face of the cube.** For a system of tails of a
diagram there is a plane `y = c` with `0 < c < 1` such that the points of the diagram and of the
bands lie on the side `y < c`, and for small splicing widths so do the spliced curves of the
legs. -/
theorem exists_side_lt (τ : D.TailSystem) :
    ∃ c, 0 < c ∧ c < 1 ∧ (∀ p ∈ D.support, p.2.1 < c) ∧
      (∀ c', ∀ q ∈ (τ c').region, ((τ c').chart q).2.1 < c) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, ∀ z ∈ τ.spliceFigure δ ℓ, z.1.2.1 < c := by
  have hK : IsCompact (D.support ∪ ⋃ c', (τ c').chart '' (τ c').region) :=
    D.isCompact_support.union (isCompact_iUnion fun c' => (τ c').isCompact_image_region)
  have hlt : ∀ p ∈ D.support ∪ ⋃ c', (τ c').chart '' (τ c').region, p.2.1 < 1 := by
    rintro p (hp | hp)
    · exact (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.2
    · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 hp
      exact (τ c').chart_side_lt hq
  obtain ⟨m, hm1, hm⟩ : ∃ m < 1, ∀ p ∈ D.support ∪ ⋃ c', (τ c').chart '' (τ c').region,
      p.2.1 ≤ m := by
    rcases (D.support ∪ ⋃ c', (τ c').chart '' (τ c').region).eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, zero_lt_one, fun p hp => by rw [h0] at hp; exact absurd hp (notMem_empty _)⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne
        (continuous_fst.comp continuous_snd).continuousOn
      exact ⟨p₀.2.1, hlt p₀ hp₀, fun p hp => hmax hp⟩
  have hm' : max m 0 < 1 := max_lt hm1 zero_lt_one
  have hε : 0 < (1 - max m 0) / 2 := by linarith
  refine ⟨(1 + max m 0) / 2, by linarith [le_max_right m 0], by linarith,
    fun p hp => ?_, fun c' q hq => ?_, ?_⟩
  · linarith [hm p (Or.inl hp), le_max_left m 0]
  · linarith [hm _ (Or.inr (mem_iUnion.2 ⟨c', q, hq, rfl⟩)), le_max_left m 0]
  · refine (eventually_all.2 fun ℓ => ?_)
    filter_upwards [τ.eventually_dist_splice_lt ℓ hε, self_mem_nhdsWithin] with δ hδ hδ0 z hz
    obtain ⟨t, ht, hzt⟩ := exists_of_mem_spliceFigure hz
    rw [hzt]
    rcases le_or_gt t (2 * δ) with h2 | h2
    · have h1 := hδ τ t ⟨ht.1.le, h2⟩
      have h3 : |(τ.splice δ ℓ t).2.1 - (D.legPath ℓ 0).2.1| ≤
          dist (τ.splice δ ℓ t) (D.legPath ℓ 0) := by
        rw [← Real.dist_eq]
        exact (le_max_left _ _).trans (le_max_right _ _)
      have h4 : (D.legPath ℓ 0).2.1 ≤ m := by
        rw [D.legPath_zero, D.strand_legEnd]
        exact hm _ (Or.inl (D.plaque_mem_support _ (D.legBase_mem_unitSquare ℓ)))
      linarith [(abs_lt.1 (h3.trans_lt h1)).2, le_max_left m 0]
    · rw [τ.splice_of_ge (mem_Ioi.1 hδ0) ℓ h2.le, cont]
      have := hm _ (Or.inr (mem_iUnion.2 ⟨ℓ.coupon, _,
        τ.legCurve_mul_mem_region ℓ ⟨ht.1.le, ht.2⟩, rfl⟩))
      linarith [le_max_left m 0]

/-- **A cut diagram stays away from the right face of the cube, with its ends and its figure.**
For a system of tails of a diagram there is a plane `y = b` with `0 < b < 1` such that the
points of the bottom and of the top, the points of the figure and the bands lie on the side
`y < b`, and for small splicing widths so do the spliced curves of the legs. -/
theorem exists_eventually_snd_lt (τ : D.TailSystem) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ (∀ a ∈ A.pts, a.1.2 < b) ∧ (∀ a ∈ B.pts, a.1.2 < b) ∧
      (∀ z ∈ D.figure.1, z.1.2.1 < b) ∧
      (∀ c, ∀ q ∈ (τ c).region, ((τ c).chart q).2.1 < b) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, ∀ z ∈ τ.spliceFigure δ ℓ, z.1.2.1 < b := by
  obtain ⟨b, hb0, hb1, hD, hband, hsplice⟩ := τ.exists_side_lt
  exact ⟨b, hb0, hb1, fun a ha => hD _ (D.pt_mem_support false ha),
    fun a ha => hD _ (D.pt_mem_support true ha),
    fun z hz => hD _ (D.fst_mem_support_of_mem_figure hz), hband, hsplice⟩

end TailSystem

end Diagram

end RibbonGraphB

end
