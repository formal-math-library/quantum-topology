/-
Closed-and-open parts of curve diagrams.
-/
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Closed-and-open parts of curve diagrams

A part of a curve diagram `K` that is closed and has closed complement in `K` is again a curve
diagram, and `K` has only finitely many such parts: `K` is locally connected in a uniform way,
because the local models (a line, two crossing lines, finitely many rays) are star-shaped about
the origin, and by compactness finitely many connected pieces cover `K`.

## Main results

* `MarkedSurface.IsCurveDiagram.of_isClosed_diff`: a closed-and-open part of a curve diagram is
  a curve diagram.
* `MarkedSurface.IsCurveDiagram.finite_setOf_isClosed_diff`: a curve diagram has finitely many
  closed-and-open parts.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### A closed-and-open part of a diagram is a diagram -/

/-- A closed part of a curve diagram whose complement in the diagram is closed is a
curve diagram. -/
theorem IsCurveDiagram.of_isClosed_diff {M K K' : Set S} (hK : IsCurveDiagram M K)
    (hsub : K' ⊆ K) (hK' : IsClosed K') (hdiff : IsClosed (K \ K')) : IsCurveDiagram M K' := by
  have heq : K ∩ (K \ K')ᶜ = K' := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h => h.2 h.1, fun h => ⟨hsub h, fun _ => h⟩⟩
  have h := hK.inter_of_isOpen hdiff.isOpen_compl
    (by rw [heq]; exact hK.isCompact.of_isClosed_subset hK' hsub)
  rwa [heq] at h

/-! ### There are finitely many closed-and-open parts -/

section finite

open Set

/-- If, in a chart `e` at `p`, the set `K` corresponds to `B` and `B ∩ V` is preconnected for an
open set `V` of the target around `e p`, then the part of `K` in a neighbourhood of `p` lies in
a preconnected part of `K`. -/
private theorem exists_isPreconnected_of_chart {T : Type*} [TopologicalSpace T] {K : Set S}
    {p : S} (e : OpenPartialHomeomorph S T) (hp : p ∈ e.source) {B V : Set T} (hV : IsOpen V)
    (hpV : e p ∈ V) (hVt : V ⊆ e.target) (himg : e '' (K ∩ e.source) = B ∩ e.target)
    (hconn : IsPreconnected (B ∩ V)) :
    ∃ O U : Set S, IsOpen O ∧ p ∈ O ∧ IsPreconnected U ∧ U ⊆ K ∧ K ∩ O ⊆ U := by
  refine ⟨e.source ∩ e ⁻¹' V, e.symm '' (B ∩ V), e.isOpen_inter_preimage hV, ⟨hp, hpV⟩,
    hconn.image _ (e.continuousOn_symm.mono (inter_subset_right.trans hVt)), ?_, ?_⟩
  · rintro _ ⟨z, ⟨hzB, hzV⟩, rfl⟩
    have hz : z ∈ e '' (K ∩ e.source) := by
      rw [himg]
      exact ⟨hzB, hVt hzV⟩
    obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := hz
    rw [e.left_inv hxs]
    exact hxK
  · rintro x ⟨hxK, hxs, hxV⟩
    have hx : e x ∈ B ∩ e.target := by
      rw [← himg]
      exact mem_image_of_mem e ⟨hxK, hxs⟩
    exact ⟨e x, ⟨hx.1, hxV⟩, e.left_inv hxs⟩

/-- Near a point where `K` is a star-shaped set in a planar chart, `K` lies in a preconnected
part of itself. -/
private theorem PlanarAt.exists_isPreconnected {K : Set S} {p : S} {A : Set ℂ}
    (h : PlanarAt K p A) (hA : StarConvex ℝ (0 : ℂ) A) (hpK : p ∈ K) :
    ∃ O U : Set S, IsOpen O ∧ p ∈ O ∧ IsPreconnected U ∧ U ⊆ K ∧ K ∩ O ⊆ U := by
  obtain ⟨e, hp, h0, himg⟩ := h
  have h0A : (0 : ℂ) ∈ A ∩ e.target := by
    rw [← himg, ← h0]
    exact mem_image_of_mem e ⟨hpK, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0A.2
  have hstar : StarConvex ℝ (0 : ℂ) (A ∩ Metric.ball 0 r) :=
    hA.inter ((convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr))
  have hconn : IsPreconnected (A ∩ Metric.ball (0 : ℂ) r) :=
    (hstar.isPathConnected (mem_inter h0A.1 (Metric.mem_ball_self hr))).isConnected.isPreconnected
  exact exists_isPreconnected_of_chart e hp Metric.isOpen_ball
    (by rw [h0]; exact Metric.mem_ball_self hr) hball himg hconn

/-- Near a point where `K` is a star-shaped set in a half-planar chart, `K` lies in a
preconnected part of itself. -/
private theorem HalfPlanarAt.exists_isPreconnected {K : Set S} {p : S} {A : Set ℂ}
    (h : HalfPlanarAt K p A) (hA : StarConvex ℝ (0 : ℂ) A) (hpK : p ∈ K) :
    ∃ O U : Set S, IsOpen O ∧ p ∈ O ∧ IsPreconnected U ∧ U ⊆ K ∧ K ∩ O ⊆ U := by
  obtain ⟨e, hp, h0, himg⟩ := h
  have h0A : e p ∈ (fun z : halfPlane => (z : ℂ)) ⁻¹' A ∩ e.target := by
    rw [← himg]
    exact mem_image_of_mem e ⟨hpK, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) h0A.2
  have hhalf : StarConvex ℝ (0 : ℂ) halfPlane := by
    intro z hz a b _ hb _
    have hz' : 0 ≤ z.im := hz
    show 0 ≤ (a • (0 : ℂ) + b • z).im
    simp only [smul_zero, zero_add, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg hb hz'
  have hstar : StarConvex ℝ (0 : ℂ) (A ∩ halfPlane ∩ Metric.ball 0 r) :=
    (hA.inter hhalf).inter ((convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr))
  have h0A' : (0 : ℂ) ∈ A := by
    have := h0A.1
    rwa [mem_preimage, h0] at this
  have h0half : (0 : ℂ) ∈ halfPlane := by
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  have hconn' : IsPreconnected (A ∩ halfPlane ∩ Metric.ball (0 : ℂ) r) :=
    (hstar.isPathConnected (mem_inter (mem_inter h0A' h0half)
      (Metric.mem_ball_self hr))).isConnected.isPreconnected
  have himage : (fun z : halfPlane => (z : ℂ)) ''
      ((fun z : halfPlane => (z : ℂ)) ⁻¹' A ∩ Metric.ball (e p) r) =
      A ∩ halfPlane ∩ Metric.ball (0 : ℂ) r := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwA, hwr⟩, rfl⟩
      refine ⟨⟨hwA, w.2⟩, ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, h0] at hwr
      exact hwr
    · rintro ⟨⟨hzA, hzh⟩, hzr⟩
      refine ⟨⟨z, hzh⟩, ⟨hzA, ?_⟩, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, h0]
      exact hzr
  have hconn : IsPreconnected ((fun z : halfPlane => (z : ℂ)) ⁻¹' A ∩ Metric.ball (e p) r) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact himage ▸ hconn'
  exact exists_isPreconnected_of_chart e hp Metric.isOpen_ball (Metric.mem_ball_self hr) hball
    himg hconn

/-- The line `im z = 0` is star-shaped about the origin. -/
private theorem starConvex_line : StarConvex ℝ (0 : ℂ) {z : ℂ | z.im = 0} := by
  intro z hz a b _ _ _
  have hz' : z.im = 0 := hz
  show (a • (0 : ℂ) + b • z).im = 0
  simp [hz']

/-- The union of the two axes is star-shaped about the origin. -/
private theorem starConvex_cross : StarConvex ℝ (0 : ℂ) cross := by
  intro z hz a b _ _ _
  have hz' : z.re = 0 ∨ z.im = 0 := hz
  show (a • (0 : ℂ) + b • z).re = 0 ∨ (a • (0 : ℂ) + b • z).im = 0
  rcases hz' with h | h
  · left
    simp [h]
  · right
    simp [h]

/-- A union of rays from the origin is star-shaped about the origin. -/
private theorem starConvex_star (dirs : Finset ℂ) : StarConvex ℝ (0 : ℂ) (star dirs) := by
  rintro z ⟨u, hu, t, ht, rfl⟩ a b _ hb _
  refine ⟨u, hu, b * t, mul_nonneg hb ht, ?_⟩
  simp only [smul_zero, zero_add, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Every point of a curve diagram has a neighbourhood in which the diagram lies in a
preconnected part of itself. -/
private theorem IsCurveDiagram.exists_isPreconnected {M K : Set S} (hK : IsCurveDiagram M K)
    {p : S} (hp : p ∈ K) :
    ∃ O U : Set S, IsOpen O ∧ p ∈ O ∧ IsPreconnected U ∧ U ⊆ K ∧ K ∩ O ⊆ U := by
  by_cases hpM : p ∈ M
  · obtain ⟨dirs, -, -, h | ⟨-, h⟩⟩ := hK.marked p hp hpM
    · exact h.exists_isPreconnected (starConvex_star dirs) hp
    · exact h.exists_isPreconnected (starConvex_star dirs) hp
  · rcases hK.unmarked p hp hpM with h | h
    · exact h.exists_isPreconnected starConvex_line hp
    · exact h.exists_isPreconnected starConvex_cross hp

/-- A curve diagram has only finitely many parts that are closed and have closed
complement in it. -/
theorem IsCurveDiagram.finite_setOf_isClosed_diff {M K : Set S} (hK : IsCurveDiagram M K) :
    {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)}.Finite := by
  classical
  have h1 : ∀ p ∈ K, ∃ O U : Set S, IsOpen O ∧ p ∈ O ∧ IsPreconnected U ∧ U ⊆ K ∧ K ∩ O ⊆ U :=
    fun p hp => hK.exists_isPreconnected hp
  choose! O U hO using h1
  obtain ⟨t, htK, hcover⟩ := hK.isCompact.elim_nhds_subcover O
    fun p hp => (hO p hp).1.mem_nhds (hO p hp).2.1
  refine (Set.Finite.image (fun F : Finset S => K ∩ ⋃ p ∈ F, O p)
    t.powerset.finite_toSet).subset ?_
  rintro A ⟨hAK, hAc, hAd⟩
  refine ⟨t.filter fun p => U p ⊆ A, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  · ext x
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hxK, q, ⟨hq, hqA⟩, hxq⟩
      exact hqA ((hO q (htK q hq)).2.2.2.2 ⟨hxK, hxq⟩)
    · intro hxA
      have hxK := hAK hxA
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hxK)
      have hqK := htK q hq
      have hxU : x ∈ U q := (hO q hqK).2.2.2.2 ⟨hxK, hxq⟩
      refine ⟨hxK, q, ⟨hq, ?_⟩, hxq⟩
      have hsub : U q ⊆ A ∪ K \ A := by
        rw [union_sdiff_cancel hAK]
        exact (hO q hqK).2.2.2.1
      have hdisj : U q ∩ (A ∩ (K \ A)) = ∅ := by
        rw [inter_sdiff_self, inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hO q hqK).2.2.1 A (K \ A) hAc hAd
        hsub hdisj with h | h
      · exact h
      · exact absurd hxA (h hxU).2

end finite

end MarkedSurface
