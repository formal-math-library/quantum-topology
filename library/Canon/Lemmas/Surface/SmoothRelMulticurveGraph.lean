/-
The ends of a smooth relative multicurve are graphs over the inward coordinate.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Surface.SmoothRelMulticurveComponents
import Canon.Lemmas.SurfaceDiagram.SmoothArc

/-!
# The ends of a smooth relative multicurve as graphs

An arc of a smooth relative multicurve (`Surface.IsSmoothRelMulticurve`) is transverse to the
boundary of the surface at its two ends.  Read in the preferred chart at an end point, whose
first coordinate is the inward one, the arc is therefore a graph over the inward coordinate near
that point, and so is the whole multicurve, the other curves and arcs being away from the point.

## Main results

* `Surface.exists_contDiff_graph_of_transverse`: near a parameter at which it meets the boundary
  transversally, a smooth curve on a surface is, in the preferred chart at its point, contained
  in the graph of a smooth function of the inward coordinate.
* `Surface.IsSmoothRelMulticurve.exists_contDiff_graph_nhds`: near an end point, a smooth
  relative multicurve is contained, in the preferred chart at the point, in the graph of a smooth
  function of the inward coordinate.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **A transverse curve is a graph over the inward coordinate.**  Let `γ` be a curve on a
surface which is smooth on a segment, and `e` a parameter of the segment whose point `γ e` lies
on the boundary of the surface and at which the velocity of `γ` is not tangent to the boundary.
Then there is a smooth function `k` on the line such that, for the parameters `t` of the segment
near `e`, the second coordinate of `γ t` in the preferred chart at `γ e` is `k` of the first. -/
theorem exists_contDiff_graph_of_transverse {γ : ℝ → F} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc a b)) {e : ℝ} (he : e ∈ Icc a b) (hab : a < b)
    (hbd : (𝓡∂ 2).IsBoundaryPoint (γ e))
    (htr : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) e (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (γ e)) :
    ∃ (k : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ k ∧ 0 < ε ∧ ∀ t ∈ Icc a b, |t - e| < ε →
      (extChartAt (𝓡∂ 2) (γ e) (γ t)) 1 = k ((extChartAt (𝓡∂ 2) (γ e) (γ t)) 0) := by
  set c := chartAt (EuclideanHalfSpace 2) (γ e)
  set v : EuclideanSpace ℝ (Fin 2) :=
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc a b) e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hd : v 0 ≠ 0 := mt (Manifold.mem_boundaryTangentSpace_iff hbd v).2 htr
  -- a closed segment of parameters around `e` whose points lie in the chart
  have hnhds : γ ⁻¹' c.source ∈ 𝓝[Icc a b] e :=
    (hγ.continuousOn e he).preimage_mem_nhdsWithin
      (c.open_source.mem_nhds (mem_chart_source _ (γ e)))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set a' : ℝ := max a (e - ε₀ / 2)
  set b' : ℝ := min b (e + ε₀ / 2)
  have ha'e : a' ≤ e := max_le he.1 (by linarith)
  have heb' : e ≤ b' := le_min he.2 (by linarith)
  have ha'b' : a' < b' := by
    rcases lt_or_eq_of_le he.1 with h | h
    · exact lt_of_lt_of_le (max_lt h (by linarith)) heb'
    · exact lt_of_le_of_lt ha'e (lt_min (h ▸ hab) (by linarith))
  have hJ : Icc a' b' ⊆ Icc a b ∩ γ ⁻¹' c.source := by
    intro t ht
    have h1 : t ∈ Icc a b :=
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    refine ⟨h1, hball ⟨?_, h1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right a (e - ε₀ / 2)).trans ht.1]
    · linarith [ht.2.trans (min_le_right b (e + ε₀ / 2))]
  have hmem : ∀ t ∈ Icc a b, |t - e| < ε₀ / 2 → t ∈ Icc a' b' := by
    intro t ht hte
    rw [abs_lt] at hte
    exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  -- the coordinates of the curve in the chart, extended to smooth functions on the line
  have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt (𝓡∂ 2) (γ e))
      c.source := contMDiffOn_extChartAt
  have h2 : ContDiffOn ℝ ∞ (extChartAt (𝓡∂ 2) (γ e) ∘ γ) (Icc a' b') :=
    ((h1.comp (hγ.mono inter_subset_left) fun x hx => hx.2).contDiffOn).mono hJ
  have hcoord : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun τ => (extChartAt (𝓡∂ 2) (γ e) (γ τ)) i) (Icc a' b') := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn h2
  obtain ⟨g₀, hg₀, hg₀f⟩ := KRel.exists_contDiff_extension_Icc ha'b' (hcoord 0)
  obtain ⟨g₁, hg₁, hg₁f⟩ := KRel.exists_contDiff_extension_Icc ha'b' (hcoord 1)
  -- the derivative of the first coordinate at `e`
  have hdg : deriv g₀ e = v 0 := by
    have h3 : HasDerivWithinAt (fun τ => (extChartAt (𝓡∂ 2) (γ e) (γ τ)) 0) (v 0) (Icc a b) e :=
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt e
        (hasDerivWithinAt_extChartAt_comp ((hγ e he).mdifferentiableWithinAt (by simp)))
    have h4 : HasDerivWithinAt g₀ (v 0) (Icc a' b') e :=
      (h3.mono fun t ht => (hJ ht).1).congr (fun t ht => hg₀f t ht) (hg₀f e ⟨ha'e, heb'⟩)
    have h5 : HasDerivWithinAt g₀ (deriv g₀ e) (Icc a' b') e :=
      ((hg₀.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
    exact (uniqueDiffOn_Icc ha'b' e ⟨ha'e, heb'⟩).eq_deriv _ h5 h4
  -- the parameter as a smooth function of the first coordinate
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₀ q.2 - q.1 :=
    (hg₀.comp contDiff_snd).sub contDiff_fst
  obtain ⟨ψ, ε, δ, hε, hδ, hδle, hψ, -, hsol⟩ :=
    ParametricMorse.exists_contDiff_implicit hΦ (p₀ := g₀ e) (y₀ := e) (sub_self _)
      (by
        have h6 : (fun y : ℝ => g₀ y - g₀ e) = fun y => g₀ y + -g₀ e := by
          funext y
          ring
        simp only [h6, deriv_add_const]
        rw [hdg]
        exact hd)
      (half_pos hε₀)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 hg₀.continuous.continuousAt ε hε
  refine ⟨fun x => g₁ (ψ x), min δ η, hg₁.comp hψ, lt_min hδ hη, fun t ht hte => ?_⟩
  have htδ : |t - e| < δ := hte.trans_le (min_le_left _ _)
  have htJ : t ∈ Icc a' b' := hmem t ht (htδ.trans_le hδle)
  have htψ : t = ψ (g₀ t) :=
    (hsol (g₀ t) (hcont (by rw [Real.dist_eq]; exact hte.trans_le (min_le_right _ _)))).2.2 t
      htδ (sub_self _)
  rw [← hg₀f t htJ, ← hg₁f t htJ]
  exact congrArg g₁ htψ

/-- **The ends of a smooth relative multicurve are graphs over the inward coordinate.**  Near an
end point `b` of a smooth relative multicurve `C`, the points of `C`, read in the preferred chart
at `b`, lie on the graph of a smooth function of the first coordinate, the inward one: the arc
ending at `b` is transverse to the boundary there, and the rest of `C` stays away from `b`. -/
theorem IsSmoothRelMulticurve.exists_contDiff_graph_nhds [T2Space F] {P C : Set F}
    (h : IsSmoothRelMulticurve P C) {b : F} (hb : b ∈ P) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
      ∀ᶠ y in 𝓝 b, y ∈ C → (extChartAt (𝓡∂ 2) b y) 1 = k ((extChartAt (𝓡∂ 2) b y) 0) := by
  have hbC : b ∈ C := h.subset hb
  have hbd : b ∈ (𝓡∂ 2).boundary F := h.subset_boundary hb
  obtain ⟨⟨U, hU, hbU, hUeq⟩, hK⟩ := h.connectedComponentIn hbC
  have hbK : b ∈ _root_.connectedComponentIn C b := mem_connectedComponentIn hbC
  rcases hK with ⟨hK1, -⟩ | ⟨γ, hγ, -, hinj, hbdry, htr, hKγ⟩
  · exact absurd hbd
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint b).1 (hK1.isInteriorPoint hbK))
  · rw [hKγ] at hbK hUeq
    obtain ⟨e, he, rfl⟩ := hbK
    obtain ⟨k, ε, hk, hε, hkε⟩ := exists_contDiff_graph_of_transverse hγ he zero_lt_one hbd
      (htr e (by simpa using (hbdry e he).1 hbd))
    obtain ⟨hcl, hnot⟩ := isClosed_image_diff_and_notMem hγ.continuousOn hinj he
      (Metric.isOpen_ball (x := e) (ε := ε)) (Metric.mem_ball_self hε)
    refine ⟨k, hk, ?_⟩
    filter_upwards [hU.mem_nhds hbU, hcl.isOpen_compl.mem_nhds hnot] with y hyU hy hyC
    have hyK : y ∈ γ '' Icc 0 1 ∩ U := hUeq ▸ (⟨hyC, hyU⟩ : y ∈ C ∩ U)
    obtain ⟨t, ht, rfl⟩ := hyK.1
    have hte : t ∈ Metric.ball e ε := by
      by_contra hn
      exact hy ⟨t, ⟨ht, hn⟩, rfl⟩
    exact hkε t ht (by rwa [Metric.mem_ball, Real.dist_eq] at hte)

end Surface
