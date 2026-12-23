/-
Diagrams after a change of field and height on one side of the surface.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Slides.DiagramSystems

/-!
# A diagram with one side changed

The field and height of a balanced diagram are changed below its surface only, so that the points
that descend to the lower zeros form a given complete system transverse to the upper circles.
This gives a balanced diagram with the same surface, the new lower circles and the old upper
ones.

## Main results

* `Sutured.BalancedDiagram.exists_lowerChanged`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
  {a b : Fin d → M}

/-- The height does not fall along an integral curve on a convex set of times. -/
theorem IsGradientLike.monotoneOn_curve (hgl : IsGradientLike γ w f a b) {I : Set ℝ}
    (hI : Convex ℝ I) {c : ℝ → M} (hc : IsMIntegralCurveOn c w I) :
    MonotoneOn (fun t => f (c t)) I := by
  have hat : ∀ t ∈ interior I, IsMIntegralCurveAt c w t := fun t ht =>
    hc.isMIntegralCurveAt (mem_interior_iff_mem_nhds.1 ht)
  refine monotoneOn_of_hasDerivWithinAt_nonneg hI
    (hgl.2.1.continuous.comp_continuousOn hc.continuousOn) (f' := fun t =>
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t)))) (fun t ht => ?_)
    fun t ht => hgl.mfderiv_nonneg_of_curve (hat t ht)
  exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hgl.2.1 (c t)).mdifferentiableAt (by simp))
    (hat t ht).hasMFDerivAt).hasDerivWithinAt

namespace BalancedDiagram

variable (D : BalancedDiagram γ) {δ : Fin D.size → Circle → D.Surface}

/-- Every component of the complement of a complete system on the surface reaches the boundary. -/
theorem reaches_of_isCompleteSystem (hδ : Slides.IsCompleteSystem δ) {p : D.Surface}
    (hp : p ∉ Manifold3.circleSet δ) :
    (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet δ)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  by_contra hne
  set U := connectedComponentIn (Manifold3.circleSet δ)ᶜ p
  have hsub : closure (D.inclusion '' U) ⊆ range D.inclusion := by
    rw [D.range_inclusion]
    refine fun q hq => ⟨?_, closure_minimal ?_
      (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq⟩
    · rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hne ⟨q, hq, hb⟩
    · rintro _ ⟨x, -, rfl⟩
      exact (D.range_inclusion.subset (mem_range_self x)).2
  have hK : IsCompact (D.inclusion ⁻¹' closure (D.inclusion '' U)) :=
    D.isEmbedding.isInducing.isCompact_preimage' isClosed_closure.isCompact hsub
  exact hδ.reaches p hp (hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => subset_closure (mem_image_of_mem _ hx))
      (isClosed_closure.preimage D.isEmbedding.continuous)))

/-- **The lower side changed.**  If field and height are changed only below the surface and the
points that descend to the lower zeros become a complete system transverse to the upper circles,
they give a diagram with the same surface, this lower and the old upper family. -/
theorem exists_lowerChanged {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g' : M → ℝ}
    (hgl : IsGradientLike γ u g' D.lowerZero D.upperZero)
    (hside : ∀ q, D.height q < 0 ∧ g' q < 0 ∨ g' q = D.height q ∧ u q = D.field q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (has : ∀ i, |g' (D.lowerZero i)| ≤ s)
    (hδ : Slides.IsCompleteSystem δ)
    (hcr : HeegaardFloer.CurveFamily.Crosses δ D.upper)
    (hdesc : ∀ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v g' Ξ →
      (∀ q, |g' q| ≤ s → v q = u q) → ∀ i, D.inclusion '' range (δ i) =
        {q | q ∈ (𝓡∂ 3).interior M ∧ g' q = 0 ∧
          Tendsto (fun t => Ξ t q) atBot (𝓝 (D.lowerZero i))}) :
    ∃ (E : BalancedDiagram γ) (h : E.size = D.size), range E.inclusion = range D.inclusion ∧
      E.field = u ∧ E.height = g' ∧ (∀ i, E.lowerInM i = D.inclusion ∘ δ (Fin.cast h i)) ∧
      ∀ j, E.upperInM j = D.upperInM (Fin.cast h j) := by
  have hge : ∀ q, 0 ≤ g' q ∨ 0 ≤ D.height q → g' q = D.height q ∧ u q = D.field q := fun q hq => by
    rcases hside q with ⟨h1, h2⟩ | h
    · exact absurd hq (not_or.2 ⟨h2.not_ge, h1.not_ge⟩)
    · exact h
  have hzero : ∀ q, g' q = 0 ↔ D.height q = 0 := fun q =>
    ⟨fun h => (hge q (Or.inl h.ge)).1 ▸ h, fun h => (hge q (Or.inr h.ge)).1.trans h⟩
  obtain ⟨v, Ξ, h, hvu, -⟩ :=
    hgl.exists_heightFlow D.tori_eq_empty hs0 hs fun q => hgl.abs_lt_one_of_zero
  let E : BalancedDiagram γ :=
    { D with
      lower := δ
      field := u
      height := g'
      isGradientLike := hgl
      range_inclusion := D.range_inclusion.trans
        (Set.ext fun q => and_congr_right fun _ => (hzero q).symm)
      positive := fun z => by
        rw [(hge _ (Or.inr (D.range_inclusion.subset (mem_range_self z)).2.ge)).2]
        exact D.positive z
      lower_isSmoothEmbedding := hδ.isSmoothEmbedding
      range_lower := fun i => by
        have h1 := h.ascendingTrace_eq hs0 hvu (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) (has i)
        rw [hdesc v Ξ h hvu i, ← h1, D.range_inclusion]
        exact Set.ext fun q =>
          ⟨fun ⟨hq, h0, hc⟩ => ⟨⟨hq, (hzero q).1 h0⟩, hc⟩,
            fun ⟨⟨hq, h0⟩, hc⟩ => ⟨hq, (hzero q).2 h0, hc⟩⟩
      range_upper := fun j => by
        rw [D.range_upper j]
        ext q
        refine and_congr_right fun hq => exists_congr fun c => ?_
        have h0 : D.height q = 0 := (D.range_inclusion.subset hq).2
        constructor
        · rintro ⟨hc, rfl, hlim⟩
          refine ⟨fun t ht => ?_, rfl, hlim⟩
          have := D.isGradientLike.monotoneOn_curve (convex_Ici 0) hc self_mem_Ici ht ht
          rw [(hge _ (Or.inr (h0.ge.trans this))).2]
          exact hc t ht
        · rintro ⟨hc, rfl, hlim⟩
          refine ⟨fun t ht => ?_, rfl, hlim⟩
          have := hgl.monotoneOn_curve (convex_Ici 0) hc self_mem_Ici ht ht
          rw [← (hge _ (Or.inl (((hzero _).2 h0).ge.trans this))).2]
          exact hc t ht
      transverse := hcr
      lower_reaches := fun p hp => D.reaches_of_isCompleteSystem hδ hp }
  exact ⟨E, rfl, rfl, rfl, rfl, fun i => rfl, fun j => rfl⟩

end BalancedDiagram

end Sutured

end
