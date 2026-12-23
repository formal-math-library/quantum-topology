/-
The trace of a base form of a rest at the diagonal of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReference
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalBand

/-!
# The trace of a base form

Let a rest pulled back to feet, heights and width have a trace at a pair of equal feet where a
height exceeds the width, and let its differential be a squashed reading there.  If the joining
form is small of exponent one wherever the loop is, the base form has the same trace in all
windows.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasDiagonalTrace_base`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [CompactSpace S] [T2Space S] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ δ' : ℝ}
  (hC : IsSeamCollar (k := k) seam V B p t δ)
  {R : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}

include hC in
/-- **The base form has the trace of the rest** in all windows at a pair of equal feet. -/
theorem IsSeamCollar.exists_hasDiagonalTrace_base (hR : IsSeamRegular seam t R R')
    (hΘ : IsSmoothFormOn (cornerModel k) {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) R'))
    (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
      Manifold.extDeriv (cornerModel k) (Manifold.pullback _ _ (collarPoint B) R') z = 0)
    {s : S} {x : EuclideanSpace ℝ (Fin k)}
    {A : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} (hA : A ∈ 𝓝 (x, x))
    (hAc : IsCompact A)
    (hAt : A ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target) {r : ℝ} (hr : 0 < r)
    (hread : HasSquashedReading A r
      (chartReading s s (Manifold.pullback _ _ (collarPoint B) R')))
    {O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} (hO : O ∈ 𝓝 (x, x))
    {τ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (htrace : HasPairTrace O sideHeights τ
      (chartReading s s (Manifold.pullback _ _ (collarPoint B) R)))
    (hδ' : δ' ∈ Ioc 0 δ)
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hJ : IsLoopCorrection δ' (Manifold.pullback _ _ (collarPoint B) R -
      referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')) J)
    (hJs : ∀ O ∈ 𝓝 (x, x), O ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s).target →
      IsDiagonalSmall O wrongHeights 1 (chartReading s s
        (loopIntegral (Manifold.pullback _ _ (collarPoint B) R -
          referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
            (Manifold.pullback _ _ (collarPoint B) R')))) →
      ∃ O' ∈ 𝓝 (x, x), IsDiagonalSmall O' wrongHeights 1 (chartReading s s J)) :
    ∃ O' ∈ 𝓝 (x, x),
      HasPairTrace O' sideHeights τ (chartReading s s (Manifold.pullback _ _ (collarPoint B) R)) ∧
      HasDiagonalTrace O' univ τ (chartReading s s (cornerExtension δ
        (Manifold.pullback _ _ (collarPoint B) R) (Manifold.pullback _ _ (collarPoint B) R')
        J)) := by
  obtain ⟨hs, hd⟩ := hC.isSmoothFormOn_pullback_collarPoint hR
  have hclosed := isClosedOffCorner_sub_referencePrimitive hs hd hΘ hdΘ
  have hY : IsDiagonalStable A univ (chartReading s s (referencePrimitive δ
      (Manifold.pullback _ _ (collarPoint B) R) (Manifold.pullback _ _ (collarPoint B) R'))) :=
    (hC.isTameStable_referencePrimitive hAc hAt hΘ hread hr).isDiagonalStable
  have hmono : (O ∩ A) ∈ 𝓝 (x, x) := inter_mem hO hA
  have hst : IsDiagonalStable (O ∩ A) sideHeights (chartReading s s
      (Manifold.pullback _ _ (collarPoint B) R - referencePrimitive δ
        (Manifold.pullback _ _ (collarPoint B) R) (Manifold.pullback _ _ (collarPoint B) R'))) := by
    rw [chartReading_sub]
    exact ((htrace.hasDiagonalTrace.isDiagonalStable).mono inter_subset_left Subset.rfl).sub
      (hY.mono inter_subset_right (subset_univ _))
  obtain ⟨O', hO', hJsmall⟩ := hJs _ hmono (inter_subset_right.trans hAt)
    (isDiagonalSmall_loopIntegral hclosed hC.pos (inter_subset_right.trans hAt) hst)
  refine ⟨O' ∩ (O ∩ A), inter_mem hO' hmono, ?_, ?_⟩
  · intro C ε hε
    obtain ⟨r', hr', hb⟩ := htrace C ε hε
    exact ⟨r', hr', fun v hv => hb v hv.2.1⟩
  · exact hasDiagonalTrace_cornerExtension hclosed hδ' hJ
      (inter_subset_right.trans (inter_subset_right.trans hAt))
      (htrace.hasDiagonalTrace.mono (inter_subset_right.trans inter_subset_left) Subset.rfl)
      (hY.mono (inter_subset_right.trans inter_subset_right) Subset.rfl)
      (hJsmall.mono inter_subset_left Subset.rfl)

end QuantisationTheory.BVBFV.SeamRegularisation

end
