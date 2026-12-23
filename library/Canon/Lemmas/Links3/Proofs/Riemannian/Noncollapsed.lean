import Canon.Lemmas.Riemannian.Surgery.StandardSolution.AllTimes
import Canon.Published3.RicciFlow.Noncollapsed

/-!
# Noncollapsed standard solutions

A standard solution is recorded as a family `G` of metric tensors on Euclidean three-space. It is
noncollapsed in the sense of the proofs exactly when each of its slices is a noncollapsed metric in
the official sense.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Published3.Links

open RicciFlow

/-- The volume of a set does not depend on how the Borel sets are given. -/
private theorem volumeMeasure_apply_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {m m' : MeasurableSpace M}
    (h : @BorelSpace M _ m) (h' : @BorelSpace M _ m')
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (s : Set M) :
    (letI := m; Riemannian.volumeMeasure g s) = letI := m'; Riemannian.volumeMeasure g s := by
  obtain rfl : m = m' := h.measurable_eq.trans h'.measurable_eq.symm
  rfl

/-- **Noncollapsing.** A family `G` of metric tensors on Euclidean three-space satisfies
`IsNoncollapsedBelow κ ρ G T` exactly when for every time `t` with `0 ≤ t < T` the metric with the
tensor `G t` is `κ`-noncollapsed on the scale `ρ` in the official sense. -/
theorem isNoncollapsedBelow_iff {κ ρ T : ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} :
    Riemannian.IsStandardSolution.IsNoncollapsedBelow κ ρ G T ↔
      ∀ t ∈ Ico 0 T, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
        (∀ x, g.inner x = G t x) → IsNoncollapsed g κ ρ := by
  refine forall₄_congr fun t _ g _ => forall₄_congr fun x r _ _ => forall_congr' fun _ => ?_
  exact iff_of_eq (congrArg (ENNReal.ofReal (κ * r ^ 3) ≤ ·)
    (volumeMeasure_apply_eq inferInstance (@BorelSpace.mk _ _ (borel _) rfl) g _))

end Published3.Links
