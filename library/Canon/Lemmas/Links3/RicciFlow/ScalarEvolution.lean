/-
The evolution of the scalar curvature under Ricci flow.
-/
import Canon.Lemmas.Links3.RicciFlow.IndexNotation
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars

/-!
# The evolution of the scalar curvature

Under Ricci flow the scalar curvature changes at the rate `∂R/∂t = ΔR + 2 |Ric|²`. If it is
positive, then at a point where it is smallest it grows at least at the rate `(2/n) R²`.

* `Published3.RicciFlow.hasDerivWithinAt_scalarCurvatureAt`: the evolution equation.
* `Published3.RicciFlow.exists_le_derivWithin_scalarCurvatureAt`: the growth of the minimum.
-/

open scoped Manifold ContDiff
open Bundle Riemannian.Coord

namespace Published3.RicciFlow

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {I : Set ℝ} {t : ℝ}

/-- The scalar curvature in index notation, as a function. -/
theorem scal_eq_scalarCurvatureAt' (t : ℝ) :
    _root_.Riemannian.Global.scal (g t) = Riemannian.scalarCurvatureAt (g t) :=
  funext (scal_eq_scalarCurvatureAt (g t))

/-- **The evolution of the scalar curvature** under Ricci flow: `∂R/∂t = ΔR + 2 |Ric|²`. -/
theorem hasDerivWithinAt_scalarCurvatureAt (hg : _root_.Riemannian.IsRicciFlowOn g I) (ht : t ∈ I)
    (x : M) : HasDerivWithinAt (fun s => Riemannian.scalarCurvatureAt (g s) x)
      (Riemannian.laplaceBeltrami (g t) (Riemannian.scalarCurvatureAt (g t)) x +
        2 * Riemannian.ricciNormSqAt (g t) x) I t := by
  have h := hg.hasDerivWithinAt_scal ht x
  rw [lap_eq_laplaceBeltrami _ (_root_.Riemannian.Global.contMDiff_scal (g t)),
    ricNormSq_eq_ricciNormSqAt] at h
  simpa only [scal_eq_scalarCurvatureAt'] using h

/-- The time derivative of the scalar curvature of a Ricci flow over a compact interval. -/
theorem derivWithin_scalarCurvatureAt {a b : ℝ}
    (hg : _root_.Riemannian.IsRicciFlowOn g (Set.Icc a b)) (ht : t ∈ Set.Icc a b) (x : M) :
    derivWithin (fun s => Riemannian.scalarCurvatureAt (g s) x) (Set.Icc a b) t =
      Riemannian.laplaceBeltrami (g t) (Riemannian.scalarCurvatureAt (g t)) x +
        2 * Riemannian.ricciNormSqAt (g t) x := by
  obtain ⟨c, hc, d, hd, hcd⟩ := hg.nontrivial.exists_lt
  exact (hasDerivWithinAt_scalarCurvatureAt hg ht x).derivWithin
    (uniqueDiffOn_Icc (hc.1.trans_lt (hcd.trans_le hd.2)) t ht)

/-- On a compact manifold there is a point at which the scalar curvature is smallest and grows at
least at the rate `(2/n) R²`. -/
theorem exists_le_derivWithin_scalarCurvatureAt [CompactSpace M] [Nonempty M] (hn : 0 < n) {a b : ℝ}
    (hg : _root_.Riemannian.IsRicciFlowOn g (Set.Icc a b)) (ht : t ∈ Set.Icc a b) : ∃ x : M,
    (∀ y, Riemannian.scalarCurvatureAt (g t) x ≤ Riemannian.scalarCurvatureAt (g t) y) ∧
    2 / n * Riemannian.scalarCurvatureAt (g t) x ^ 2 ≤
      derivWithin (fun s => Riemannian.scalarCurvatureAt (g s) x) (Set.Icc a b) t := by
  have hs := _root_.Riemannian.Global.contMDiff_scal (g t)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hs.continuous.continuousOn
  have hx' : ∀ y, _root_.Riemannian.Global.scal (g t) x ≤ _root_.Riemannian.Global.scal (g t) y :=
    fun y => hx (Set.mem_univ y)
  refine ⟨x, by simpa only [scal_eq_scalarCurvatureAt'] using hx', ?_⟩
  have h := _root_.Riemannian.IsRicciFlowOn.le_deriv_scal hn hx'
  rwa [lap_eq_laplaceBeltrami _ hs, ricNormSq_eq_ricciNormSqAt, scal_eq_scalarCurvatureAt',
    ← derivWithin_scalarCurvatureAt hg ht] at h

end Published3.RicciFlow
