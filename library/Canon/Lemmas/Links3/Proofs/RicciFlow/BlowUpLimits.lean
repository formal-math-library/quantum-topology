import Canon.Lemmas.Links3.Proofs.RicciFlow.KappaSolution
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.PointedLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound

/-!
# Limits of blow-ups of kappa solutions

The statement `Riemannian.KappaSolutions.HasBlowUpLimits` of the proofs, that pointed `κ`-solutions
of bounded curvature on larger and larger balls have a limit, is put in the official notions.

## Main results

* `Published3.Links.KappaSolution.hasBlowUpLimits_iff`
-/

open Bundle Filter
open scoped Manifold ContDiff

universe u

namespace Published3.Links.KappaSolution

open _root_.Riemannian (ball)
open Published3.Riemannian (scalarCurvatureAt IsPointedLimit)

variable {n : ℕ} {κ : ℝ}

/-- **Limits of blow-ups.**  Up to dimension three the statement of the proofs is that of the
official notions: pointed `κ`-solutions with scalar curvature one at the base points, and at most
four on balls of radii tending to infinity, at the time zero have a subsequence whose slices at the
time zero converge to that of a `κ`-solution. -/
theorem hasBlowUpLimits_iff (hn : n ≤ 3) :
    _root_.Riemannian.KappaSolutions.HasBlowUpLimits.{u} n κ ↔
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
      [∀ i, ConnectedSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold (𝓡 n) ∞ (M i)]
      (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M i => TangentSpace (𝓡 n) x)) (x : ∀ i, M i) (A : ℕ → ℝ),
      Tendsto A atTop atTop → (∀ i, RicciFlow.IsKappaSolution κ (g i)) →
      (∀ i, scalarCurvatureAt (g i 0) (x i) = 1) →
      (∀ i, ∀ y ∈ ball (g i 0) (x i) (A i), scalarCurvatureAt (g i 0) y ≤ 4) →
      ∃ (φ : ℕ → ℕ) (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H)
        (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : H => TangentSpace (𝓡 n) x)) (p : H),
        StrictMono φ ∧ RicciFlow.IsKappaSolution κ h ∧
          IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (h 0) p := by
  constructor
  · intro hlim M _ _ _ _ _ g x A hA hg h1 h4
    let _ : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    have : ∀ i, BorelSpace (M i) := fun i => ⟨rfl⟩
    obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hh, -, hF⟩ := hlim M g x A hA
      (fun i => (isKappaSolution_iff hn).2 (hg i))
      (fun i => (scal_eq_scalarCurvatureAt _ _).trans (h1 i))
      fun i y hy => (scal_eq_scalarCurvatureAt _ _).trans_le (h4 i y hy)
    exact ⟨φ, H, inferInstance, inferInstance, inferInstance, inferInstance, h, p, hφ,
      (isKappaSolution_iff hn).1 hh, inferInstance, hh.isComplete 0 le_rfl, F,
      Riemannian.isPointedConvergence_of_isPointedLimit hF⟩
  · intro hlim M _ _ _ _ _ _ _ g x A hA hg h1 h4
    obtain ⟨φ, H, _, _, _, _, h, p, hφ, hh, _, hc, F, hF⟩ := hlim M g x A hA
      (fun i => (isKappaSolution_iff hn).1 (hg i))
      (fun i => (scal_eq_scalarCurvatureAt _ _).symm.trans (h1 i))
      fun i y hy => (scal_eq_scalarCurvatureAt _ _).symm.trans_le (h4 i y hy)
    obtain ⟨m, hm, hd⟩ := _root_.Riemannian.exists_metricSpace (h 0)
    let _ : MetricSpace H := m.replaceTopology hm.symm
    let _ : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    exact ⟨φ, H, inferInstance, inferInstance, _root_.Riemannian.properSpace_of_isComplete _ hc hd,
      inferInstance, inferInstance, inferInstance, inferInstance, h, p, F, hφ,
      (isKappaSolution_iff hn).2 hh, hd, hF.isPointedLimit hc⟩

end Published3.Links.KappaSolution
