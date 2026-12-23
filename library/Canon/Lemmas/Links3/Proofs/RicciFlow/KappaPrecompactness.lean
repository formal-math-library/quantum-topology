/-
Compactness of kappa solutions in the proofs and in the literature.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.KappaSolution
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.PointedLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Compactness of kappa solutions

The proofs state Perelman's compactness theorem for three-dimensional `κ`-solutions with limits that
are metric spaces in the distance of their metric at the time zero.  With the official `κ`-solutions
and the official smooth limits of pointed Riemannian manifolds the theorem is the same.

## Main results

* `Published3.Links.KappaPrecompactness.exists_isPointedLimit_iff`: the limits in the two senses.
* `Published3.Links.KappaPrecompactness.hasPrecompactness_iff`: the compactness theorem.
-/

open Bundle Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace Published3.Links.KappaPrecompactness

open _root_.Riemannian (KappaSolutions.IsKappaSolution KappaSolutions.HasPrecompactness)

/-- Up to dimension three, pointed Riemannian manifolds have the slice of a `κ`-solution at the time
zero as their limit in the sense of the proofs exactly when they have such a limit in the official
sense. -/
theorem exists_isPointedLimit_iff {n : ℕ} (hn : n ≤ 3) {κ : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M i => TangentSpace (𝓡 n) x)} {x : ∀ i, M i} :
    (∃ (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)) (p : H) (F : ∀ i, H → M i),
      KappaSolutions.IsKappaSolution κ h ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b)) ∧
      _root_.Riemannian.IsPointedLimit atTop g x (h 0) p F) ↔
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)) (p : H),
      RicciFlow.IsKappaSolution κ h ∧ Riemannian.IsPointedLimit atTop g x (h 0) p := by
  constructor
  · rintro ⟨H, _, _, _, _, _, _, _, h, p, F, hk, -, hF⟩
    exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, h, p,
      (KappaSolution.isKappaSolution_iff hn).1 hk, inferInstance, hk.isComplete 0 le_rfl, F,
      Riemannian.isPointedConvergence_of_isPointedLimit hF⟩
  · rintro ⟨H, _, _, _, _, h, p, hk, _, hc, F, hF⟩
    obtain ⟨m, hm, hd⟩ := _root_.Riemannian.exists_metricSpace (h 0)
    let _ : MetricSpace H := m.replaceTopology hm.symm
    let _ : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    exact ⟨H, inferInstance, inferInstance, _root_.Riemannian.properSpace_of_isComplete (h 0) hc hd,
      inferInstance, inferInstance, inferInstance, inferInstance, h, p, F,
      (KappaSolution.isKappaSolution_iff hn).2 hk, hd, hF.isPointedLimit hc⟩

/-- **Compactness of `κ`-solutions.** The compactness of the pointed oriented three-dimensional
`κ`-solutions with scalar curvature one at the base points, as the proofs state it, is the same
statement about the official `κ`-solutions and the official limits of pointed manifolds. -/
theorem hasPrecompactness_iff {κ : ℝ} : KappaSolutions.HasPrecompactness.{u} κ ↔
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
      [∀ i, ConnectedSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M i => TangentSpace (𝓡 3) x)) (x : ∀ i, M i),
      (∀ i, RicciFlow.IsKappaSolution κ (g i)) → (∀ i, Manifold.IsOrientableB (𝓡 3) (M i)) →
      (∀ i, Riemannian.scalarCurvatureAt (g i 0) (x i) = 1) →
      ∃ (φ : ℕ → ℕ) (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
        (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : H => TangentSpace (𝓡 3) x)) (p : H),
        StrictMono φ ∧ RicciFlow.IsKappaSolution κ h ∧
          Riemannian.IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (h 0) p := by
  constructor
  · intro hP M _ _ _ _ _ g x hk ho hs
    let _ (i) : MeasurableSpace (M i) := borel (M i)
    have : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hh, hd, hF⟩ := hP M g x
      (fun i => (KappaSolution.isKappaSolution_iff le_rfl).2 (hk i)) ho
      fun i => (scal_eq_scalarCurvatureAt _ _).trans (hs i)
    obtain ⟨H, t1, t2, t3, t4, h, p, hh, hp⟩ := (exists_isPointedLimit_iff le_rfl).1
      ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, h, p, F, hh, hd, hF⟩
    exact ⟨φ, H, t1, t2, t3, t4, h, p, hφ, hh, hp⟩
  · intro hP M _ _ _ _ _ _ _ g x hk ho hs
    obtain ⟨φ, H, t1, t2, t3, t4, h, p, hφ, hh, hp⟩ := hP M g x
      (fun i => (KappaSolution.isKappaSolution_iff le_rfl).1 (hk i)) ho
      fun i => (scal_eq_scalarCurvatureAt _ _).symm.trans (hs i)
    obtain ⟨H, t1, t2, t3, t4, t5, t6, t7, h, p, F, hh, hd, hF⟩ :=
      (exists_isPointedLimit_iff le_rfl).2 ⟨H, t1, t2, t3, t4, h, p, hh, hp⟩
    exact ⟨φ, H, t1, t2, t3, t4, t5, t6, t7, h, p, F, hφ, hh, hd, hF⟩

end Published3.Links.KappaPrecompactness
