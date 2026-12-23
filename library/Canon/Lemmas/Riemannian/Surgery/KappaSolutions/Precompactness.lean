/-
The two inputs of the trichotomy for kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderQuotient

/-!
# Compactness and rigidity of kappa solutions

The structure of three-dimensional kappa solutions follows from two properties.

* `Riemannian.KappaSolutions.HasPrecompactness`: pointed solutions with scalar curvature one at the
  base points have convergent subsequences.
* `Riemannian.KappaSolutions.HasCylinderRigidity`: an orientable solution that is not of positive
  curvature is a round cylinder or its antipodal quotient.
* `Riemannian.KappaSolutions.HasPositiveSectionalCurvature`: the curvature condition in question.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian.KappaSolutions

/-- All sectional curvatures of `g` are positive, read at each point in its preferred chart. -/
def HasPositiveSectionalCurvature {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : Prop :=
  ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ ![u, v] →
    0 < sectionalCurvature (Global.chartG g x) (Global.chartPt x) u v

/-- Pointed oriented kappa solutions with scalar curvature one at the base points at the time zero
have a subsequence whose slices at the time zero converge to the slice of a kappa solution. -/
def HasPrecompactness (κ : ℝ) : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, ConnectedSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)]
    [∀ i, IsManifold (𝓡 3) ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x)) (x : ∀ i, M i),
    (∀ i, IsKappaSolution κ (g i)) → (∀ i, Manifold.IsOrientableB (𝓡 3) (M i)) →
    (∀ i, Global.scal (g i 0) (x i) = 1) →
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ IsKappaSolution κ h ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (h 0) p F

/-- An orientable three-dimensional kappa solution whose slice at the time zero is not of positive
curvature is a round cylinder or an antipodal quotient of one. -/
def HasCylinderRigidity (κ : ℝ) : Prop :=
  ∀ (H : Type) [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    [MeasurableSpace H] [BorelSpace H]
    (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x)), IsKappaSolution κ h →
    Manifold.IsOrientableB (𝓡 3) H → ¬ HasPositiveSectionalCurvature (h 0) →
    ∃ (Q : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → H), Surgery.IsCylinderMap (h 0) Q ρ ∧
      ρ '' {0}ᶜ = univ ∧
      (InjOn ρ {0}ᶜ ∨ ∃ c > (0 : ℝ), ∀ x ≠ 0, ∀ y ≠ 0,
        ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x))

end Riemannian.KappaSolutions
