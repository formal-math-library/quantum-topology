/-
Two definitions of necks agree up to a factor of the quality.
-/
import Canon.Lemmas.Links3.RicciFlow.Neck

/-!
# Necks

`Riemannian.Surgery.IsNeck` is a neck of a Riemannian manifold of any dimension, whose length is
counted in radii of its sphere. In dimension three it is the neck of `Published3.RicciFlow`, whose
length is counted in units in which the scalar curvature is one.

* `Published3.Links.Neck.cylinder_eq`: the two metrics of the round cylinder are equal.
* `Published3.Links.Neck.isNeck_of_isNeck`: a neck in the one sense is one in the other, and the
  other way round with a quality that is worse by the factor `√2`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Links.Neck

/-- The two metrics of the round cylinder are equal. -/
theorem cylinder_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Riemannian.Surgery.cylinder (E := E) = RicciFlow.roundCylinder :=
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A map that parametrises an `ε`-neck of a Riemannian three-manifold in the sense of
`Riemannian.Surgery.IsNeck` does so in the sense of `RicciFlow.IsNeck`, and if it does so in the
latter sense, then it parametrises a `√2 ε`-neck in the former. -/
theorem isNeck_of_isNeck (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (ε Q : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) :
    (Riemannian.Surgery.IsNeck g ε Q φ → RicciFlow.IsNeck g ε Q φ) ∧
      (RicciFlow.IsNeck g ε Q φ → Riemannian.Surgery.IsNeck g (√2 * ε) Q φ) :=
  ⟨RicciFlow.isNeck_of_surgery, RicciFlow.IsNeck.surgery⟩

end Published3.Links.Neck
