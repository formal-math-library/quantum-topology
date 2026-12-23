import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.Bordism.Structured

/-!
# The structured points

An orthonormal frame of a vector bundle gives the point the structure of an object of structured
bordisms.
-/

open Bundle Opposite

namespace Canon

open Bordism

variable {n : ℕ} {B : Type} [TopologicalSpace B] (ζ : B → Type) [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ]

/-- The point with the `(X, ζ)`-structure determined by an orthonormal frame `u`: the map to the
base point of `u`, with the isomorphism sending the standard framing to `u`.

-/
noncomputable def PBordBundleStructured.point (u : OrthonormalFrame n ζ) :
    GammaSpace.Object (PBordBundleStructured n ζ) :=
  ⟨BordismFamily.point n 0,
    TangentialStructure.ofFraming (ContinuousMap.const _ u)
      (Framing.standard n (SimplexCategory.mk 0))⟩

end Canon
