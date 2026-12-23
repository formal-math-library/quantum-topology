/-
Connections on the product bundle over a normed space with a complex fibre.
-/
import Canon.Geometry.Manifold.VectorBundle.ComplexConnection
import Canon.Lemmas.Manifold.VectorBundle.ConnectionOfForm

/-!
# Connections on a product bundle with a complex fibre

Over a real normed space `E`, the product bundle `E × F` with a complex normed space `F` as fibre
carries the connections `d + A`, where `A` is a smooth one-form on `E` with values in the complex
linear endomorphisms of `F` (`Bundle.Trivial.productConnection`).  The one-form is given through
its real form `A x v : F →L[ℝ] F`, with the hypothesis that each `A x v` commutes with the complex
scalars.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The connection `d + A` on the product bundle `E × F` over a normed space `E`, with fibre a
complex normed space `F`: `∇_v s = D_v s + A v s`.  The smooth one-form `A` is given by the real
linear maps `A x v : F → F`, each of which commutes with the complex scalars. -/
def productConnection (A : E → E →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) (hAs : ContDiff ℝ ∞ A) :
    ComplexVectorBundle.Connection 𝓘(ℝ, E) F (Trivial E F) where
  toCovariantDerivative := connectionOfForm A
  leibniz_complex := fun hσ hf => connectionOfForm_smul_complex hA hσ hf
  contMDiff := contMDiffCovariantDerivative_connectionOfForm hAs

/-- The covariant derivative of the connection `productConnection A` takes a section `σ` to `D_v σ +
A x v (σ x)` at the point `x` in the direction `v`. -/
theorem productConnection_apply (A : E → E →L[ℝ] F →L[ℝ] F)
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) (hAs : ContDiff ℝ ∞ A)
    (σ : (x : E) → Trivial E F x) (x v : E) :
    (productConnection A hA hAs).toCovariantDerivative σ x v =
      fderiv ℝ (σ : E → F) x v + A x v (σ x) :=
  rfl

end Bundle.Trivial
