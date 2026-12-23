import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundles
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementFibre

/-!
# The base of products with bundles

## Main results

* `MainEquivalence.bundleFunctor_toBase`: products with the bundles of a family keep operations and
  algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement SatakeTheory

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {n : ℕ} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}

/-- Products with the bundles of a family keep operations and algebras. -/
theorem bundleFunctor_toBase (e : MvPolynomial (Fin n) k ≃ₐ[k] R) (d : DetExtension.{u, u + 1} 𝓔) :
    bundleFunctor e d ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X n) :=
  rfl

end MainEquivalence
