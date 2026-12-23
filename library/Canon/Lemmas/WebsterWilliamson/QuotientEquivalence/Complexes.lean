import Canon.Lemmas.WebsterWilliamson.QuotientEquivalence.Constructible
import Canon.Lemmas.WebsterWilliamson.QuotientEquivalence.Torsor

/-!
# The quotient equivalence of equivariant derived categories

Let the product of two groups `G₁` and `G₂` act on a variety `X`, and let `X` be a torsor for `G₁`
over a variety `Y`. Then the inverse image of complexes under the map from `X` to `Y` is an
equivalence from the `G₂`-equivariant derived category of `Y` to the `G₁ × G₂`-equivariant derived
category of `X`.

## Main results

* `WebsterWilliamson.QuotientStack.SchemeAction.isEquivalence_latticeInverseImage`
* `WebsterWilliamson.QuotientStack.SchemeAction.isEquivalence_complexInverseImage`
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace WebsterWilliamson.QuotientStack.SchemeAction

open FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic]
  {G₁ G₂ X Y : Over (Spec (.of k))} [GrpObj G₁] [GrpObj G₂] [ModObj (G₁ ⊗ G₂) X] [ModObj G₂ Y]
  (P : S.SchemeAction (G₁ ⊗ G₂) X) (Q : T.SchemeAction G₂ Y) {π : X ⟶ Y}
  (hπ : γ[G₁ ⊗ G₂, X] ≫ π = (snd G₁ G₂ ⊗ₘ π) ≫ γ[G₂, Y]) [Flat π.left] [Surjective π.left]
  [QuasiCompact π.left] (h : IsPullback (lift (𝟙 G₁) 1 ▷ X ≫ γ[G₁ ⊗ G₂, X]) (snd G₁ X) π π)
  (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- **The quotient equivalence.** Let `G₁ × G₂` act on a variety `X`, and let `X` be a torsor for
`G₁` over a variety `Y`. Then the inverse image under the map from `X` to `Y` is an equivalence from
the constructible complexes on the quotient of `Y` by `G₂` to those on the quotient of `X` by
`G₁ × G₂`. -/
theorem isEquivalence_latticeInverseImage :
    (latticeInverseImage F (P.isLocalEquivalence_map Q hπ h).isSmooth E).IsEquivalence :=
  (P.isLocalEquivalence_map Q hπ h).isEquivalence_latticeInverseImage

/-- The quotient equivalence with coefficients in the algebraic closure of the `ℓ`-adic numbers. -/
theorem isEquivalence_complexInverseImage :
    (complexInverseImage F (P.isLocalEquivalence_map Q hπ h).isSmooth E).IsEquivalence :=
  (P.isLocalEquivalence_map Q hπ h).isEquivalence_complexInverseImage

end WebsterWilliamson.QuotientStack.SchemeAction
