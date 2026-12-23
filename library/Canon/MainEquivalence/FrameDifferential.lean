import Canon.MainEquivalence.PointValues

/-!
# Covectors of the stack of bundles in rational frames

A covector of a bundle on a curve is a section of the coadjoint bundle with values in the
differentials. In a rational frame it is a linear map from the Lie algebra of the group over the
rational functions to the rational differentials. Its residues are the values of the covector on the
deformations of the bundle by loops.

## Main definitions

* `SatakeTheory.MainEquivalence.IsDifferential`: the linear map of a covector in a rational frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement HopfAlgebra KaehlerDifferential Opposite
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **The linear map `φ` of a covector in a rational frame**: where the frame is moved by the loop
`g` from a frame `r` on a disc, the covector has the value `res (a φ v)` on the deformation of `r`
by the tangent vector `a v`, conjugated by `g`. -/
def IsDifferential (s : RationalFrame X ⟨.of k k, T⟩)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)))
    (φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]) : Prop :=
  ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k},
    IsLoop s r g → ∀ (v : tangentSpace k H (FunctionField X)) (f : FunctionField X),
      f • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = φ v → ∀ a : k⸨X⸩,
        loopForm r ξ (tangentAdjoint g (a • tangentBaseChange (FunctionField.expansion ht) v)) =
          (a * FunctionField.expansion ht f).coeff (-1)

end SatakeTheory.MainEquivalence

end
