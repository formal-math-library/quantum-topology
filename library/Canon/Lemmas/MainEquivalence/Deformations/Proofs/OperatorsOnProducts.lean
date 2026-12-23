import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators

/-!
# Operators on integrals of products, in the monoidal category

The maps with coefficients that the Leibniz rule gives on integrals of products, as maps
`N ⟶ N ⊗ T` of the monoidal homotopy category.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsOperatorOn`: the maps.
* `SatakeTheory.MainEquivalence.IsProductColour.exists_isOperatorOn`: each integral has one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type*} [Category* A]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

attribute [local instance] additiveColours

variable {V : A ⥤ sheafColours W} {T : sheafColours (localSystems X W)}
  (θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T)

/-- **The operators on integrals of products** that come from maps with coefficients on the values
at one point. -/
def IsOperatorOn {N : sheafColours (localSystems X W)} (g : N ⟶ N ⊗ T) : Prop :=
  ∃ (m : ℕ) (M : ColourProduct A X (Labels.{u} m))
    (η : M.colour V ⟶ (colourPullback (forgetTuple X W _)).obj N), Functor.IsUniversalArrowTo _ η ∧
      η ≫ withCoefficients (colourPullback (forgetTuple X W _)) g (𝟙 _) = M.operator θ ≫ η ▷ _

variable {N N' : StableHomotopy (isStableCategory_qcoh (localSystems X W))}

/-- Each integral of a product has an operator. -/
theorem IsProductColour.exists_isOperatorOn (h : IsProductColour V N) :
    ∃ g : (toColours _).obj N ⟶ _, IsOperatorOn θ g :=
  let ⟨m, M, η, hη⟩ := h
  let ⟨g, hg, _⟩ := M.existsUnique_operator θ hη
  ⟨g, m, M, η, hη, hg⟩

variable {θ} in
/-- The same operators as maps of sheaves. -/
theorem isProductOperator_iff {f : N ⟶ N'} : IsProductOperator θ f ↔
    ∃ j : (toColours _).obj N' ≅ (toColours _).obj N ⊗ T,
      IsOperatorOn θ ((toColours _).map f ≫ j.hom) :=
  ⟨fun ⟨m, M, η, j, h⟩ => ⟨j, m, M, η, h⟩, fun ⟨j, m, M, η, h⟩ => ⟨m, M, η, j, h⟩⟩

end SatakeTheory.MainEquivalence

end
