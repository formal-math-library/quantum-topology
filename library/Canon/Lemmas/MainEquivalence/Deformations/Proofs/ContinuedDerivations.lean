import Canon.Lemmas.MainEquivalence.Deformations.ContinuedOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OperatorsOnProducts

/-!
# Operators that continue those of a derivation of representations

A natural derivation of representations and a map from its coefficients at one point of the curve
give operators on the integrals of products over local systems.

## Main definitions

* `SatakeTheory.MainEquivalence.ContinuesDerivation`: operators that continue these.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
  LanglandsSpectral LanglandsStatement
open SSet (hoObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

/-- An operator `b` on a sheaf on local systems **continues the operators of a natural derivation**
of representations on the integrals of products, on maps from shifts of the structure sheaf. -/
def ContinuesDerivation {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Preadditive A]
    {W : Prestack k} (V : A ⥤ sheafColours W) [V.Monoidal] {Q : A} (w : NaturalDerivation (𝟭 A) Q)
    {T : sheafColours (localSystems X W)}
    (γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)
    {M : sheafColours (localSystems X W)} (b : M ⟶ M ⊗ T) : Prop :=
  ContinuesOperators (Set.range fun i : ℤ => (toColours _).obj
    ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn
      (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g) b

end SatakeTheory.MainEquivalence

end
