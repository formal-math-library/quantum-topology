import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Isogenies

/-!
# The `ℓ`-adic systems on locally equivalent quotient stacks

A map of quotient stacks that is an equivalence after sheafification does not change the projective
systems of sheaves.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.isEquivalence_adicInverseImage`: the
  inverse image is an equivalence of the categories of `ℓ`-adic systems.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  {φ : Map S T} (hφ : φ.IsLocalEquivalence)

include hφ

/-- The inverse image under a local equivalence is an equivalence of the categories of projective
systems. -/
theorem isEquivalence_systemInverseImage [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    (Weil.inverseImage F hφ.isSmooth R).IsEquivalence := by
  have := hφ.isEquivalence_inverseImage F R
  have : (toSystem T F R ⋙ Weil.inverseImage F hφ.isSmooth R).IsEquivalence :=
    Functor.isEquivalence_of_iso (inverseImageSystemIso F hφ.isSmooth R)
  exact Functor.isEquivalence_of_comp_left (toSystem T F R) _

variable [IsAlgClosure k F] {ℓ : ℕ}

/-- A projective system is `ℓ`-adic if and only if its inverse image under a local equivalence
is. -/
theorem inverseImage_isModule (R : Type) [CommRing R] :
    (Adic.IsModule ℓ).inverseImage (Weil.inverseImage F hφ.isSmooth R) = Adic.IsModule ℓ := by
  have := hφ.isEquivalence_systemInverseImage F R
  ext V
  let adj := Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ.isSmooth R)
  exact ⟨fun h ↦ ObjectProperty.prop_of_iso _ (asIso (adj.unit.app V)).symm
    (isModule_directImage_obj F hφ.isSmooth h), isModule_inverseImage_obj F hφ.isSmooth⟩

/-- The inverse image under a local equivalence is an equivalence of the categories of `ℓ`-adic
systems. -/
theorem isEquivalence_adicInverseImage [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) :
    (adicInverseImage F hφ.isSmooth E).IsEquivalence :=
  have := hφ.isEquivalence_systemInverseImage F (IntegerRing E)
  _root_.WebsterWilliamson.ObjectProperty.isEquivalence_lift
    (Weil.inverseImage F hφ.isSmooth (IntegerRing E)) (hφ.inverseImage_isModule F _) _

end WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence
