import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension

/-!
# Sections with support on an open substack, on charts and as systems

## Main results

* `WebsterWilliamson.nonempty_support_toSystem_iso`
-/

open CategoryTheory Functor

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U V : OpenPart S)

/-- The restriction to an open substack of the sections with support in a closed substack does not
depend on whether Weil sheaves are sheaves on the charts or projective systems with a Frobenius
isomorphism. -/
theorem nonempty_support_toSystem_iso :
    Nonempty (closedPart F R U true ⋙ extension F R V false ⋙ (toSystem S F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ Weil.closedPart F R U true ⋙
        (Weil.closedImage F R U ⋙ Weil.restriction F V R).mapDerivedPlus ⋙
          Weil.extension F R V false) := by
  obtain ⟨e⟩ := nonempty_closedPart_toSystem_iso F R U true
  obtain ⟨e'⟩ := nonempty_extension_toSystem_iso F R V false
  exact ⟨isoWhiskerLeft _ e' ≪≫ isoWhiskerRight e
    ((Weil.restriction F V R).mapDerivedPlus ⋙ Weil.extension F R V false) ≪≫
      isoWhiskerLeft ((toSystem S F R).mapDerivedPlus ⋙ Weil.closedPart F R U true)
        (isoWhiskerRight ((Weil.closedImage F R U).mapDerivedPlusComp _).symm _)⟩

end WebsterWilliamson
