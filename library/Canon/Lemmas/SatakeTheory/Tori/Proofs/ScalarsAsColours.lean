import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ScalarMaps
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.SpectralMap

/-!
# Scalars as colours

Operators on sheaves on the bundles have scalars and colours.  The maps of this file turn the
scalars into colours with constant values on the curve: over the sources of a Satake map, and over
the sheaves on the spectral spaces, where colours become scalars again.

## Main results

* `SatakeTheory.Tori.exists_scalarMaps`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Scalars as colours** of the sources of a Satake map and of sheaves on the spectral spaces. -/
theorem exists_scalarMaps (hG : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hSt : IsIdentityOnTuples S)
    {m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
      (globalAutomorphicFamily χ hχ : SSet.{u + 1})} (hm : MovesScalars m)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) :
    ∃ (ε : 𝟭 PlainOperator.{u + 1} ⟶ PlainOperator.toHecke ⋙ scalarsAsColours)
      (σ : withScalarColours (representationFamily.proj X BG) ⟶ scalarFamily k)
      (_ : σ ≫ scalarFamily.proj k = pullback.snd _ _ ≫ nerveMap HeckeActionOperad.scalarPart)
      (τ : withScalarColours (representationFamily.proj X BG) ⟶ representationFamily X BG)
      (_ : τ ≫ representationFamily.proj X BG =
        pullback.snd _ _ ≫ nerveMap HeckeActionOperad.algebraPart),
      (∃ (α : satakeFamily hχ S ⟶ plainPart (satakeFamily.proj hχ S))
        (h : α ≫ plainProj (satakeFamily.proj hχ S) =
          satakeFamily.proj hχ S ≫ nerveMap scalarsAsColours)
        (u : satakeFamily hχ S ⟶ withScalarColours (representationFamily.proj X BG)),
        (∀ e, IsCoCartesianEdge (satakeFamily.proj hχ S) e →
          IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) (α.app _ e)) ∧
        (∀ s, SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarsAsColours) α h s)) ∧
        IsTransportOf (plainProj (satakeFamily.proj hχ S)) ε
          ((i ≫ (fibre _ _).ι) ≫ plainProj (satakeFamily.proj hχ S)) (i ≫ (fibre _ _).ι)
          ((i ≫ (fibre _ _).ι) ≫ pullback.fst _ _ ≫ α) ∧
        u ≫ pullback.fst _ _ = α ≫ pullback.fst _ _ ≫ pullback.snd _ S ∧
        u ≫ pullback.snd _ _ = satakeFamily.proj hχ S ∧
        AreNaturallyEquivalentOver (scalarFamily.proj k) (u ≫ σ)
          (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
        AreNaturallyEquivalentOver (representationFamily.proj X BG) (u ≫ τ) (pullback.snd _ S)) ∧
      ∃ (β : pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours) ⟶
          spectralFamily X BG) (h : β ≫ spectralFamily.proj X BG = pullback.snd _ _)
        (u : pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours) ⟶
          withScalarColours (representationFamily.proj X BG)),
        (∀ e, IsCoCartesianEdge (pullback.snd _ _) e →
          IsCoCartesianEdge (spectralFamily.proj X BG) (β.app _ e)) ∧
        (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap β h s)) ∧
        (∃ T : plainPart (spectralFamily.proj X BG) ⟶
            pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours),
          T ≫ pullback.snd _ _ =
            plainProj (spectralFamily.proj X BG) ≫ nerveMap PlainOperator.toHecke ∧
          IsTransportOf (plainProj (spectralFamily.proj X BG)) ε
            (plainProj (spectralFamily.proj X BG)) (𝟙 _) (T ≫ pullback.fst _ _) ∧
          AreNaturallyEquivalentOver (spectralFamily.proj X BG) (T ≫ β) (pullback.fst _ _)) ∧
        u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫
          spectralFamily.keepColours X BG ∧
        u ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        AreNaturallyEquivalentOver (scalarFamily.proj k) (β ≫ spectralFamily.keepScalars X BG)
          (u ≫ σ) ∧
        AreNaturallyEquivalentOver (representationFamily.proj X BG)
          (β ≫ spectralFamily.keepColours X BG) (u ≫ τ) := by
  obtain ⟨x₀⟩ := nonempty_curvePoint X
  obtain ⟨τ, hτ⟩ := exists_isTransportOf (isCoCartesianFibration_representationFamily X BG)
    forgetBase.{u + 1} (pullback.fst (representationFamily.proj X BG) (nerveMap coloursWithBase))
    (pullback.snd _ _) pullback.condition
  exact ⟨addLabel, scalarsAtPoint x₀ BG, scalarsAtPoint_proj x₀ BG, τ, hτ.comp_eq,
    exists_scalarMap_satakeFamily hG hS hSt hm x₀ hτ hi, exists_scalarMap_spectralFamily x₀ BG hτ⟩

end SatakeTheory.Tori
