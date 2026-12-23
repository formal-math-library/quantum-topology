/-
Higher Hochschild cohomology in sets.
-/
import Canon.Lemmas.ChainFactorization.HochschildCentres
import Canon.Models.FurtherNotions.SetEndomorphisms.EnvelopeHochschild
import Canon.Models.FurtherNotions.SetEndomorphisms.SetCentres

/-!
# Higher Hochschild cohomology of algebras over the little `0`-cubes in sets

## Main results

* `FurtherNotions.SetEndomorphisms.isHigherHochschildCohomology_of_envelope`
* `FurtherNotions.SetEndomorphisms.exists_isHigherHochschildCohomology`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology FurtherTheory FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- Functorial centres in sets, read on envelopes, are higher Hochschild cohomology. -/
theorem isHigherHochschildCohomology_of_envelope
    {HC : (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) : SSet.{1}) ⟶
      (core (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) : SSet.{1})}
    (h : IsEnvelopeHochschildCohomology TypeProd.proj 0 HC) :
    IsHigherHochschildCohomology TypeProd.proj 0 HC := by
  obtain ⟨S, hS, hSB, hSc, hE⟩ := h
  have hSc' : ∀ B, ∃ h : S.app _ B ∈ (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj
      B.1).obj _, IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B.1 ⟨S.app _ B, h⟩ := fun B => by
    obtain ⟨F, hF, hB⟩ := hSc B
    rw [hB]
    exact ⟨F.2, hF⟩
  exact isHigherHochschildCohomology_of_centres TypeProd.isSymmetricMonoidal_proj S hS hSB hSc'
    (fun B X => isModuleCentralizer_of_isCentre (hSc' B).2 X) hE

/-- **Algebras over the little `0`-cubes in sets have higher Hochschild cohomology.** -/
theorem exists_isHigherHochschildCohomology :
    ∃ HC, IsHigherHochschildCohomology TypeProd.proj 0 HC :=
  exists_isEnvelopeHochschildCohomology.imp fun _ => isHigherHochschildCohomology_of_envelope

end FurtherNotions.SetEndomorphisms

end
