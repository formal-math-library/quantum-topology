/-
Separating against separating on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointPure.SepSep
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SepSepSame
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSheets

/-!
# Separating against separating on Deligne–Mumford data

The splits of another type than the blocks meet them transversally, and the split of the blocks
follows from them by forgetting a point.

## Main results

* `StableMappingClass.Recon.sepSepPieces_of_forgetFacts`: every split has its pieces.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Separating against separating**, from the facts about forgetting a point. -/
theorem sepSepPieces_of_forgetFacts (hM : M.IsDeligneMumford) (hF : ForgetFacts M) :
    SepSepPieces M := by
  have : ∀ g n, CompactSpace (M.space g n) := compactSpace_space hM
  have : ∀ g n, T2Space (M.space g n) := fun g n =>
    have := t2Space g n
    let ⟨e, _⟩ := hM
    (e g n).symm.t2Space
  obtain ⟨e, he, ⟨A⟩⟩ := exists_familyAtlases M hM
  exact sepSepPieces_of_other hM (psiGluingFacts_of_isDeligneMumford hM) hF
    (forgetSepBaseChange_of_sectionBaseChange hM (sectionBaseChange_of_isDeligneMumford hM) hF)
    fun g₁ n₁ g₂ n₂ h₁ h₂ s hs hs' => hasSepSepPieces_of_ne he A hM hs hs'

end StableMappingClass.Recon
