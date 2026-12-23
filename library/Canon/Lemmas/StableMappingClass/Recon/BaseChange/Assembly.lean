/-
The rules of gluing and forgetting on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Middle
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.OfLifted
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepSepTests
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SepNonsepTests
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SepSepAll
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFibreValue
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSheets

/-!
# The rules of gluing and forgetting on Deligne–Mumford data

The four base changes of two gluings of one node hold on every Deligne–Mumford space, so the
calculus of one-node push-forwards does.

## Main results

* `StableMappingClass.Recon.sepSepPieces_of_isDeligneMumford`.
* `StableMappingClass.Recon.gluingCalculus_of_isDeligneMumford`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Separating against separating gluing**, for every split. -/
theorem sepSepPieces_of_isDeligneMumford (hM : M.IsDeligneMumford) : SepSepPieces M :=
  sepSepPieces_of_forgetFacts hM (forgetFacts_of_isDeligneMumford hM)

/-- **The calculus of one-node push-forwards.** -/
theorem gluingCalculus_of_isDeligneMumford (hM : M.IsDeligneMumford) : GluingCalculus M :=
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hSN := sepNonsepPieces_of_isDeligneMumford hM
  have hSS := sepSepPieces_of_isDeligneMumford hM
  gluingCalculus_of_parts hM hψ
    (nonsepNonsepPieces_of_lifted hM hψ hSN hSS
      (nonsepNonsepLifted_of_isDeligneMumford hM (gluingBaseChange_of_isDeligneMumford hM)))
    (nonsepSepPieces_of_isDeligneMumford hM) hSN hSS

end StableMappingClass.Recon
