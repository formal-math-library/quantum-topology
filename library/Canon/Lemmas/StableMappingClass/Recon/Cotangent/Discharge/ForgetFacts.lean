/-
The facts about forgetting a point on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetBaseChange
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSheets
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.OppositeSection
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiScalar

/-!
# The facts about forgetting a point

On Deligne–Mumford data `ψ' = p^*ψ + D`, and the facts about forgetting a point follow from one
class of degree two on each space with non-zero push-forward for which forgetting commutes with
forgetting.

## Main results

* `StableMappingClass.Recon.psiClass_castSucc_eq`: `ψ' = p^*ψ + D`.
* `StableMappingClass.Recon.forgetFacts_of_forgetValue`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Forgetting changes the class at a point by the class of its section.** -/
theorem psiClass_castSucc_eq (hM : M.IsDeligneMumford) (g m : ℕ) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) (D : ComplexCohomology (M.space g (m + 2)))
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    M.psiClass i.castSucc = ComplexCohomology.pullback (M.forget h) (M.psiClass i) + D :=
  psiClass_castSucc_of_exists hM (psiGluingFacts_of_isDeligneMumford hM)
    (sectionBaseChange_of_isDeligneMumford hM)
    (fun g m h i pt D hD => exists_psiClass_castSucc_eq hM g m h i pt D hD)
    (psiClass_castSucc_zero_four hM) g m h i pt D hD

/-- **The facts about forgetting a point**: `ψ' = p^*ψ + D`, the symmetry of the last section and
base change of forgetting along forgetting. -/
theorem forgetFacts_of_forgetValue (hM : M.IsDeligneMumford)
    (hval : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)),
      ∃ (c : ℂ) (e : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2), c ≠ 0 ∧
        IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
          (ComplexCohomology.of 2 e) (c • 1) ∧
        IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
          (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e))
          (c • 1)) : ForgetFacts M where
  forget_sectionMap _ _ h i pt :=
    have := subsingleton_space_zero_three hM
    forget_comp_sectionMap hM h i pt
  sectionClass_relabel g m h pt D hD :=
    have := subsingleton_space_zero_three hM
    pullback_relabel_sectionClass_last (relabelFacts_of_isDeligneMumford hM) h
      (fun _ hx => eq_zero_of_integral_mul hM (by omega) hx) pt hD
  psiClass_castSucc := psiClass_castSucc_eq hM
  baseChange g n h h' := isPushforward_pullback_forget hM g n h h' (hval g n h h')

end StableMappingClass.Recon
