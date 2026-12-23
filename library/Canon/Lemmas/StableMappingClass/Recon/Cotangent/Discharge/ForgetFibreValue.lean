/-
The class of degree two testing base change of forgetting along forgetting.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFacts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFibreValue.KappaOne
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetFibreValue.Section
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetDegree.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.OppositeSection
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiScalar

/-!
# The test class for forgetting along forgetting

With a point the class of its section pushes forward to one, before and after forgetting another
point.  Without points the cotangent class serves: its push-forward is the same number before and
after, and after it is `κ₀ - 1`, which is `2g - 2` as `κ₀ = 2g - 1` with one point.

Route: degree two commutes with forgetting another point, and `p^*ψ = ψ' - D`.

## Main results

* `exists_forget_forgetPenultimate_value_zero`: no point.
* `exists_forget_forgetPenultimate_value`: all cases.
* `forgetFacts_of_isDeligneMumford`: the rules of forgetting a point.
* `gluingBaseChange_of_isDeligneMumford`: base change of forgetting a point against gluing.
-/

open AlgebraicTopology DirectSum
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **The cotangent class as test class** in genus at least two without points. -/
theorem exists_forget_forgetPenultimate_value_zero (hM : M.IsDeligneMumford)
    (hB : SectionBaseChange M) {g : ℕ}
    (hk : kappaClass M 0 g 1 = (2 * (g : ℂ) - 1) • 1) (h : 2 < 2 * g + 0)
    (h' : 2 < 2 * g + (0 + 1)) :
    ∃ (c : ℂ) (e : singularCohomologyB ℂ (M.space g (0 + 1)) ℂ 2), c ≠ 0 ∧
      IsPushforward (M.forget h) (M.integral g (0 + 1)) (M.integral g 0)
        (ComplexCohomology.of 2 e) (c • 1) ∧
      IsPushforward (M.forget h') (M.integral g (0 + 2)) (M.integral g (0 + 1))
        (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e))
        (c • 1) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨em, -⟩ := exists_moduliHomeomorph hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  set pt : M.space 0 3 := (em 0 3).symm (.mk B)
  have hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0 := fun _ _ hs _ hx =>
    eq_zero_of_integral_mul hM hs hx
  have hR := relabelFacts_of_isDeligneMumford hM
  have hF := psiGluingFacts_of_sectionBaseChange hM hR hpair hB
  obtain ⟨D, hD, hpsi⟩ := exists_sectionClass hM h' (Fin.last 0) pt
  obtain ⟨T, hT, -⟩ := exists_supported_sectionClass hM h' (Fin.last 0) pt hD
  -- the class
  obtain ⟨e, he⟩ : ∃ e : singularCohomologyB ℂ (M.space g (0 + 1)) ℂ 2,
      ComplexCohomology.of 2 e = M.psiClass (g := g) (Fin.last 0) := by
    refine ⟨-singularCohomologyB.map ℂ ℂ 2 (sectionMap M (g := g) (Fin.last 0) pt)
      (Submodule.Quotient.mk T), ?_⟩
    rw [hpsi, hT]
    exact ((ComplexCohomology.of 2).map_neg _).trans
      (congrArg Neg.neg (singularCohomologyRingMap_of ℂ _ _ _).symm)
  obtain ⟨c, hc⟩ := exists_isPushforward_forget_smul_one hM h e
  have hc' := isPushforward_pullback_forgetPenultimate_smul_one hM h h' hc
  refine ⟨c, e, ?_, hc, hc'⟩
  -- its pull-back
  have hpsi' := psiClass_castSucc_of_exists hM hF hB
    (fun g m h i pt D hD => exists_psiClass_castSucc_eq hM g m h i pt D hD)
    (psiClass_castSucc_zero_four hM) g 0 h' (Fin.last 0) pt D hD
  have hpull : ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e) =
      M.psiClass (g := g) (Fin.last 1) - D := by
    rw [he, forgetPenultimate, ← singularCohomologyRingMap_map,
      show singularCohomologyRingMap ℂ (M.forget h') (M.psiClass (g := g) (Fin.last 0)) =
        M.psiClass (g := g) (Fin.last 0).castSucc - D by
          rw [hpsi']
          exact (add_sub_cancel_right _ _).symm,
      map_sub, hF.relabel g (0 + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left,
      pullback_relabel_sectionClass_last hR h' (hpair g _ (by omega)) pt hD]
  have hkappa : IsPushforward (M.forget h') (M.integral g (0 + 2)) (M.integral g (0 + 1))
      (M.psiClass (g := g) (Fin.last 1)) ((2 * (g : ℂ) - 1) • 1) := by
    have := isPushforward_kappaClass (j := 0) M h' (exists_isPushforward_space hM h' _ _ _)
    rwa [hk, pow_succ, pow_zero, one_mul] at this
  rw [hpull] at hc'
  have hu := IsPushforward.unique (hpair g 1 h')
    (IsPushforward.sub hkappa (isPushforward_forget_sectionClass hM h' (Fin.last 0) pt hD)) hc'
  obtain ⟨x⟩ := (connectedSpace_space hM h').toNonempty
  have hv := congrArg (ComplexCohomology.valueAt x) hu
  rw [map_sub, map_smul, map_smul, valueAt_unit, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hv
  rintro rfl
  have hg : ((2 * g : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by
    push_cast
    linear_combination hv
  have := Nat.cast_injective hg
  omega

/-- **The test classes**, from the value `κ₀ = 2g - 1` with one point. -/
theorem exists_forget_forgetPenultimate_value (hM : M.IsDeligneMumford)
    (hB : SectionBaseChange M)
    (hk : ∀ g, 2 ≤ g → kappaClass M 0 g 1 = (2 * (g : ℂ) - 1) • 1) (g n : ℕ)
    (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)) :
    ∃ (c : ℂ) (e : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2), c ≠ 0 ∧
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (ComplexCohomology.of 2 e) (c • 1) ∧
      IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
        (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e))
        (c • 1) := by
  rcases n with _ | m
  · exact exists_forget_forgetPenultimate_value_zero hM hB (hk g (by omega)) h h'
  · exact exists_forget_forgetPenultimate_value_succ hM h h'

/-- **The rules of forgetting a point**: `ψ' = p^*ψ + D` and base change of forgetting along
forgetting. -/
theorem forgetFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : ForgetFacts M :=
  forgetFacts_of_forgetValue hM
    (exists_forget_forgetPenultimate_value hM (sectionBaseChange_of_isDeligneMumford hM)
      fun _ hg => kappaClass_zero_one hM hg)

/-- **Base change of forgetting a point against gluing.** -/
theorem gluingBaseChange_of_isDeligneMumford (hM : M.IsDeligneMumford) : GluingBaseChange M :=
  gluingBaseChange_of_sectionBaseChange hM (sectionBaseChange_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM).baseChange

end StableMappingClass.Recon
