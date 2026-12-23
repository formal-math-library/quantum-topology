import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.IndCategory
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.PointwiseExtension
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.Recognition
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.Restriction

/-!
# The universal property of the Ind-category for a regular cardinal

Restriction along a Yoneda embedding, from the `κ`-continuous functors on `Ind_κ(C)` to all functors
on `C`, is an equivalence for every target that admits small `κ`-filtered colimits, in any universe.
A `κ`-continuous functor is an equivalence exactly when its restriction is fully faithful with
`κ`-compact values that generate the target.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `SatakeTheory.IndCompletion.isEquivalence_restriction_indCategory`
* `SatakeTheory.IndCompletion.exists_universalProperty_indCategory`
-/

universe w v

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.IndCompletion

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)] {κ : Cardinal.{w}}

/-- **The universal property of `Ind_κ(C)`.** -/
theorem isEquivalence_restriction_indCategory (hκ : κ.IsRegular) {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {jI : C ⟶ (indCategory C κ hκ : SSet.{w + 1})}
    (hjI : jI ≫ (indCategory C κ hκ).ι = j) {D : SSet.{max (w + 1) v}} [Quasicategory D]
    (hD : HasCardinalFilteredColimits κ D) :
    InfinityCat.IsEquivalence
      ((cardinalContinuousFunctors κ
          (SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1})) D).ι ≫
        (pre (SSet.uliftFunctor.{v, w + 1}.map jI)).app D) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨_, _, -⟩ := id (isCardinalIndCompletion_indCategory hκ hj hjI)
  let S := SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1})
  obtain ⟨_, _, -, hff, hc, -⟩ := isCardinalIndCompletion_ulift.{w, v}
    (isCardinalIndCompletion_indCategory hκ hj hjI)
  rw [FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat] at hff
  have hi := isFullInclusion_indCategory_ι (C := C) hκ
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{v, w + 1}.obj C).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff C n).2 inferInstance
  subst hjI
  refine isEquivalence_restriction _ (((hasSmallSimplices_presheaves C).of_fullInclusion hi).ulift)
    hff (fun ⟨x⟩ ↦ ?_) (fun ⟨x⟩ ↦ ?_) hD fun K hK ↦
    isCardinalContinuous_inclBase_comp (S := S) hκ.aleph0_le hff hc K hK
  · exact (isCardinalFiltered_ulift_iff (uliftCommaIso.{v} jI x) κ).2
      ((isCardinalFiltered_comma_of_mem_indCategory hj hκ x.2).of_iso
        (@asIso _ _ _ _ _ (isIso_commaMapTarget jI hi x)).symm)
  · exact isExtendedAt_proj_ulift jI
      (isExtendedAt_proj_of_fullInclusion jI hi (isExtendedAt_proj_of_isYonedaEmbedding hj _))

/-- **The universal property and the recognition of `Ind_κ(C)`** for a Yoneda embedding, which takes
its values there. -/
theorem exists_universalProperty_indCategory (hκ : κ.IsRegular) {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) :
    ∃ jI : C ⟶ (indCategory C κ hκ : SSet.{w + 1}), jI ≫ (indCategory C κ hκ).ι = j ∧
      ∀ (D : SSet.{max (w + 1) v}) [Quasicategory D], HasCardinalFilteredColimits κ D →
        InfinityCat.IsEquivalence
          ((cardinalContinuousFunctors κ
              (SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1})) D).ι ≫
            (pre (SSet.uliftFunctor.{v, w + 1}.map jI)).app D) ∧
        ∀ (f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D)
          (F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D),
          IsCardinalContinuous κ F →
            AreNaturallyEquivalent (SSet.uliftFunctor.{v, w + 1}.map jI ≫ F) f →
              (InfinityCat.IsEquivalence F ↔ IsCardinalIndCompletion κ f) := by
  obtain ⟨P, e, hP, -⟩ := exists_indCategory_eq_fullSubcomplex (C := C) hκ
  have hrange : Subcomplex.range j ≤ indCategory C κ hκ := e ▸
    range_le_fullSubcomplex j fun c ↦ hP _ (isRepresentable_app_of_isYonedaEmbedding hj c)
  have hjI : Subcomplex.lift j hrange ≫ (indCategory C κ hκ).ι = j := Subcomplex.lift_ι _ _
  exact ⟨_, hjI, fun D _ hD ↦ ⟨isEquivalence_restriction_indCategory.{w, v} hκ hj hjI hD,
    fun f F hF he ↦ isEquivalence_iff_isCardinalIndCompletion hκ.aleph0_le
      (isCardinalIndCompletion_ulift.{w, v, w + 1} (isCardinalIndCompletion_indCategory hκ hj hjI))
      hD hF he⟩⟩

end SatakeTheory.IndCompletion

end
