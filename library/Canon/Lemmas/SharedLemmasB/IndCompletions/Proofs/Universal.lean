/-
The product of two ind-completions, universal for all cocomplete categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Existence
import Canon.Lemmas.SharedLemmasB.IndCompletions.Bilinear
import Canon.Lemmas.SharedLemmasB.Proofs.DeligneKellyProduct

/-!
# A product of ind-completions that is universal for all cocomplete categories

`exists_universal`: two ind-completions of linear categories have a product whose universal property
holds for every cocomplete linear category, and the values at the completed objects generate it.
-/

universe u

open CategoryTheory CategoryTheory.Limits PrTensor
open HigherFusion.IsInvertibleBraidedCategory

namespace SharedLemmasB.IndCompletions

/-- Whether a functor restricts to an equivalence between two full subcategories depends on the
objects of these only. -/
theorem isEquivalence_lift_congr {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ B)
    {p p' : ObjectProperty A} {q q' : ObjectProperty B} (hp : p = p') (hq : q = q')
    (h : ∀ X : p.FullSubcategory, q (F.obj X.obj))
    (h' : ∀ X : p'.FullSubcategory, q' (F.obj X.obj)) :
    (q.lift (p.ι ⋙ F) h).IsEquivalence ↔ (q'.lift (p'.ι ⋙ F) h').IsEquivalence := by
  subst hp hq
  rfl

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M] {I : M₀ ⥤ M}
variable {N₀ : Type (u + 1)} [Category.{u} N₀] {N : Type (u + 1)} [Category.{u} N] {J : N₀ ⥤ N}

/-- Two ind-completions have a product that is universal for all cocomplete categories, and the
values at completed objects are a strong generator of it. -/
theorem exists_universal (k : Type u) [Field k] [Preadditive M] [Linear k M] [Preadditive N]
    [Linear k N] [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    (hI : IsIndCompletion I) (hJ : IsIndCompletion J) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P) (U : M ⥤ N ⥤ P)
      (hU : IsCocontinuousBilinear k U), IsLocallyPresentable.{u} P ∧
      (∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
        [HasColimitsOfSize.{u, u} L], (postcompBilinear k L U hU).IsEquivalence) ∧
      ∃ G : ObjectProperty P, ObjectProperty.Small.{u} G ∧ G.IsStrongGenerator ∧
        ∀ X, G X → ∃ m n, Nonempty ((U.obj (I.obj m)).obj (J.obj n) ≅ X) := by
  have := hI.full
  have := hI.faithful
  have := hJ.full
  have := hJ.faithful
  have := isDense_of_isIndCompletion hI
  have := isDense_of_isIndCompletion hJ
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).2
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hJ).1
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hJ).2
  let i := (equivSmallModel.{u} M₀).inverse ⋙ I
  let j := (equivSmallModel.{u} N₀).inverse ⋙ J
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hj (b) : IsCardinalPresentable (j.obj b) Cardinal.aleph0.{u} :=
    hJ.isFinitelyPresentable_obj _
  have := Canon.ContinuousLinear.isRightAdjoint_ι k j (C := M) hj
  have hP := Canon.ContinuousLinear.isLocallyPresentable k j (C := M) hj
  have hB := Canon.ContinuousLinear.isCocontinuousBilinear_pureTensor k j (C := M)
  have := Canon.ContinuousLinear.isDense_generators k j i (C := M)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, (isCocontinuousBilinear_iff_other _).2
    hB, hP, fun L _ _ _ _ => ?_, ObjectProperty.ofObj
      (Canon.ContinuousLinear.generators k j i (C := M)).obj, inferInstance,
    Functor.isStrongGenerator_of_isDense _, ?_⟩
  · exact (isEquivalence_lift_congr (Functor.whiskeringRight N _ L ⋙
      (Functor.whiskeringLeft M (N ⥤ _) (N ⥤ L)).obj _)
      (funext fun G => propext (isCocontinuousLinear_iff_other G))
      (funext fun G => propext (isCocontinuousBilinear_iff_other G)) _ _).2
        (Canon.ContinuousLinear.isEquivalence_postcomp (k := k) (j := j) (i := i) L)
  · rintro _ ⟨x⟩
    exact ⟨_, _, ⟨Iso.refl _⟩⟩

end SharedLemmasB.IndCompletions
