import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.UnitLaw

/-!
# Tensoring a family on correspondences with its units

A coCartesian section of the coefficients gives a section of every family on correspondences.  When
the pointwise tensor product with the values of the coefficients is the identity, so is the tensor
product of the family with this section.

## Main results

* `LanglandsTheory.FamilyTransform.tensorSection_sectionFamilyOf`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  [SSet.Quasicategory B] (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}
  (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p) {U : B ⊗ NFin.{w} ⟶ E} (hU : U ≫ p = 𝟙 _)
  (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e))

/-- **Tensoring with the units is the identity** when the pointwise tensor product with them is. -/
theorem tensorSection_sectionFamilyOf (hτ : τ.IsUnital U) :
    tensorSection ω β τ hp (sectionFamilyOf ω β U hU hUc) (sectionFamilyOf_proj ω β U hU hUc) =
      𝟙 _ := by
  obtain ⟨f, hf₀, hf₁, hf⟩ := hτ
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have key : ∀ (x' y' : CorrespondenceSimplex ω β p d) (e : x'.1 = y'.1),
      x' = x → y' = (sectionFamilyOf ω β U hU hUc).app d x.1 →
        (postcomp ω β τ.map τ.map_comp (isCoCartesianEdge_map_pair τ hp)).app _
          (pairSimplex ω β (IsPullback.of_hasPullback p p) rfl (fun _ h h' =>
            isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h')
              x' y' e) = x := by
    obtain ⟨σ, s, hs⟩ := x
    rintro _ _ e rfl rfl
    refine CorrespondenceSimplex.mk_congr ?_ _ _
    have h : (IsPullback.of_hasPullback p p).lift s (eqToHom rfl ≫ partPoints.base ω β σ ≫ U)
        (by rw [eqToHom_refl, Category.id_comp, Category.assoc, hU, Category.comp_id, hs.1]) =
          s ≫ f := by
      refine (IsPullback.of_hasPullback p p).hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, Category.assoc, hf₀, Category.comp_id]
      · rw [IsPullback.lift_snd, Category.assoc, hf₁, eqToHom_refl, Category.id_comp,
          ← Category.assoc, hs.1]
    exact (congrArg (· ≫ τ.map) h).trans (by rw [Category.assoc, hf, Category.comp_id])
  have h₀ := pullback.lift_fst (f := correspondenceFamily.proj ω β p)
    (g := correspondenceFamily.proj ω β p) (𝟙 _)
    (correspondenceFamily.proj ω β p ≫ sectionFamilyOf ω β U hU hUc) rfl
  have h₁ := pullback.lift_snd (f := correspondenceFamily.proj ω β p)
    (g := correspondenceFamily.proj ω β p) (𝟙 _)
    (correspondenceFamily.proj ω β p ≫ sectionFamilyOf ω β U hU hUc) rfl
  exact key _ _ (pairChain ω β _) (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x)

end LanglandsTheory.FamilyTransform

end
