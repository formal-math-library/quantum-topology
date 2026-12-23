import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointUnitSections

/-!
# The comparisons along projections and products of maps

A natural comparison `snd^* B → M ⊠ B` carrying `b` to `e ⊠ b` is compatible with products of maps,
as both sides carry every section to the same one, and on the functions of the point it is the
product of units.

## Main results
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] [CharZero k]

variable {J A : Over (Spec (CommRingCat.of k))} [Smooth J.hom] [Smooth A.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf J)} {e : DSections M ⊤}
  {B : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {lam : modulePullback (prod.snd : J ⨯ A ⟶ A) ⟶ (externalProduct J A).obj M}
  (hlam : ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf A)) (V : A.left.Opens)
    (n : DSections N V), Carries (prod.snd : J ⨯ A ⟶ A) (lam.app N) n
      ((externalPairing J A M N).app ⊤ V e n))

include hlam

/-- **The comparison on the functions of the point** is the product of units. -/
theorem sndUnit_one {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] {t : A ⟶ T}
    {r : J ⨯ A ⟶ T} {hr : prod.snd ≫ t = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶ (modulePullback (prod.snd : J ⨯ A ⟶ A)).obj
      ((modulePullback t).obj (structureModule T))}
    (hγ : IsPullbackComposition hr (structureModule T) γ)
    {ι : (modulePullback r).obj (structureModule T) ⟶
      ((externalProduct J A).obj M).obj ((modulePullback t).obj (structureModule T))}
    (hι : Carries r ι (oneSection T ⊤) ((externalPairing J A M _).app ⊤ (t.left ⁻¹ᵁ ⊤) e
      (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))) :
    γ ≫ lam.app ((modulePullback t).obj (structureModule T)) = ι := by
  refine Carries.hom_ext (isGeneratedBy_one T) ?_
  rintro _ rfl
  have h := Carries.comp hγ (carries_id t (structureModule T) (oneSection T ⊤))
    (hlam _ _ (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, h, hι⟩

omit hlam in
/-- **The comparison along the first projection on the functions of the point** is the product of
units. -/
theorem fstUnit_one {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] {t : J ⟶ T}
    {r : J ⨯ A ⟶ T} {hr : prod.fst ≫ t = r}
    {N : SheafOfModules.{u} (differentialOperatorSheaf A)} {e₂ : DSections N ⊤}
    {kap : modulePullback (prod.fst : J ⨯ A ⟶ J) ⟶ (externalProduct J A).flip.obj N}
    (hkap : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf J)) (U : J.left.Opens)
      (m : DSections M U), Carries (prod.fst : J ⨯ A ⟶ J) (kap.app M) m
        ((externalPairing J A M N).app U ⊤ m e₂))
    {γ : (modulePullback r).obj (structureModule T) ⟶ (modulePullback (prod.fst : J ⨯ A ⟶ J)).obj
      ((modulePullback t).obj (structureModule T))}
    (hγ : IsPullbackComposition hr (structureModule T) γ)
    {ι : (modulePullback r).obj (structureModule T) ⟶
      ((externalProduct J A).obj ((modulePullback t).obj (structureModule T))).obj N}
    (hι : Carries r ι (oneSection T ⊤) ((externalPairing J A _ N).app (t.left ⁻¹ᵁ ⊤) ⊤
      (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)) e₂)) :
    γ ≫ kap.app ((modulePullback t).obj (structureModule T)) = ι := by
  refine Carries.hom_ext (isGeneratedBy_one T) ?_
  rintro _ rfl
  have h := Carries.comp hγ (carries_id t (structureModule T) (oneSection T ⊤))
    (hkap _ _ (transferUnitOn t (structureModule T) le_rfl (oneSection T ⊤)))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨_, _, h, hι⟩

end SatakePackage.LanglandsSatake

end
