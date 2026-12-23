import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Grothendieck
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DerivedTensor.StalkColimits
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionExact

/-!
# Quasi-coherent D-modules form a Grothendieck abelian category

Colimits of `D_X`-modules have the colimits of the underlying `O_X`-modules, so quasi-coherent
D-modules are closed under colimits and filtered colimits of them are exact. On a smooth
Noetherian scheme over a field of characteristic zero a separator of the quasi-coherent modules
induces a separator.

## Main results

* `ClassicalLanglands.preservesColimits_forgetAction`.
* `ClassicalLanglands.isGrothendieckAbelian_dModule`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Colimits of `D_X`-modules are computed on the underlying `O_X`-modules. -/
instance preservesColimits_forgetAction :
    PreservesColimitsOfSize.{u, u} (forgetAction X) :=
  have : PreservesColimitsOfSize.{u, u} (SheafOfModules.toTopSheaf X.left.ringCatSheaf) :=
    SheafOfModules.preservesColimitsOfSize_toTopSheaf
  have : (SheafOfModules.toTopSheaf X.left.ringCatSheaf).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf X.left.ringCatSheaf).ReflectsIsomorphisms
  have : ReflectsColimitsOfSize.{u, u} (SheafOfModules.toTopSheaf X.left.ringCatSheaf) :=
    reflectsColimits_of_reflectsIsomorphisms
  have : PreservesColimitsOfSize.{u, u}
      (forgetAction X ⋙ SheafOfModules.toTopSheaf X.left.ringCatSheaf) :=
    SheafOfModules.preservesColimitsOfSize_toTopSheaf (R := differentialOperatorSheaf X)
  preservesColimits_of_reflects_of_preserves (forgetAction X)
    (SheafOfModules.toTopSheaf X.left.ringCatSheaf)

instance isClosedUnderColimitsOfShape_discrete_isQuasicoherentDModule (J : Type u) :
    (isQuasicoherentDModule X).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    let F : J → X.left.Modules := fun j => (forgetAction X).obj (p.diag.obj ⟨j⟩)
    have (j : J) : (F j).IsQuasicoherent := p.prop_diag_obj ⟨j⟩
    exact (Scheme.Modules.qcProp X.left).prop_of_iso
      (HasColimit.isoOfNatIso (F := Discrete.functor F) (G := p.diag ⋙ forgetAction X)
          (Discrete.natIso fun _ => Iso.refl _) ≪≫
        (colimit.isColimit (p.diag ⋙ forgetAction X)).coconePointUniqueUpToIso
          (isColimitOfPreserves (forgetAction X) p.isColimit))
      (Scheme.Modules.isQuasicoherent_sigma F)

instance preservesFiniteLimits_ι_isQuasicoherentDModule :
    PreservesFiniteLimits (isQuasicoherentDModule X).ι := by
  have := (isQuasicoherentDModule X).preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

instance preservesFiniteColimits_ι_isQuasicoherentDModule :
    PreservesFiniteColimits (isQuasicoherentDModule X).ι := by
  have := (isQuasicoherentDModule X).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

instance hasColimits_dModule : HasColimitsOfSize.{u, u} (DModule X) :=
  have : HasCoproducts.{u} (DModule X) := fun _ => inferInstance
  has_colimits_of_hasCoequalizers_and_coproducts

instance preservesColimits_ι_isQuasicoherentDModule :
    PreservesColimitsOfSize.{u, u} (isQuasicoherentDModule X).ι :=
  have : HasColimitsOfSize.{u, u} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    inferInstance
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (isQuasicoherentDModule X).ι :=
    fun J =>
      have : CreatesColimitsOfShape (Discrete J) (isQuasicoherentDModule X).ι :=
        createsColimitsOfShapeFullSubcategoryInclusion _ _
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
  preservesColimits_of_preservesCoequalizers_and_coproducts _

instance ab5OfSize_dModule : AB5OfSize.{u, u} (DModule X) where
  ofShape J _ _ :=
    have : AB5OfSize.{u, u} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      (SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)).ab5OfSize
    HasExactColimitsOfShape.domain_of_functor J (isQuasicoherentDModule X).ι

section Separator

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [AlgebraicGeometry.IsNoetherian X.left]

/-- The D-modules induced from a separator of the quasi-coherent modules separate. -/
instance hasSeparator_dModule : HasSeparator (DModule X) := by
  obtain ⟨G, hG⟩ := HasSeparator.hasSeparator (C := (Scheme.Modules.qcProp X.left).FullSubcategory)
  let adj := induceQuasicoherentAdjunction X
  refine ⟨(induceQuasicoherent X).obj G, (isSeparator_def _).2 fun M N f g h => ?_⟩
  have hf : (forgetQuasicoherent X).map f = (forgetQuasicoherent X).map g :=
    (isSeparator_def _).1 hG _ _ fun a => (adj.homEquiv _ _).symm.injective (by
      simp only [Adjunction.homEquiv_naturality_right_symm]
      exact h _)
  have : (forgetAction X).Faithful :=
    have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))
  exact InducedCategory.hom_ext ((forgetAction X).map_injective congr(($hf).hom))

/-- **Quasi-coherent D-modules on a smooth Noetherian scheme over a field of characteristic zero
form a Grothendieck abelian category.** -/
instance isGrothendieckAbelian_dModule : IsGrothendieckAbelian.{u} (DModule X) where

end Separator

end SatakeTheory.RankOne.ClassicalLanglands

end
