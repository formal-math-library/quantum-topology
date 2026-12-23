import Canon.Lemmas.LanglandsSatake.Fibre.JetCohomology
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.LinearComparison

/-!
# Endomorphisms of the structure sheaf

The structure sheaf of a smooth connected scheme, as a crystal, is not zero and has only the scalars
as endomorphisms.

## Main results

* `SatakeTheory.exists_eq_sectionScalar_of_iso`: endomorphisms are scalars.
* `SatakeTheory.not_isZero_of_iso_structureSheaf`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SSet LanglandsStatement
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- **Endomorphisms of the structure sheaf** of a smooth connected scheme are scalars. -/
theorem exists_eq_sectionScalar_of_iso [IsAlgClosed k]
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [ConnectedSpace X.obj.left]
    {A : SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (e : A ≅ hoObj (Prestack.structureSheaf (schemePrestack X.obj).deRham)) (f : A ⟶ A) :
    ∃ c : k, f = sectionScalar A c := by
  let := fun Y : (smoothSeparatedFiniteType k).FullSubcategory =>
    HasDerivedCategory.standard (DModule Y.obj)
  obtain ⟨E, hE, -, -, hs, hu⟩ := exists_linear_isCrystalComparison k
  obtain ⟨i⟩ := hu X
  have := (hE X).isEquivalence
  let j : A ≅ (E X).obj _ := e ≪≫ i.symm
  obtain ⟨g, hg⟩ := (E X).map_surjective (j.inv ≫ f ≫ j.hom)
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective g
  obtain ⟨c, hc⟩ := LanglandsSatake.exists_smul_eq_of_connected g.hom
  have hg' : g = c • 𝟙 (DModule.structureSheaf X.obj) := ObjectProperty.hom_ext _ hc
  have h₁ : (DerivedCategory.singleFunctor _ 0).map g = c • 𝟙 _ :=
    (congrArg (DerivedCategory.singleFunctor _ 0).map hg').trans
      ((Functor.map_smul _ _ _).trans (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _)))
  have h : j.inv ≫ f ≫ j.hom = sectionScalar _ c :=
    hg.symm.trans ((congrArg (E X).map h₁).trans (hs X _ c))
  refine ⟨c, (cancel_epi j.inv).1 ((cancel_mono j.hom).1 ?_)⟩
  exact ((Category.assoc _ _ _).trans h).trans (((Category.comp_id _).symm.trans (congrArg
    (sectionScalar _ c ≫ ·) j.inv_hom_id.symm)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ j.hom) (sectionScalar_comp j.inv c))))

/-- **The structure sheaf** of a smooth scheme with a point is not zero. -/
theorem not_isZero_of_iso_structureSheaf (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [Nonempty X.obj.left]
    {A : SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (e : A ≅ hoObj (Prestack.structureSheaf (schemePrestack X.obj).deRham)) :
    ¬ Limits.IsZero A := fun h => by
  let := fun Y : (smoothSeparatedFiniteType k).FullSubcategory =>
    HasDerivedCategory.standard (DModule Y.obj)
  obtain ⟨E, hE, -, -, -, hu⟩ := exists_linear_isCrystalComparison k
  obtain ⟨i⟩ := hu X
  have := (hE X).isEquivalence
  have h₀ : 𝟙 ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) = 0 :=
    (E X).map_injective ((h.of_iso (i ≪≫ e.symm)).eq_of_src _ _)
  have h₁ : 𝟙 (DModule.structureSheaf X.obj) = 0 :=
    (DerivedCategory.singleFunctor _ 0).map_injective
      ((CategoryTheory.Functor.map_id _ _).trans (h₀.trans (Functor.map_zero _ _ _).symm))
  have h₂ : (1 : Γ(X.obj.left, ⊤)) = 0 := congr(($h₁).hom.val.app (.op ⊤) (1 : Γ(X.obj.left, ⊤)))
  have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero h₂

end SatakeTheory
