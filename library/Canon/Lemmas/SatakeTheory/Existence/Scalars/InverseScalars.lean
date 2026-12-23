import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars

/-!
# Inverses of restriction keep multiplication by scalars

Restriction of sections of the family of modules along a map of spaces keeps multiplication by
scalars.  So does an inverse of restriction, since multiplication by a scalar is natural.

## Main definitions

* `SatakeTheory.KeepsScalars`: functors between sections that keep multiplication by scalars.

## Main results

* `SatakeTheory.keepsScalars_inverse`: inverses of restriction.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral DerivedGeometry
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A functor with an inverse that keeps natural endomorphisms keeps them. -/
theorem map_eq_of_inverse {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {R : B ⥤ A}
    [F.IsEquivalence] (θ : F ⋙ R ≅ 𝟭 A) {σ : ∀ x : A, x ⟶ x} {τ : ∀ y : B, y ⟶ y}
    (hσ : ∀ {x y : A} (f : x ⟶ y), σ x ≫ f = f ≫ σ y) (hR : ∀ y, R.map (τ y) = σ (R.obj y))
    (x : A) : F.map (σ x) = τ (F.obj x) := by
  have : (F ⋙ R).IsEquivalence := Functor.isEquivalence_of_iso θ.symm
  have : R.IsEquivalence := Functor.isEquivalence_of_comp_left F R
  refine R.map_injective ((cancel_mono (θ.hom.app x)).1 ?_)
  rw [hR]
  exact (θ.hom.naturality (σ x)).trans (hσ (θ.hom.app x)).symm

variable {k : Type u} [CommRing k] {K K' : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  {a' : K' ⟶ DGAlgebra k} {f : K' ⟶ K}

/-- A functor between the sections of modules on two spaces **keeps multiplication by scalars**. -/
def KeepsScalars {F : sectionsOn (moduleFamilyProj k) a ⟶ sectionsOn (moduleFamilyProj k) a'}
    (hF : F ≫ coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1}) =
      coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : Prop :=
  ∀ M (c : k), (mapHomotopyCategory ((truncation 2).map (InfinityCat.underlyingMap F hF))).map
    (sectionScalar M c) = sectionScalar _ c

/-- **Inverses of restriction keep multiplication by scalars.** -/
theorem keepsScalars_inverse (hf : f ≫ a = a') [Quasicategory (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a' ▷ NFin.{u + 1})) : SSet.{u + 1})]
    (hf' : f ▷ NFin.{u + 1} ≫ a ▷ NFin.{u + 1} = a' ▷ NFin.{u + 1})
    {G : sectionsOn (moduleFamilyProj k) a' ⟶ sectionsOn (moduleFamilyProj k) a}
    (hG : G ≫ coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}) =
      coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1}))
    (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
    (hGR : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (a' ▷ NFin.{u + 1})) (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) f hf') (𝟙 _)) :
    KeepsScalars hG := by
  intro M c
  let T := coCartesianSectionsRestrictTo (moduleFamilyProj k) f hf'
  have hT : T ≫ coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1}) =
      coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}) :=
    coCartesianSectionsRestrictTo_proj _ _
  have hT' : T = sectionsPullback (moduleFamilyProj k) f hf :=
    (cancel_mono (coCartesianSections _ _).ι).1
      ((coCartesianSectionsRestrictTo_ι _ _).trans (sectionsPullback_ι _ _ _).symm)
  have hp : (G ≫ T) ≫ coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1}) =
      coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1}) :=
    (Category.assoc _ _ _).trans ((congrArg (G ≫ ·) hT).trans hG)
  obtain ⟨i⟩ := (hGR.fibreMap (hF := hp) (hG := Category.id_comp _)
    (NFin.pt 1)).nonempty_iso_hoFunctor
  have : (mapHomotopyCategory ((truncation 2).map
    (InfinityCat.underlyingMap G hG))).IsEquivalence := isEquivalence_hoFunctor_map hGe
  let θ : mapHomotopyCategory ((truncation 2).map (InfinityCat.underlyingMap G hG)) ⋙
      mapHomotopyCategory ((truncation 2).map (InfinityCat.underlyingMap T hT)) ≅ 𝟭 _ :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (InfinityCat.underlyingMap G hG)
      (InfinityCat.underlyingMap T hT))).symm ≪≫ i ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
  exact map_eq_of_inverse θ (fun f => sectionScalar_comp f c) (τ := fun M => sectionScalar M c)
    (fun M => map_sectionScalar ((InfinityCat.underlyingMap_ι T hT).trans
      (congrArg ((underlying _).ι ≫ ·) hT')) M c) M

end SatakeTheory

end
