import Canon.Lemmas.InfinityCat.RelativeNerveConstantSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.CorepresentedSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Models
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transport

/-!
# Sections of an affine prestack are constant over semifree algebras

The semifree algebras have the ground ring as initial object, so a section of the affine prestack
of a semifree algebra `R` agrees up to homotopy, along every diagram of semifree algebras, with
the constants of one point `R → k`.

## Main definitions and results

* `DerivedGeometry.SemifreeIndex`, `DerivedGeometry.semifreeIndexFamily`.
* `DerivedGeometry.Prestack.exists_constantSections_mk_eq`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
  InfinityCat.RelativeNerve
open CoherentNerve (vertexOf nerveToCoherent)
open SatakeTheory.RankOne.CoherentNerve (homsFrom)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The semifree algebras, as a small category one universe up. -/
abbrev SemifreeIndex : Type (u + 1) :=
  AsSmall.{u + 1} (ObjectProperty.FullSubcategory fun A : CommDGAlgCat.{u} k => IsSemifree A)

/-- The semifree algebras, in their simplicial category. -/
def semifreeIndexFamily : SemifreeIndex k ⥤ (semifreeAlgebras k).Obj :=
  AsSmall.down ⋙ RanContractible.semifreeFamily (ObjectProperty.ι _) fun A => A.property

/-- The ground ring among the semifree algebras. -/
def groundIndex : SemifreeIndex k :=
  AsSmall.up.obj ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- The ground ring is initial. -/
def isInitialGroundIndex : IsInitial (groundIndex k) :=
  IsInitial.ofUniqueHom (fun _ => ⟨ObjectProperty.homMk (fromGround _)⟩)
    fun _ _ => ULift.ext _ _ (ObjectProperty.hom_ext _ (groundAlgebra_hom_ext _ _))

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {k} [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT in
/-- **A section is homotopic to the constants of a point of the ground ring.** -/
theorem exists_constantSections_mk_eq (R : (semifreeAlgebras k).Obj)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Spec ((toAnimated k).app _ (CoherentNerve.vertexOf R))).obj) :
    ∃ (Φ : Export.relativeNerve (semifreeIndexFamily k ⋙ homsFrom R) ⟶
        Limits.pullback (Spec ((toAnimated k).app _ (CoherentNerve.vertexOf R))).proj
          (nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k))
      (hΦ : Φ ≫ Limits.pullback.snd _ _ = Export.relativeNerve.proj _),
      (∀ {K : SSet.{u + 1}} (q : K ⟶ nerve (SemifreeIndex k)),
        HigherCat.IsWeakEquivalence (mapOver.postcomp q Φ hΦ)) ∧
      ∃ u : ((semifreeIndexFamily k ⋙ homsFrom R).obj (groundIndex k)) _⦋0⦌,
        ∀ {K : SSet.{u + 1}} (q : K ⟶ nerve (SemifreeIndex k)),
          SSet.π₀.mk ((constantSectionsOn (initialConstant _ (isInitialGroundIndex k)) q ≫
              mapOver.postcomp q Φ hΦ ≫
              (mapOverIsoOfIsPullback (IsPullback.of_hasPullback _ _) q).hom).app _ u) =
            SSet.π₀.mk (sectionCylinderPoint σ
              (q ≫ nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, hΦ, hw⟩ := exists_corepresentedSections hT R (semifreeIndexFamily k)
  have hK : ∀ i, SSet.KanComplex ((semifreeIndexFamily k ⋙ homsFrom R).obj i) := fun i =>
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms ((semifreeIndexFamily k).obj i).1
      R.2)
  let M {K : SSet.{u + 1}} (q : K ⟶ nerve (SemifreeIndex k)) :=
    constantSectionsOn (initialConstant _ (isInitialGroundIndex k)) q ≫
      mapOver.postcomp q Φ hΦ ≫ (mapOverIsoOfIsPullback (IsPullback.of_hasPullback _ _) q).hom
  have hM : HigherCat.IsWeakEquivalence (M (𝟙 _)) :=
    (isWeakEquivalence_constantSectionsOn_initial _ (isInitialGroundIndex k) hK).comp
      ((hw _).comp (HigherCat.isWeakEquivalence_of_isIso _))
  obtain ⟨a, ha⟩ := hM.bijective_mapπ₀.2 (SSet.π₀.mk (sectionCylinderPoint σ
    (𝟙 _ ≫ nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k)))
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Φ, hΦ, hw, u, fun {K} q => ?_⟩
  let j := mapOver.precomp (q := (Spec ((toAnimated k).app _ (CoherentNerve.vertexOf R))).proj) q
    (show q ≫ 𝟙 _ ≫ nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k =
      q ≫ nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k by rw [Category.id_comp])
  have e : M q = M (𝟙 _) ≫ j := by
    simp only [M, j, Category.assoc]
    rw [← mapOverIsoOfIsPullback_precomp _ q (Category.comp_id q),
      reassoc_of% mapOver.postcomp_precomp]
    exact (congrArg (· ≫ mapOver.postcomp q Φ hΦ ≫
      (mapOverIsoOfIsPullback (IsPullback.of_hasPullback _ _) q).hom)
        (constantSectionsOn_precomp _ _ q (Category.comp_id q)).symm).trans (Category.assoc _ _ _)
  change SSet.π₀.mk ((M q).app _ u) = _
  rw [← SSet.mapπ₀_mk, e, SSet.mapπ₀_comp_apply]
  refine (congrArg _ ha).trans ?_
  rw [SSet.mapπ₀_mk]
  exact congrArg _ (precomp_sectionCylinderPoint σ q _)

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
