import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeTransport
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineSheafification

/-!
# Modules over the resolution of an algebra localise complexes on its spectrum

The category of K-flat complexes of quasi-coherent sheaves on the spectrum of an algebra, sent by
global sections and semifree replacement to the fibre of the family of modules over the resolved
algebra and one position, is localised there at the quasi-isomorphisms.

## Main results

* `DerivedGeometry.isLocalizationAt_affineComplexes`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry InfinityCat SSet CobordismGeneral.Localisation

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

attribute [local instance] Scheme.functionsAlgebraStructure

variable {k : Type u} [Field k] [CharZero k] (R : CommAlgCat.{u} k)

/-- The localisation of semifree modules, to the fibre over the resolution. -/
abbrev toResolvedFibre : nerve (SemifreeModuleCat (affineResolved R).1.obj) ⟶
    (fibre (moduleFamilyProj k) (modulePoint (affineResolved R)) : SSet.{u + 1}) :=
  (nerveMap (moduleFunctor (affineResolved R)) ≫
    CoherentNerve.ofNerve (semifreeModules (affineResolved R)).Obj) ≫
      (semifreeFibreIso (affineResolved R)).hom

/-- The semifree modules localise to the fibre. -/
theorem isLocalizationAt_toResolvedFibre :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (affineResolved R).1.obj))
      (toResolvedFibre R) := by
  have := quasicategory_semifreeModulesNerve (affineResolved R)
  have : Quasicategory
      (fibre (moduleFamilyProj k) (modulePoint (affineResolved R)) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso (semifreeFibreIso (affineResolved R))
  exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeModules _)
    (isEquivalence_of_isIso (semifreeFibreIso (affineResolved R)).hom)

/-- The quasi-isomorphisms between K-flat complexes with quasi-coherent cohomology. -/
theorem kFlatQuasiIso_of_quasiIso (Z : Scheme.{u}) {K L : Z.isKFlatQuasicoherent.FullSubcategory}
    (f : K ⟶ L) (hf : QuasiIso f.hom) : Z.kFlatQuasiIso f :=
  hf

/-- The semifree modules of sections localise the complexes on the spectrum. -/
theorem isLocalizationAt_affineResolution :
    IsLocalizationAt (nerveEdges (Scheme.kFlatQuasiIso ((affineSchemes k).obj R).unop.obj.left))
      (nerveMap (affineResolution R) ≫ toResolvedFibre R) := by
  have := quasicategory_semifreeModulesNerve (affineResolved R)
  have : Quasicategory
      (fibre (moduleFamilyProj k) (modulePoint (affineResolved R)) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso (semifreeFibreIso (affineResolved R))
  have hloc := isLocalizationAt_toResolvedFibre R
  obtain ⟨D, i, hD, hi⟩ := InfinityCat.exists_isLocalizationAt
    (nerveEdges (Scheme.kFlatQuasiIso ((affineSchemes k).obj R).unop.obj.left))
  have : Quasicategory D := hD
  obtain ⟨counit, hcounit⟩ := exists_sheafifiedResolutionCounit R
  obtain ⟨unit, hunit⟩ := exists_toSheafifiedSections R
  have hA : NatEquiv (nerveMap (affineResolution R ⋙ affineSheafification R) ≫ i) i :=
    natEquiv_nerveMap_comp_of_app (G := 𝟭 _) hi.1 counit
      fun K => kFlatQuasiIso_of_quasiIso _ _ (hcounit K)
  let Res := DGModule.resolutionFunctor (affineResolved R).1.obj
  have hc := fun M => quasiIsomorphisms_resolvedCounit_app (R := (affineResolved R).1) M
  have h₁ : NatEquiv (nerveMap (inducedFunctor SemifreeModule.toDGModule ⋙ Res) ≫ toResolvedFibre R)
      (toResolvedFibre R) :=
    natEquiv_nerveMap_comp_of_app (G := 𝟭 _) hloc.1 (resolvedCounit (affineResolved R).1) hc
  have h₂ : NatEquiv
      (nerveMap (inducedFunctor SemifreeModule.toDGModule ⋙ Res) ≫ toResolvedFibre R)
      (nerveMap ((affineSheafification R ⋙ resolvedSections R) ⋙ Res) ≫ toResolvedFibre R) :=
    natEquiv_nerveMap_comp_of_app hloc.1 (Functor.whiskerRight unit Res)
      fun M => DGModule.quasiIsomorphisms_resolutionFunctor_map (hunit M)
  have h₃ : NatEquiv
      (nerveMap ((affineSheafification R ⋙ affineResolution R ⋙
        inducedFunctor SemifreeModule.toDGModule) ⋙ Res) ≫ toResolvedFibre R)
      (nerveMap ((affineSheafification R ⋙ resolvedSections R) ⋙ Res) ≫ toResolvedFibre R) :=
    natEquiv_nerveMap_comp_of_app hloc.1
      (Functor.whiskerRight
        (Functor.whiskerLeft (affineSheafification R) (toResolvedSections R)) Res)
      fun M => DGModule.quasiIsomorphisms_resolutionFunctor_map
        (quasiIsomorphisms_toAffineSections ((affineSheafification R).obj M))
  have h₄ : NatEquiv
      (nerveMap ((affineSheafification R ⋙ affineResolution R ⋙
        inducedFunctor SemifreeModule.toDGModule) ⋙ Res) ≫ toResolvedFibre R)
      (nerveMap (affineSheafification R ⋙ affineResolution R) ≫ toResolvedFibre R) :=
    natEquiv_nerveMap_comp_of_app hloc.1
      (Functor.whiskerLeft (affineSheafification R ⋙ affineResolution R)
          (resolvedCounit (affineResolved R).1) :
        (affineSheafification R ⋙ affineResolution R ⋙
          inducedFunctor SemifreeModule.toDGModule) ⋙ Res ⟶
            affineSheafification R ⋙ affineResolution R)
      fun M => hc ((affineSheafification R ⋙ affineResolution R).obj M)
  have hB : NatEquiv (nerveMap (affineSheafification R ⋙ affineResolution R) ≫ toResolvedFibre R)
      (toResolvedFibre R) :=
    natEquiv_trans (natEquiv_symm h₄) (natEquiv_trans h₃ (natEquiv_trans (natEquiv_symm h₂) h₁))
  obtain ⟨e, he, hie⟩ := exists_isEquivalence_of_inverse_functors hi hloc
    (affineResolution R) (affineSheafification R)
    (fun K L φ (hφ : QuasiIso φ.hom) => quasiIsomorphisms_affineResolution_map φ)
    (fun M N f hf => kFlatQuasiIso_of_quasiIso _ _ (quasiIso_affineSheafification_map f hf)) hA hB
  exact isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory _›
    (isLocalizationAt_comp_of_isEquivalence hi he) hie

/-- **The complexes on a spectrum localise to the fibre of the family of modules.** -/
theorem isLocalizationAt_affineComplexes
    (ℓ : nerve (Scheme.isKFlatQuasicoherent
        ((affineSchemes k).obj R).unop.obj.left).FullSubcategory ⟶
      (fibre (moduleFamilyProj k) (((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}).app _
        (nerveEquiv.symm (R, FinPtd.of.{u + 1} 1))) : SSet.{u + 1}))
    (hℓ : ℓ ≫ (fibre (moduleFamilyProj k) _).ι =
      affineFamily (affineComplexes R) _ (affineComplexes_proj R)) :
    IsLocalizationAt
      (nerveEdges (Scheme.kFlatQuasiIso ((affineSchemes k).obj R).unop.obj.left)) ℓ := by
  have hp : ((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}).app (op ⦋0⦌)
      (show _ from nerveEquiv.symm (R, FinPtd.of.{u + 1} 1)) = modulePoint (affineResolved R) :=
    Prod.ext (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)) (ComposableArrows.ext₀ rfl)
  revert ℓ
  rw [hp]
  intro ℓ hℓ
  have h : ℓ = nerveMap (affineResolution R) ≫ toResolvedFibre R := by
    rw [← cancel_mono (fibre (moduleFamilyProj k) (modulePoint (affineResolved R))).ι, hℓ,
      affineFamily_affineComplexes]
    simp only [Category.assoc, semifreeFibreIso_hom_ι]
  exact h ▸ isLocalizationAt_affineResolution R

end SatakeTheory.RankOne.DerivedGeometry

end
