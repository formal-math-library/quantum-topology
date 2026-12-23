import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.FibreFamily
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.AffinePointSections

/-!
# K-flatness of sections over an affine open

The sections over an affine open of a K-flat complex of D-modules are K-flat over the functions,
so augmentations of their fibres at points are quasi-isomorphisms.

## Main results

* `SatakeTheory.SmoothCrystalsLight.quasiIso_fibreAugmentation_openSections`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra SmoothCrystals.functionsModule

section Fibres

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- A complex over the operators, over the functions. -/
abbrev functionsComplexOf (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((ModuleCat.restrictScalars.{u} (functionsHom k R)).mapHomologicalComplex _).obj L

/-- A quasi-isomorphism of complexes that are K-flat over the functions gives one of fibres. -/
theorem quasiIso_fibreComplexMap_of_isKFlat (z : ClassicalPoint k R)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (hL : (functionsComplexOf L).IsKFlat) (hL' : (functionsComplexOf L').IsKFlat) (u : L ⟶ L')
    [QuasiIso u] : QuasiIso (fibreComplexMap z u) := by
  let G := ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R)
    (functionsHom k R)
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)), T.Exact →
      (T.map G).Exact) ↔ (PreservesFiniteLimits G ∧ PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  have hG := hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  have : PreservesFiniteLimits G := hG.1
  have : PreservesFiniteColimits G := hG.2
  have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map u) := inferInstance
  have h : QuasiIso (((G ⋙ ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map u) :=
    CochainComplex.IsKFlat.quasiIso_extendScalars z.pt.toRingHom hL hL'
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map u)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreComplexIso z L) (fibreComplexIso z L')
    (fibreComplexIso_naturality z u).symm)).1 h

end Fibres

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : IsAffineOpen W)

/-- The sections over the open of a K-flat complex of D-modules, over the functions, are those of
the underlying complex. -/
def openSectionsFunctionsIso (K : (isKFlatDModuleComplex X).FullSubcategory) :
    functionsComplexOf ((openSectionsComplex hW).obj K) ≅
      Scheme.sectionsComplex ((forgetActionComplex X).obj K.obj) W :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (openSectionsUnderlyingIso hW).app (((fromKFlat X).obj K).X n))
    fun i j _ => ((openSectionsUnderlyingIso hW).hom.naturality (((fromKFlat X).obj K).d i j)).symm

/-- **The sections of a K-flat complex of D-modules are K-flat over the functions.** -/
theorem isKFlat_openSectionsComplex (K : (isKFlatDModuleComplex X).FullSubcategory) :
    (functionsComplexOf ((openSectionsComplex hW).obj K)).IsKFlat :=
  (K.property.2 W hW).of_iso (openSectionsFunctionsIso hW K).symm

variable [Smooth X.hom]

/-- At every point of the functions the semifree resolution of the sections of a K-flat complex
gives a quasi-isomorphism of fibres. -/
theorem quasiIso_fibreAugmentation_openSections
    (p : ClassicalPoint k Γ(X.left, W) × (isKFlatDModuleComplex X).FullSubcategory) :
    QuasiIso (fibreAugmentation
      ((p.1, (openSectionsComplex hW).obj p.2) : ClassicalPoint k Γ(X.left, W) × _)) := by
  have := smooth_functions (k := k) hW
  let S := CochainComplex.SemifreeResolution.functor (differentialOperators k Γ(X.left, W))
  let L := (openSectionsComplex hW).obj p.2
  have : CochainComplex.IsKProjective (S.obj L) :=
    CochainComplex.SemifreeResolution.isKProjective_complex L
  have : Module.Projective Γ(X.left, W)
      ((ModuleCat.restrictScalars (functionsHom k Γ(X.left, W))).obj (ModuleCat.of
        (differentialOperators k Γ(X.left, W)) (differentialOperators k Γ(X.left, W)))) :=
    Module.Projective.of_equiv (operatorsEquiv k Γ(X.left, W))
  have := ModuleCat.isKProjective_restrictScalars (functionsHom k Γ(X.left, W)) (S.obj L)
  have : QuasiIso ((CochainComplex.SemifreeResolution.augmentation
      (differentialOperators k Γ(X.left, W))).app L) :=
    CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ L
  exact quasiIso_fibreComplexMap_of_isKFlat p.1 (CochainComplex.isKFlat_of_isKProjective _)
    (isKFlat_openSectionsComplex hW p.2) _

end SatakeTheory.RankOne.SmoothCrystalsLight

end
