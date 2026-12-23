import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorSingle
import Canon.Lemmas.EtaleDuality.DualSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.CoreflectionFunctor
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RepresentedMaps
import Canon.Lemmas.WeightDuality.InducedRestriction

/-!
# The sheaves `Ext^j` on small étale sites

Let `κ` be a field, and let `M` be a sheaf of `κ`-modules on a quotient stack that is compatible
with inverse images. The restriction of the sheaf `Ext^j(M, L)` to the small étale site of a scheme
over the stack is the cohomology sheaf in degree `j` of the internal Hom of the restrictions. For
the constant sheaf `L` it is the cohomology sheaf of the dual.

## Main results

* `WeightDuality.nonempty_lisseToSmall_extSheaf_iso`: the sheaves `Ext^j(M, L)`.
* `WeightDuality.nonempty_lisseToSmall_dual_iso`: the sheaves `Ext^j(M, κ)`.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open WebsterWilliamson QuotientStack EtaleDuality DerivedCategory
open StatementNotions.WebsterWilliamson ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace WeightDuality

attribute [local instance] EtaleDuality.hasDerivedCategory Sheaf.monoidalCategory
  Sheaf.symmetricCategory EtaleDuality.derivedMonoidal

section

variable {κ : Type} [Field κ] {X : Scheme.{0}} (N : EtaleSheaf κ X)

instance : PreservesFiniteLimits (tensorRight N) :=
  preservesFiniteLimits_of_preservesMonomorphisms _

/-- The cohomology sheaves of the dual, as those of the internal Hom to the constant sheaf. -/
theorem nonempty_homology_ihom_iso {L : EtaleComplex κ X}
    (i : L ≅ (Plus.singleFunctor _ 0).obj (𝟙_ (EtaleSheaf κ X))) (j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj ((ihom ((singleFunctor _ 0).obj N)).obj L.obj) ≅
      dualSheaf j N) :=
  ⟨(homologyFunctor _ j).mapIso ((ihom _).mapIso
    (Plus.ι.mapIso i ≪≫ (DerivedTensor.unitIso (EtaleSheaf κ X)).symm))⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {p : LisseEtale S F}

/-- The restriction of the constant sheaf to a small étale site is constant. -/
theorem nonempty_lisseToSmall_constantSheaf_iso (R : Type) [CommRing R] :
    Nonempty ((lisseToSmall p R).obj ((constantSheaf _ (ModuleCat.{0} R)).obj (.of R R)) ≅
      𝟙_ (EtaleSheaf R p.spectrum)) := by
  let e := AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let P (C : Type 1) [Category.{0} C] : Cᵒᵖ ⥤ ModuleCat.{0} R := (Functor.const _).obj (.of R R)
  exact ⟨e.functor.mapIso (((sheafifyInverseImageIso R (smallToLisse p) _
      (lisseEtaleTopology S F)).app (P _)).symm ≪≫ (sheafifyAffineIso R p.spectrum).app (P _)) ≪≫
    e.counitIso.app _ ≪≫ (Functor.Monoidal.εIso (presheafToSheaf _ _)).symm⟩

variable {κ : Type} [Field κ]
  [HasDerivedCategory.{1} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ))]
  [LocallySmall.{0} (Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ)))]
  {M : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ)} (hM : IsCartesian S F κ M)

include hM

/-- The restriction of the sheaf `Ext^j(M, L)` to a small étale site. -/
theorem nonempty_lisseToSmall_extSheaf_iso
    (L : Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} κ))) (j : ℤ) :
    Nonempty ((lisseToSmall p κ).obj
        (((extSheaf _ κ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj L) ≅
      (homologyFunctor _ j).obj ((ihom ((singleFunctor _ 0).obj ((lisseToSmall p κ).obj M))).obj
        ((lisseToSmall p κ).mapDerivedPlus.obj L).obj)) := by
  let N := (lisseToSmall p κ).obj M
  have : LocallySmall.{0} (EtaleSheaf κ p.spectrum) := IsGrothendieckAbelian.locallySmall
  let adj := DerivedTensor.tensorSingleAdj.{0} N
  have := linear_rightAdjoint κ adj
  have := adj.right_adjoint_additive
  let := adj.rightAdjointCommShift ℤ
  obtain ⟨i⟩ := nonempty_restriction_mapsSheaf_iso (K := lisseEtaleTopology S F)
    bijective_linearSection map_linearSection (linearTensorExtensionIso (p := p) hM)
      ((adj.comp (smallToLisseAdj p κ).derivedPlus).ofNatIsoLeft
        ((tensorRight N).mapDerivedPlusComp (smallToLisseSheaf p κ)).symm) (L⟦j⟧)
  let H := Plus.homologyFunctor (EtaleSheaf κ p.spectrum)
  let I := DerivedTensor.singleInternalHom.{0} N
  let c := (H 0).mapIso (I.mapIso ((rightDerivedExactIso (lisseToSmall p κ)).app (L⟦j⟧) ≪≫
      ((lisseToSmall p κ).mapDerivedPlus.commShiftIso j).app L) ≪≫ (I.commShiftIso j).app _) ≪≫
    ((H 0).shiftIso j 0 j (add_zero j)).app _
  rw [extSheaf_obj_obj, ← DerivedTensor.homology_singleInternalHom.{0}]
  exact ⟨(AffineEtale.sheafEquiv p.spectrum _).functor.mapIso i ≪≫
    (AffineEtale.sheafEquiv p.spectrum _).counitIso.app _ ≪≫ c⟩

/-- The restriction of the sheaf `Ext^j(M, κ)` to a small étale site is the cohomology sheaf of the
dual of the restriction of `M`. -/
theorem nonempty_lisseToSmall_dual_iso (j : ℤ) :
    Nonempty ((lisseToSmall p κ).obj
        (((extSheaf _ κ j).obj (op ((Plus.singleFunctor _ 0).obj M))).obj
          ((Plus.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} κ)).obj (.of κ κ)))) ≅
      dualSheaf j ((lisseToSmall p κ).obj M)) := by
  obtain ⟨i⟩ := nonempty_lisseToSmall_extSheaf_iso (p := p) hM
    ((Plus.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} κ)).obj (.of κ κ))) j
  obtain ⟨u⟩ := nonempty_lisseToSmall_constantSheaf_iso (p := p) κ
  obtain ⟨c⟩ := nonempty_homology_ihom_iso ((lisseToSmall p κ).obj M)
    ((singlePlusIso (lisseToSmall p κ)).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso u) j
  exact ⟨i ≪≫ c⟩

end WeightDuality
