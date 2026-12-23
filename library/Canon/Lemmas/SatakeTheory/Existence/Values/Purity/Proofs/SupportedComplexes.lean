import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ExtendSums
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedBounds

/-!
# Complexes of D-modules supported on a closed subset

The complexes of quasi-coherent D-modules with cohomology supported off an open part are those whose
restriction to it is zero.  They are a localizing subcategory.

## Main results

* `SatakeTheory.withCohomology_dModulesOff_eq_kernel`: the restriction.
* `SatakeTheory.isLocalizing_withCohomology_dModulesOff`: the subcategory.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

/-- Complexes without cohomology are zero. -/
theorem isZero_iff_homology {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (K : DerivedCategory C) : IsZero K ↔ ∀ n, IsZero ((homologyFunctor C n).obj K) := by
  refine ⟨fun h n => (homologyFunctor C n).map_isZero h, fun h => ?_⟩
  have : K.IsLE 0 := (isLE_iff K 0).2 fun i _ => h i
  have : K.IsGE 1 := (isGE_iff K 1).2 fun i _ => h i
  exact TStructure.t.isZero K 0 1

variable {k : Type u} [Field k] {X : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule X.obj)] (U : X.obj.left.Opens)

/-- The complexes with cohomology supported off an open part are those that restrict to zero. -/
theorem withCohomology_dModulesOff_eq_kernel {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X.obj)
    [IsOpenImmersion j.left] [HasDerivedCategory.{w'} (DModule V)] :
    withCohomology (dModulesOff X j.left.opensRange) =
      (restrictQuasicoherentDModules j).mapDerivedCategory.kernel := by
  ext K
  refine Iff.trans (forall_congr' fun n => ?_) (isZero_iff_homology _).symm
  refine dModulesOff_iff_isZeroOn.trans (Iff.trans ?_ (((restrictQuasicoherentDModules
    j).mapDerivedHomologyIso n).app K).isZero_iff.symm)
  refine Iff.trans ?_ (isZero_restrictQuasicoherentDModules_iff j _).symm
  exact forall₂_congr fun W hW => subsingleton_iff_forall_eq 0

/-- The complexes with cohomology supported off an open part are a localizing subcategory. -/
theorem isLocalizing_withCohomology_dModulesOff [CharZero k] :
    (withCohomology (dModulesOff X U)).IsTriangulated ∧
      (withCohomology (dModulesOff X U)).IsClosedUnderIsomorphisms ∧
      ∀ J : Type u, (withCohomology (dModulesOff X U)).IsClosedUnderColimitsOfShape
        (Discrete J) := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have : IsNoetherian X.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.obj.hom)
  let j : V ⟶ X.obj := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : Smooth V.hom := inferInstanceAs (Smooth (U.ι ≫ X.obj.hom))
  have : IsSeparated V.hom := inferInstanceAs (IsSeparated (U.ι ≫ X.obj.hom))
  have : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (U.ι ≫ X.obj.hom))
  have : IsNoetherian V.left := isNoetherian_left_of_smooth
  let _ := HasDerivedCategory.standard (DModule V)
  have h := withCohomology_dModulesOff_eq_kernel j
  rw [show j.left.opensRange = U from U.opensRange_ι] at h
  rw [h]
  refine ⟨Triangulated.isTriangulated_kernel _, Triangulated.isClosedUnderIsomorphisms_kernel _,
    fun J => ?_⟩
  have : PreservesColimitsOfSize.{u, u} (restrictQuasicoherentDModules j) :=
    (restrictQuasicoherentDModulesAdjunction j).leftAdjoint_preservesColimits
  have := preservesColimitsOfShape_mapDerivedCategory (restrictQuasicoherentDModules j) J
  exact ⟨fun K ⟨p⟩ => (IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves
    (restrictQuasicoherentDModules j).mapDerivedCategory p.isColimit).hom_ext fun j =>
      (p.prop_diag_obj j).eq_of_src _ _)⟩

end SatakeTheory

end
