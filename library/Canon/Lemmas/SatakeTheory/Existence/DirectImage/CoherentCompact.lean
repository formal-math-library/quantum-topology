import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.BoundedImage
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyLocalObjects
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ExtendSums
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily
import Canon.Lemmas.SatakeTheory.Unique.BigModules.CoherentSubmodules

/-!
# Coherent D-modules are compact generators

Let `X` be a smooth separated Noetherian scheme over a field of characteristic zero.  On an affine
open with coordinates the operators are Noetherian of finite global dimension, so finitely generated
modules are compact in the derived category; compactness is local on a finite affine cover.  So
complexes of D-modules with bounded coherent cohomology are compact in the derived category of
quasi-coherent D-modules, and a small family of coherent modules detects its zero objects.

## Main results

* `SatakeTheory.factorsFiniteSums_of_isCoherentDModule`: compactness.
* `SatakeTheory.exists_coherent_generators`: generation.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
  DerivedGeometry DerivedGeometry.SmoothCrystals CategoryTheory.Triangulated

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

variable [X.left.IsSeparated] [IsNoetherian X.left] [HasDerivedCategory.{w} (DModule X)]

/-- Compactness of a complex of D-modules is local on affine covers. -/
theorem factorsFiniteSums_of_openSections {ι : Type*} [Finite ι] {W : ι → X.left.Opens}
    (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ x : X.left, ∃ i, x ∈ W i)
    [∀ i, HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k Γ(X.left, W i)))]
    {M : DerivedCategory (DModule X)}
    (hM : ∀ i, CompactThick.factorsFiniteSums.{u} _
      ((openSections (hW i)).mapDerivedCategory.obj M)) :
    CompactThick.factorsFiniteSums.{u} _ M := by
  have hs (i : ι) (J : Type u) : PreservesColimitsOfShape (Discrete J)
      (extendSections (hW i)).mapDerivedCategory :=
    have := preservesColimitsOfShape_extendSections (hW i) J
    preservesColimitsOfShape_mapDerivedCategory (extendSections (hW i)) J
  have (i : ι) := isIso_mapDerived_counit (openSectionsAdjunction (hW i))
  have (i : ι) : (extendSections (hW i)).mapDerivedCategory.Full :=
    (openSectionsAdjunction (hW i)).mapDerived.fullyFaithfulROfIsIsoCounit.full
  have (i : ι) : (extendSections (hW i)).mapDerivedCategory.Faithful :=
    (openSectionsAdjunction (hW i)).mapDerived.fullyFaithfulROfIsIsoCounit.faithful
  have key (N : DerivedCategory (DModule X)) (i : ι) :
      IsZero ((openSections (hW i)).mapDerivedCategory.obj N) ↔
        (((openSections (hW i)).mapHomologicalComplex _).obj
          (DerivedCategory.Q.objPreimage N)).Acyclic :=
    ((openSections (hW i)).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso N)).isZero_iff.symm.trans
        (isZero_mapDerivedCategory_iff _ _)
  refine factorsFiniteSums_of_family (fun i => (openSectionsAdjunction (hW i)).mapDerived)
    (fun N hN => ?_) (fun i j N hN => ?_) hM
  · exact ((DerivedCategory.isZero_Q_obj_iff_exactAt _).2
      (acyclic_of_openSections hW hcover fun i => (key N i).1 (hN i))).of_iso
        (DerivedCategory.Q.objObjPreimageIso N).symm
  · let L := (openSections (hW i)).mapHomologicalComplex (ComplexShape.up ℤ)
    let R := (extendSections (hW i)).mapHomologicalComplex (ComplexShape.up ℤ)
    let K := DerivedCategory.Q.objPreimage N
    let e : (extendSections (hW i)).mapDerivedCategory.obj
        ((openSections (hW i)).mapDerivedCategory.obj N) ≅
          DerivedCategory.Q.obj (R.obj (L.obj K)) :=
      (extendSections (hW i)).mapDerivedCategory.mapIso
        ((openSections (hW i)).mapDerivedCategory.mapIso
          (DerivedCategory.Q.objObjPreimageIso N).symm ≪≫
          (openSections (hW i)).mapDerivedCategoryFactors.app K) ≪≫
        (extendSections (hW i)).mapDerivedCategoryFactors.app (L.obj K)
    exact ((isZero_mapDerivedCategory_iff (openSections (hW j)) (R.obj (L.obj K))).2
      (acyclic_openSections_extendSections (hW i) (hW j) ((key N j).1 hN))).of_iso
        ((openSections (hW j)).mapDerivedCategory.mapIso e)

omit [X.left.IsSeparated] [AlgebraicGeometry.IsNoetherian X.left]
  [HasDerivedCategory.{w} (DModule X)] in
/-- Coherent D-modules have finitely generated sections. -/
theorem finite_openSections {M : DModule X} (hM : IsCoherentDModule M.obj) {W : X.left.Opens}
    (hW : IsAffineOpen W) :
    Module.Finite (differentialOperators k Γ(X.left, W)) ((openSections hW).obj M) := by
  have := hM.finite hW
  let σ := ((openOperatorsEquiv hW).toRingEquiv :
    differentialOperatorsOn X W →+* differentialOperators k Γ(X.left, W))
  exact Module.Finite.of_surjective (σ := σ)
    ({ toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun a m => by
        let m' : M.obj.val.obj (op W) := m
        exact (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op W) => P • m')
          ((openOperatorsEquiv hW).symm_apply_apply a)).symm } :
      sectionsModule X M.obj W →ₛₗ[σ] (openSections hW).obj M) Function.surjective_id

/-- **Coherent D-modules are compact.** -/
theorem factorsFiniteSums_single_of_isCoherentDModule {M : DModule X}
    (hM : IsCoherentDModule M.obj) :
    CompactThick.factorsFiniteSums.{u} _ ((DerivedCategory.singleFunctor (DModule X) 0).obj M) := by
  choose U hxU hU n c using exists_isAffineOpen_coordinateSystem (X := X)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  have := fun i : t => (DerivedCategory.nonempty_hasDerivedCategory.{u}
    (ModuleCat.{u} (differentialOperators k Γ(X.left, U i)))).some
  refine factorsFiniteSums_of_openSections (ι := t) (fun i => hU i) (fun x => ?_) fun i => ?_
  · obtain ⟨y, hy, hx⟩ : ∃ y ∈ t, x ∈ (U y : Set X.left) := by simpa using ht (Set.mem_univ x)
    exact ⟨⟨y, hy⟩, hx⟩
  · refine (CompactThick.factorsFiniteSums.{u} _).prop_of_iso
      (((openSections (hU i)).mapDerivedCategorySingleFunctor 0).app M).symm ?_
    have := finite_openSections hM (hU i)
    have := ClassicalLanglands.smooth_sections (k := k) (hU i)
    exact (c i).some.factorsFiniteSums_single ((openSections (hU i)).obj M)

/-- The coherent D-modules. -/
abbrev coherentDModules (X : Over (Spec (CommRingCat.of k))) : ObjectProperty (DModule X) :=
  (IsCoherentDModule (X := X)).inverseImage (isQuasicoherentDModule X).ι

omit [X.left.IsSeparated] [AlgebraicGeometry.IsNoetherian X.left]
  [HasDerivedCategory.{w} (DModule X)] in
instance : (coherentDModules X).IsClosedUnderSubobjects where
  prop_of_mono {A _} f _ h := h.of_mono ((isQuasicoherentDModule X).ι.map f) A.property

/-- **Complexes with bounded coherent cohomology are compact.** -/
theorem factorsFiniteSums_of_isCoherentDModule {K : DerivedCategory (DModule X)}
    (hK : DerivedCategory.boundedHomologyIn (coherentDModules X) K) :
    CompactThick.factorsFiniteSums.{u} _ K :=
  FurtherTheory.prop_of_bounded _ hK.1 fun p =>
    factorsFiniteSums_single_of_isCoherentDModule (hK.2 p)

omit [X.left.IsSeparated] in
/-- **A small family of coherent D-modules detects zero objects.** -/
theorem exists_coherent_generators : HasGenerators.{w, u} (coherentDModules X) := by
  obtain ⟨ι, F, hF, hdet⟩ := exists_small_family_of_mono.{u} (coherentDModules X)
  refine ⟨ι, F, hF, fun K hK => ?_⟩
  let K₀ := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  refine ((DerivedCategory.isZero_Q_obj_iff_exactAt K₀).2 fun n => ?_).of_iso e.symm
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  by_contra h
  have hπ : (K₀.homologyπ n).hom ≠ 0 := fun h0 =>
    h (IsZero.of_epi_eq_zero (K₀.homologyπ n) (InducedCategory.hom_ext h0))
  obtain ⟨N, i, -, hN, hi⟩ := exists_isCoherentDModule_comp_ne_zero (K₀.cycles n).property hπ
  let i' : (⟨N, hN.1⟩ : DModule X) ⟶ K₀.cycles n := ObjectProperty.homMk i
  obtain ⟨j, a, ha⟩ := hdet (i' ≫ K₀.homologyπ n) hN fun h0 => hi (congrArg (·.hom) h0)
  obtain ⟨f, hf⟩ := exists_single_hom_ne_zero K₀ n (a ≫ i')
    (by rwa [Category.assoc])
  exact hf ((cancel_mono e.hom).1 ((hK j (-n) (f ≫ e.hom)).trans zero_comp.symm))

end SatakeTheory

end
