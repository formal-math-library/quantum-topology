import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm

/-!
# Degrees of holonomic complexes under smooth inverse images and on covers

On bounded complexes with holonomic cohomology the extraordinary inverse image along a map smooth
of relative dimension `d` shifts degrees by `-d`, the direct image along a closed immersion keeps
them, and bounds on degrees are detected on the members of an open cover.

## Main results

* `LanglandsSatake.isGE_holPull_of_smooth`, `LanglandsSatake.isLE_holPull_of_smooth`
* `LanglandsSatake.isGE_holPush_of_closedImmersion`, `LanglandsSatake.isLE_holPush_of_closedImmersion`
* `LanglandsSatake.isGE_of_cover`, `LanglandsSatake.isLE_of_cover`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}

omit [IsAlgClosed k] in
/-- A module placed in degree zero goes to degree `-d`. -/
theorem isGE_isLE_shriekPullback_smooth (f : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)) :
    ((shriekPullback f.hom).obj ((singleFunctor _ 0).obj M)).IsGE (-d) ∧
      ((shriekPullback f.hom).obj ((singleFunctor _ 0).obj M)).IsLE (-d) := by
  have := Y.property.1
  have := X.property.1
  have := X.property.2.2
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d f.hom.left
  let e := (shriekPullbackSmoothIso f.hom d).app ((singleFunctor _ 0).obj M) ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso ((derivedInverseImageSingleIso f.hom 0).app M)
  let N := (singleFunctor _ 0).obj ((transferBimodule f.hom).sheafTensorOnSheaves.obj M)
  have h₁ := TStructure.t.isGE_shift N 0 (d : ℤ) (-d) (by omega)
  have h₂ := TStructure.t.isLE_shift N 0 (d : ℤ) (-d) (by omega)
  exact ⟨@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm _ h₁,
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ e.symm _ h₂⟩

omit [IsAlgClosed k] in
/-- **Lower bounds along a smooth map.** -/
theorem isGE_holPull_of_smooth (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.hom.left]
    (M : Hol.{w} Y) (n : ℤ) (h : M.obj.IsGE n) : ((P.holPull f).obj M).obj.IsGE (n + -d) := by
  obtain ⟨⟨-, b, hb⟩, hM⟩ := M.property
  have : (IsHolonomicDModule (X := Y.obj)).IsClosedUnderIsomorphisms := inferInstance
  exact isGE_obj_of_single (shriekPullback f.hom) IsHolonomicDModule
    (fun N _ => (isGE_isLE_shriekPullback_smooth f d N).1) h hb hM

omit [IsAlgClosed k] in
/-- **Upper bounds along a smooth map.** -/
theorem isLE_holPull_of_smooth (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.hom.left]
    (M : Hol.{w} Y) (n : ℤ) (h : M.obj.IsLE n) : ((P.holPull f).obj M).obj.IsLE (n + -d) := by
  obtain ⟨⟨⟨a, ha⟩, -⟩, hM⟩ := M.property
  exact isLE_obj_of_single (shriekPullback f.hom) IsHolonomicDModule
    (fun N _ => (isGE_isLE_shriekPullback_smooth f d N).2) ha h hM

omit [IsAlgClosed k] in
/-- **Lower bounds along a closed immersion.** -/
theorem isGE_holPush_of_closedImmersion (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (M : Hol.{w} X) (n : ℤ) (h : M.obj.IsGE n) : ((P.holPush g).obj M).obj.IsGE (n + 0) := by
  obtain ⟨⟨-, b, hb⟩, hM⟩ := M.property
  exact isGE_obj_of_single (directImage g.hom) IsHolonomicDModule
    (fun N hN => (isGE_isLE_directImage_closedImmersion g hN).1) h hb hM

omit [IsAlgClosed k] in
/-- **Upper bounds along a closed immersion.** -/
theorem isLE_holPush_of_closedImmersion (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (M : Hol.{w} X) (n : ℤ) (h : M.obj.IsLE n) : ((P.holPush g).obj M).obj.IsLE (n + 0) := by
  obtain ⟨⟨⟨a, ha⟩, -⟩, hM⟩ := M.property
  exact isLE_obj_of_single (directImage g.hom) IsHolonomicDModule
    (fun N hN => (isGE_isLE_directImage_closedImmersion g hN).2) ha h hM

variable (I : HolonomicInputs P)

include I in
/-- A cohomology module that vanishes on the members of a cover is zero. -/
theorem isZero_homology_of_cover {κ : Type*} (U : κ → Y.obj.left.Opens)
    (hU : ∀ p, ∃ i, p ∈ U i) (M : Hol.{w} Y) (n : ℤ)
    (h : ∀ i, IsZero ((homologyFunctor _ n).obj
      ((P.holPull (openInclusion Y (U i))).obj M).obj)) :
    IsZero ((homologyFunctor _ n).obj M.obj) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hM⟩ := M.property
  let Hn := (homologyFunctor _ n).obj M.obj
  have hHol : holonomicComplexes Y.obj ((singleFunctor _ 0).obj Hn) :=
    ClassicalLanglands.ProperComparison.holonomicComplexes_single _ (hM n)
  have hz : IsZero (⟨_, hHol⟩ : Hol.{w} Y) := by
    refine I.operations.isZero_of_cover U hU fun i => ?_
    refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _ ?_
    have h₁ := isGE_isLE_shriekPullback_openInclusion Y (U i) Hn
    obtain ⟨e⟩ := nonempty_homology_obj_iso (shriekPullback (openInclusion Y (U i)).hom)
      (S := IsHolonomicDModule)
      (fun Z _ => (isGE_isLE_shriekPullback_openInclusion Y (U i) Z).1)
      (fun Z _ => (isGE_isLE_shriekPullback_openInclusion Y (U i) Z).2)
      (fun Z hZ => isHolonomicDModule_of_isZero Y hZ) ha hb hM n
    have := h₁.1
    have := h₁.2
    obtain ⟨s⟩ := nonempty_iso_single_homology
      ((shriekPullback (openInclusion Y (U i)).hom).obj ((singleFunctor _ 0).obj Hn)) 0
    exact ((singleFunctor _ 0).map_isZero ((h i).of_iso e.symm)).of_iso s
  exact IsZero.of_full_of_faithful_of_isZero (singleFunctor _ 0) _
    ((holonomicComplexes _).ι.map_isZero hz)

include I in
/-- **Lower bounds are local.** -/
theorem isGE_of_cover {κ : Type*} (U : κ → Y.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    (M : Hol.{w} Y) (n : ℤ) (h : ∀ i, ((P.holPull (openInclusion Y (U i))).obj M).obj.IsGE n) :
    M.obj.IsGE n :=
  (isGE_iff _ _).2 fun m hm => isZero_homology_of_cover P I U hU M m fun i =>
    haveI := h i
    isZero_of_isGE _ n m hm

include I in
/-- **Upper bounds are local.** -/
theorem isLE_of_cover {κ : Type*} (U : κ → Y.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    (M : Hol.{w} Y) (n : ℤ) (h : ∀ i, ((P.holPull (openInclusion Y (U i))).obj M).obj.IsLE n) :
    M.obj.IsLE n :=
  (isLE_iff _ _).2 fun m hm => isZero_homology_of_cover P I U hU M m fun i =>
    haveI := h i
    isZero_of_isLE _ n m hm

end SatakePackage.LanglandsSatake

end
