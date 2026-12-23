import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SmoothPullbackIntermediate
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# The support of a direct image

A module vanishes on an open exactly when, placed in degree zero, it restricts to zero there.
So if a direct image of a holonomic complex is a module, this module vanishes on every open over
whose preimage the complex vanishes.

## Main results

* `LanglandsSatake.vanishesOn_single_iff`
* `LanglandsSatake.isZeroOn_of_iso_push`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite TopologicalSpace
  ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]

/-- A module whose inverse image along an open immersion is zero vanishes on the range. -/
theorem isZeroOn_range_of_isZero_transferPullback {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] (j : X ⟶ Y) [IsOpenImmersion j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : IsZero (transferPullback j M)) : IsZeroOn M j.left.opensRange := fun V hV =>
  subsingleton_of_forall_eq (0 : DSections M V) fun s => by
    refine dSections_ext_nhds fun y hy => ?_
    obtain ⟨x, rfl⟩ := hV hy
    let := (j.left.stalkMap x).hom.toAlgebra
    let := stalkFunctionModule M (j.left x)
    have hb := bijective_stalkBaseChange_transferUnit j M x
    have hsub : Subsingleton ↑(TopCat.Presheaf.stalk (transferPullback j M).val.presheaf x) := by
      refine subsingleton_of_forall_eq 0 fun t => ?_
      obtain ⟨W, hW, r, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq (transferPullback j M).val.presheaf t
      have hr : r = 0 := congrArg (fun g : transferPullback j M ⟶ transferPullback j M =>
        (g.val.app (op W)).hom r) (h.eq_of_src (𝟙 _) 0)
      rw [hr, map_zero]
    have : IsIso (j.left.stalkMap x) := inferInstance
    have hg : TopCat.Presheaf.germ M.val.presheaf V (j.left x) hy s = 0 := by
      have h1 := hb.1 (@Subsingleton.elim _ hsub ((transferUnit j M).stalkBaseChange x
        (1 ⊗ₜ TopCat.Presheaf.germ M.val.presheaf V (j.left x) hy s))
        ((transferUnit j M).stalkBaseChange x 0))
      let e := AlgEquiv.ofBijective (Algebra.ofId (Y.left.presheaf.stalk (j.left x))
        (X.left.presheaf.stalk x)) (ConcreteCategory.bijective_of_isIso (j.left.stalkMap x))
      have h2 := congrArg (fun z => TensorProduct.lid _ _ (e.symm.toLinearMap.rTensor _ z)) h1
      simpa using h2
    obtain ⟨W, hyW, i, _, hres⟩ := TopCat.Presheaf.germ_eq M.val.presheaf (j.left x) hy hy s 0
      (hg.trans (map_zero _).symm)
    exact ⟨W, i.le, hyW, hres⟩

variable [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k}

/-- A holonomic module vanishes on an open exactly when it does as a complex in degree zero. -/
theorem vanishesOn_single_iff (W : Y.obj.left.Opens) (N : Hol.{w} Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : isQuasicoherentDModule Y.obj M)
    (e : N.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    I.operations.vanishesOn Y W N ↔ IsZeroOn M W := by
  let j := (openInclusion Y W).hom
  have := (restrictOpen Y W).property.1
  have := (restrictOpen Y W).property.2.2
  have := Y.property.1
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  have : Smooth j.left := inferInstance
  have hrange : j.left.opensRange = W := W.opensRange_ι
  obtain ⟨a⟩ := nonempty_derivedInverseImage_single_iso (Z := (restrictOpen Y W).obj) j M
  let ι := (holonomicComplexes (restrictOpen Y W).obj).ι
  constructor
  · intro h
    rw [← hrange]
    refine isZeroOn_range_of_isZero_transferPullback j ?_
    refine IsZero.of_full_of_faithful_of_isZero (DerivedCategory.singleFunctor _ 0) _ ?_
    refine (((isZero_shriekPullback_iff j _).1 (ι.map_isZero h)).of_iso
      ((derivedInverseImage j).mapIso e).symm).of_iso a.symm
  · intro h
    refine IsZero.of_full_of_faithful_of_isZero ι _ ((isZero_shriekPullback_iff j _).2 ?_)
    refine IsZero.of_iso ?_ ((derivedInverseImage j).mapIso e ≪≫ a)
    refine (DerivedCategory.singleFunctor _ 0).map_isZero ?_
    have hz := isZeroOn_transferPullback j hM h
    rw [IsZero.iff_id_eq_zero]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    ext s
    exact @Subsingleton.elim _ (hz U.unop fun x _ => x.2) _ _

include I in
/-- **The support of a direct image.** A module which is the direct image of a complex vanishes on
the opens over whose preimages the complex vanishes. -/
theorem isZeroOn_of_iso_push (f : X ⟶ Y) (K : Hol.{w} X)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : isQuasicoherentDModule Y.obj M)
    (e : ((P.holPush f).obj K).obj ≅ (DerivedCategory.singleFunctor _ 0).obj M)
    {W : Y.obj.left.Opens} (hK : I.operations.vanishesOn X (toSchemeHom f ⁻¹ᵁ W) K) :
    IsZeroOn M W :=
  (vanishesOn_single_iff I W _ hM e).1 (I.operations.vanishesOn_push f hK)

end SatakePackage.LanglandsSatake

end
