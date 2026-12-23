import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineProjection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceFibre

/-!
# Gysin maps at the rational points of a line of parameters

Let `Z` be the product of `X` with a line and `s` a function on it whose slice is exact. Where
following by the cut is bijective on the classes of the inverse images of a holonomic module, so
are the Gysin maps of the class of the slice.

## Main results

* `LanglandsSatake.exists_isPullback_polynomialLine`: `X × Spec k[t]` as a product with the line.
* `LanglandsSatake.bijective_gysinClass_point`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

section Geometry

open Polynomial

variable {k : Type u} [Field k] (X : SmoothVariety k)

/-- **The product with the spectrum of `k[t]` is a product with the affine line.** -/
theorem exists_isPullback_polynomialLine [Algebra.Smooth k k[X]] :
    ∃ q : prodVariety X (parameterVariety k k[X]) ⟶ affineLineVariety,
      IsPullback (toSchemeHom q) (toSchemeHom (prodVarietyFst X (parameterVariety k k[X])))
        (toSchemeHom (toPoint affineLineVariety)) (toSchemeHom (toPoint X)) := by
  let e : parameterVariety k k[X] ≅ affineLineVariety := (smoothSeparated k).isoMk (Over.isoMk
    (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toCommRingCatIso.op)
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).commutes a)))))
  exact ⟨prodVarietySnd X _ ≫ e.hom, (isPullback_prodVariety X _).flip.of_iso (Iso.refl _)
    ((Over.forget _).mapIso ((smoothSeparated k).ι.mapIso e)) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans
      (congrArg toSchemeHom (hom_ext_point (toPoint _) (e.hom ≫ toPoint _))))
    ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

end Geometry

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z X : SmoothVariety k}
  {p : Z ⟶ X} {q : Z ⟶ affineLineVariety}
  (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
    (toSchemeHom (toPoint X)))
  (s : Γ(Z.obj.left, ⊤)) [(sliceImage p.hom s).Additive]
  [PreservesFiniteLimits (sliceImage p.hom s)] [PreservesFiniteColimits (sliceImage p.hom s)]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
  (hcut : ∀ m, Function.Bijective fun x : Ext.{u} (structureModule Z.obj)
    ((modulePullback p.hom).obj M) m => x.comp (cut s _) rfl)

include H hM hcut in
/-- The Gysin maps of the class of a slice of a product with the line are bijective. -/
theorem bijective_gysinClass_point (m : ℕ) : Function.Bijective
    (gysinClass (sliceImage p.hom s) (sliceClass p.hom s) (N := M) (m := m) rfl) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨f, hf⟩ := exists_iso_pullbackVariety_line H
  have : Smooth p.hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth) H affineLineVariety.property.1
  have := preservesFiniteLimits_transferPullback p.hom
  have := preservesFiniteColimits_transferPullback p.hom
  exact bijective_gysinClass_sliceClass holonomicPreservation p f hf s
    isHolonomicDModule_structureModule hM m (hcut m)

end SatakePackage.LanglandsSatake

end
