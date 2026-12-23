import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.BaseProducts
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist

/-!
# Coefficients of products with crystals on the base

A twist by the exponential of a function is a product with one crystal. So a coefficient that is
zero stays zero when the crystal is multiplied with a crystal on the base.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensor_exponentialTwist`: twists are products.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_product`: coefficients of products.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsSpectral SatakeTheory.CoarseFunctor.Joint LanglandsTheory
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open LanglandsStatement (testScheme testHom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Twists by exponentials are products** with one crystal. -/
theorem exists_tensor_exponentialTwist {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (ψ : A) : ∃ P : sheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k A))), ∀ K,
      Nonempty ((moduleCrystalColour k A).obj ((exponentialTwist ψ).obj K) ≅
        P ⊗ (moduleCrystalColour k A).obj K) := by
  obtain ⟨B, _, _, _, i, r, h, t⟩ := exists_retraction_twist k A
  obtain ⟨t⟩ := t (i ψ)
  obtain ⟨b⟩ := nonempty_exponentialTwist_comp_derivedPullback r (i ψ)
  rw [show r (i ψ) = ψ from DFunLike.congr_fun h ψ] at b
  obtain ⟨u⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  let c := colourPullback ((deRhamSpec k).map (CommAlgCat.ofHom r).op)
  let d := derivedPullbackCompColours r
  refine ⟨c.obj ((moduleCrystalColour k B).obj ((DerivedCategory.singleFunctor _ 0).obj
    (twistedFunctions (i ψ)))), fun K => ?_⟩
  let L := (derivedPullback i).obj K
  let v : (derivedPullback r).obj L ≅ K :=
    (derivedPullbackComp i r ≪≫ eqToIso (congrArg derivedPullback h) ≪≫ u).app K
  let E := moduleCrystalColour k A
  exact ⟨E.mapIso ((exponentialTwist ψ).mapIso v.symm ≪≫ (b.app L).symm) ≪≫ d.app _ ≪≫
    c.mapIso (t.app L) ≪≫ (Functor.Monoidal.μIso c _ _).symm ≪≫
      whiskerLeftIso _ ((d.app L).symm ≪≫ E.mapIso v)⟩

/-- **Twisted direct images along smooth maps stay zero** after products with crystals on the
base. -/
theorem isZero_twistedImage_tensor {S A : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] {f : S →ₐ[k] A} (hf : f.toRingHom.Smooth)
    (ψ : A) {M M' : AlgSheaves (deRhamSpec k) A}
    {N : sheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k S)))}
    (e : (toSheafColours _).obj M' ≅ (colourPullback ((deRhamSpec k).map
      (CommAlgCat.ofHom f).op)).obj N ⊗ (toSheafColours _).obj M)
    (h : IsZero ((directImage f).obj ((exponentialTwist ψ).obj ((moduleCrystal k A).inv.obj M)))) :
    IsZero ((directImage f).obj ((exponentialTwist ψ).obj ((moduleCrystal k A).inv.obj M'))) := by
  have := isEquivalence_moduleCrystal k A
  obtain ⟨P, hP⟩ := exists_tensor_exponentialTwist (k := k) ψ
  obtain ⟨i⟩ := hP ((moduleCrystal k A).inv.obj M)
  obtain ⟨i'⟩ := hP ((moduleCrystal k A).inv.obj M')
  let c (M : AlgSheaves (deRhamSpec k) A) :
      (moduleCrystalColour k A).obj ((moduleCrystal k A).inv.obj M) ≅ (toSheafColours _).obj M :=
    (toSheafColours _).mapIso ((moduleCrystal k A).asEquivalence.counitIso.app M)
  refine isZero_directImage_tensor hf (N := N) ?_ h
  exact i' ≪≫ whiskerLeftIso P (c M' ≪≫ e) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso P (c M).symm ≪≫ i.symm)

variable {W : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {w : W.obj}
  [hw : Algebra.Smooth k (W.p.obj w)] {Y : CommAlgCat.{u} k ⥤ Type u} {E : Crystals Y}

/-- **Products with crystals on the base keep coefficients zero**: at the point `y`, over the same
algebra as `w`, let the crystal `E` be the product of `F` at `w` with a crystal on `Spec S`. -/
theorem isZero_coefficient_of_product {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    (f : S ⟶ W.p.obj w) (hf : f.hom.toRingHom.Smooth) (ψ : W.p.obj w) (y : Y.obj (W.p.obj w))
    {N : sheafColours ((schemeDeRham k).obj (testScheme S))}
    (e : (toSheafColours _).obj ((chartRestriction (X := ofFunctor Y) ⟨_, y⟩).obj E) ≅
      (colourPullback ((schemeDeRham k).map (testHom f))).obj N ⊗
        (toSheafColours _).obj ((chartRestriction w).obj F))
    (h : IsZero ((coefficient w f.hom ψ).obj F)) :
    haveI : Algebra.Smooth k ((ofFunctor Y).p.obj ⟨_, y⟩) := hw
    IsZero ((coefficient (X := ofFunctor Y) ⟨_, y⟩ f.hom ψ).obj E) :=
  isZero_twistedImage_tensor hf ψ e h

end SatakeTheory.MainEquivalence

end
