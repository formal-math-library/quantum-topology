import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints

/-!
# Coefficients of inverse images

The complex of modules over operators of an inverse image of a crystal, at a point of the source, is
the derived inverse image of that of the crystal, at a point over the image. So the coefficients of
the crystal and of its inverse image are the same at isomorphic points.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_hoPull_chartComplex_iso`: complexes of inverse images.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_hoPull_coefficient_iso`: coefficients.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {x : X.obj} {y : Y.obj} (g : y ⟶ F.obj x)
  {φ : Y.p.obj y ⟶ X.p.obj x} [hφ : Y.p.IsHomLift φ g] [Algebra.Smooth k (X.p.obj x)]
  [Algebra.Smooth k (Y.p.obj y)]

include hφ in
/-- **The complexes of an inverse image** at a point are derived inverse images of those at a point
over its image. -/
theorem nonempty_hoPull_chartComplex_iso :
    Nonempty (hoPull (deRhamMap F) ⋙ chartComplex x ≅
      chartComplex y ⋙ derivedPullback φ.hom) := by
  let e' : (algSpec (CommRingCat.of k)).obj (op (Y.p.obj (F.obj x))) ⟶ pointSpec x :=
    (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj x).symm).op
  have : IsIso e' := inferInstance
  let r : (Prestack.QCoh Y.deRham : SSet.{u + 1}) ⟶
      Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec x)) :=
    underlyingPullback (deRhamMap (pointFunctor Y e'))
  let f : (Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec y)) : SSet.{u + 1}) ⟶
      Prestack.QCoh (LanglandsStatement.schemeDeRham (pointSpec x)) :=
    underlyingPullback (DerivedGeometry.ReductionPoint.schemeDeRhamPrestackMap
      ((algSpec (CommRingCat.of k)).map φ.op))
  have a₁ : AreNaturallyEquivalent (Frame.pointRestriction Y y ≫ f) r :=
    Frame.areNaturallyEquivalent_pointFunctor g (𝟙 (pointSpec y)) e' _ (by
      rw [Category.comp_id, ← Functor.map_comp, ← op_comp, IsHomLift.fac' Y.p φ g]
      simp)
  have a₂ : AreNaturallyEquivalent
      (underlyingPullback (deRhamMap F) ≫ Frame.pointRestriction X x) r :=
    Frame.areNaturallyEquivalent_pointFunctor_comp F (𝟙 (pointSpec x)) e' (by
      rw [← Functor.map_comp, ← op_comp]
      simp)
  have h₁ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x))) a₁
  have h₂ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x))) a₂
  rw [StableHomotopy.map_comp
    (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec y)))] at h₁
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh X.deRham)] at h₂
  obtain ⟨i⟩ := h₁
  obtain ⟨j⟩ := h₂
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj x))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x))) :=
    moduleCrystal k (X.p.obj x)
  let E' : DerivedCategory (ModuleCat.{u} (differentialOperators k (Y.p.obj y))) ⥤
      StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec y))) :=
    moduleCrystal k (Y.p.obj y)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj x)
  have : E'.IsEquivalence := isEquivalence_moduleCrystal k (Y.p.obj y)
  let d : derivedPullback φ.hom ⋙ E ≅ E' ⋙ StableHomotopy.map _ _ f :=
    derivedPullbackCompModuleCrystal φ.hom
  obtain ⟨c⟩ := nonempty_inv_square (i ≪≫ j.symm) d
  exact ⟨c.symm⟩

include hφ in
/-- **The coefficients of an inverse image** at a point are those at an isomorphic one. -/
theorem nonempty_hoPull_coefficient_iso (hφ' : Function.Bijective φ.hom) {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] {f : S →ₐ[k] Y.p.obj y} {f' : S →ₐ[k] X.p.obj x}
    (hf : φ.hom.comp f = f') {ψ : Y.p.obj y} {ψ' : X.p.obj x} (hψ : φ.hom ψ = ψ') :
    Nonempty (hoPull (deRhamMap F) ⋙ coefficient x f' ψ' ≅ coefficient y f ψ) := by
  subst hf hψ
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso F g (φ := φ)
  obtain ⟨j⟩ := nonempty_exponentialTwist_comp_derivedPullback φ.hom ψ
  have := isEquivalence_derivedPullback (k := k) (AlgEquiv.ofBijective φ.hom hφ')
  have : (derivedPullback φ.hom).IsEquivalence := this
  exact ⟨Functor.isoWhiskerRight i (exponentialTwist (φ.hom ψ) ⋙ directImage (φ.hom.comp f)) ≪≫
    Functor.isoWhiskerLeft (chartComplex y ⋙ derivedPullback φ.hom ⋙ exponentialTwist (φ.hom ψ))
      (directImageComp f φ.hom) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (chartComplex y) j.symm)
      (directImage φ.hom ⋙ directImage f) ≪≫
    Functor.isoWhiskerLeft (chartComplex y ⋙ exponentialTwist ψ) (Functor.isoWhiskerRight
      (asIso (directImageAdjunction φ.hom).unit).symm (directImage f))⟩

end SatakeTheory.CoarseFunctor.Joint
