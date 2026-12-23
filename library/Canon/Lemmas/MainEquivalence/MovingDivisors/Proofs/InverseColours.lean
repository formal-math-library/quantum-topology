import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Coefficients of inverse images of sheaves

## Main results

* `SatakeTheory.MainEquivalence.nonempty_colourPullback_colourComplex_iso`: complexes of inverse
  images at points.
* `SatakeTheory.MainEquivalence.nonempty_colourPullback_colourCoefficient_iso`: coefficients.
* `SatakeTheory.MainEquivalence.nonempty_colourCoefficient_iso`: coefficients at isomorphic points.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- Inverse images of sheaves in terms of those of crystals. -/
theorem nonempty_colourPullback_comp_inv_iso {𝒟 : Type*} [Category* 𝒟]
    {T : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ 𝒟}
    {T' : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ 𝒟}
    (i : hoPull (deRhamMap F) ⋙ T ≅ T') :
    haveI := isEquivalence_toSheafColours X.deRham
    haveI := isEquivalence_toSheafColours Y.deRham
    Nonempty (colourPullback (deRhamMap F) ⋙ (toSheafColours X.deRham).inv ⋙ T ≅
      (toSheafColours Y.deRham).inv ⋙ T') := by
  have := isEquivalence_toSheafColours X.deRham
  have := isEquivalence_toSheafColours Y.deRham
  let A := (toSheafColours X.deRham).asEquivalence
  let B := (toSheafColours Y.deRham).asEquivalence
  exact ⟨Functor.isoWhiskerRight B.counitIso.symm (colourPullback (deRhamMap F) ⋙ A.inverse ⋙ T) ≪≫
    Functor.isoWhiskerLeft B.inverse (Functor.isoWhiskerRight (toSheafColoursIso (deRhamMap F)).symm
      (A.inverse ⋙ T) ≪≫ Functor.isoWhiskerLeft (hoPull (deRhamMap F))
        (Functor.isoWhiskerRight A.unitIso.symm T) ≪≫ i)⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {x : X.obj} {y : Y.obj} (g : y ⟶ F.obj x) {φ : Y.p.obj y ⟶ X.p.obj x} [hφ : Y.p.IsHomLift φ g]
  [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)]

include hφ in
/-- **The complexes of an inverse image** of a sheaf are derived inverse images. -/
theorem nonempty_colourPullback_colourComplex_iso :
    Nonempty (colourPullback (deRhamMap F) ⋙ colourComplex x ≅
      colourComplex y ⋙ derivedPullback φ.hom) := by
  obtain ⟨i⟩ := Joint.nonempty_hoPull_chartComplex_iso F g (φ := φ)
  exact nonempty_colourPullback_comp_inv_iso F i

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

include hφ in
/-- **The coefficients of an inverse image** of a sheaf are those at an isomorphic point. -/
theorem nonempty_colourPullback_colourCoefficient_iso (hφ' : Function.Bijective φ.hom)
    {f : S ⟶ Y.p.obj y} {f' : S ⟶ X.p.obj x} (hf : f ≫ φ = f') {ψ : Y.p.obj y} {ψ' : X.p.obj x}
    (hψ : φ.hom ψ = ψ') :
    Nonempty (colourPullback (deRhamMap F) ⋙ colourCoefficient x f' ψ' ≅
      colourCoefficient y f ψ) := by
  obtain ⟨i⟩ := Joint.nonempty_hoPull_coefficient_iso F g hφ' (congrArg CommAlgCat.Hom.hom hf) hψ
  exact nonempty_colourPullback_comp_inv_iso F i

omit g F in
/-- Direct images at isomorphic points. -/
theorem nonempty_colourCoefficient_iso (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
    {v w : X.obj} [Algebra.Smooth k (X.p.obj v)] [Algebra.Smooth k (X.p.obj w)] (e : v ≅ w) :
    Nonempty (colourCoefficient v (fromBase q v) 0 ≅ colourCoefficient w (fromBase q w) 0) := by
  have := isEquivalence_toSheafColours X.deRham
  obtain ⟨i⟩ := Joint.nonempty_chartComplex_iso e.hom
  have he : Function.Bijective (X.p.map e.hom).hom :=
    (CommAlgCat.algEquivOfIso (X.p.mapIso e)).bijective
  obtain ⟨j⟩ := Joint.nonempty_coefficient_iso_of_values (Θ := (toSheafColours X.deRham).inv)
    (Ξ := (toSheafColours X.deRham).inv) he (Functor.isoWhiskerLeft _ i) (fromBase q v).hom 0
  have h : (X.p.map e.hom).hom.comp (fromBase q v).hom = (fromBase q w).hom :=
    congrArg CommAlgCat.Hom.hom (fromBase_comp_map q e.hom)
  rw [h, map_zero] at j
  exact ⟨j⟩

end SatakeTheory.MainEquivalence

end
