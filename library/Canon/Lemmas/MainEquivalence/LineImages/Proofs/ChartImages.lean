import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Functors of crystals that are direct images at smooth points

A functor from crystals on `Y` to crystals on `X` may be, at smooth points `x` and `y`, the direct
image of complexes of modules over the operators along a map of algebras, up to a shift.  This is so
for composites, and it can be seen after a base change.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsDirectImageAt`: the condition.
* `SatakeTheory.MainEquivalence.IsDirectImageAt.comp`: composites.
* `SatakeTheory.MainEquivalence.IsDirectImageAt.of_baseChange`: base change.
* `SatakeTheory.MainEquivalence.isDirectImageAt_colourPullback`: inverse images at isomorphic points.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory

section Operators

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {f : A →ₐ[k] B}

/-- Along an isomorphism, direct image after inverse image is the identity. -/
theorem CoarseFunctor.Joint.isIso_unit_of_bijective (hf : Function.Bijective f) :
    IsIso (directImageAdjunction f).unit := by
  have : (derivedPullback f).IsEquivalence :=
    isEquivalence_derivedPullback (k := k) (AlgEquiv.ofBijective f hf)
  infer_instance

/-- Inverse image along an isomorphism is direct image along its inverse. -/
theorem CoarseFunctor.Joint.nonempty_derivedPullback_iso_directImage {g : B →ₐ[k] A}
    (hf : Function.Bijective f) (h : f.comp g = AlgHom.id k B) :
    Nonempty (derivedPullback g ≅ directImage f) := by
  have := isIso_unit_of_bijective hf
  obtain ⟨i⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k B)).nonempty_id_iso
  exact ⟨Functor.isoWhiskerLeft _ (asIso (directImageAdjunction f).unit) ≪≫
    Functor.isoWhiskerRight (derivedPullbackComp g f ≪≫ eqToIso (congrArg derivedPullback h) ≪≫ i)
      (directImage f)⟩

end Operators

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y Z : ClassicalPrestack k}

/-- A functor of sheaves as a functor of homotopy categories. -/
theorem exists_iso_comp_toSheafColours (T : sheafColours Y.deRham ⥤ sheafColours X.deRham) :
    ∃ G : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham),
      Nonempty (toSheafColours _ ⋙ T ≅ G ⋙ toSheafColours _) := by
  let c : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  exact ⟨toSheafColours _ ⋙ T ⋙ c.inv,
    ⟨Functor.isoWhiskerLeft (toSheafColours _ ⋙ T) c.asEquivalence.counitIso.symm⟩⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The functor `T` of sheaves is, at the smooth points `x` and `y`, the direct image of modules
over the operators along `φ`, shifted by `d`. -/
def IsDirectImageAt (T : sheafColours Y.deRham ⥤ sheafColours X.deRham) (x : X.obj) (y : Y.obj)
    [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)]
    (φ : X.p.obj x →ₐ[k] Y.p.obj y) (d : ℤ) : Prop :=
  ∃ G : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham),
    Nonempty (toSheafColours _ ⋙ T ≅ G ⋙ toSheafColours _) ∧
      Nonempty (G ⋙ chartComplex x ≅ chartComplex y ⋙ directImage φ ⋙ shiftFunctor _ d)

variable {T : sheafColours Y.deRham ⥤ sheafColours X.deRham} {x : X.obj} {y : Y.obj}
  [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)] {φ : X.p.obj x →ₐ[k] Y.p.obj y}
  {d : ℤ}

namespace IsDirectImageAt

/-- The condition holds for every functor of homotopy categories that gives `T`. -/
theorem nonempty_iso (h : IsDirectImageAt T x y φ d)
    {G : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham)}
    (i : toSheafColours _ ⋙ T ≅ G ⋙ toSheafColours _) :
    Nonempty (G ⋙ chartComplex x ≅ chartComplex y ⋙ directImage φ ⋙ shiftFunctor _ d) := by
  obtain ⟨G', ⟨j⟩, ⟨l⟩⟩ := h
  have : (toSheafColours X.deRham).IsEquivalence := isEquivalence_toSheafColours _
  exact ⟨Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight (toSheafColours X.deRham)
    (i.symm ≪≫ j)) _ ≪≫ l⟩

/-- The condition at an isomorphic point. -/
theorem of_hom {y' : Y.obj} [Algebra.Smooth k (Y.p.obj y')] (h : IsDirectImageAt T x y φ d)
    (g : y ⟶ y') [IsIso (Y.p.map g)] : IsDirectImageAt T x y' ((Y.p.map g).hom.comp φ) d := by
  obtain ⟨G, hG, ⟨i⟩⟩ := h
  obtain ⟨j⟩ := nonempty_chartComplex_iso g
  have := isIso_unit_of_bijective (k := k) (ConcreteCategory.bijective_of_isIso (Y.p.map g))
  let B := directImage φ ⋙ shiftFunctor _ d
  let l : chartComplex y ⋙ B ≅ chartComplex y' ⋙ directImage (Y.p.map g).hom ⋙ B :=
    Functor.isoWhiskerLeft (chartComplex y) (Functor.isoWhiskerRight
      (asIso (directImageAdjunction (Y.p.map g).hom).unit) B) ≪≫
    Functor.isoWhiskerRight j (directImage (Y.p.map g).hom ⋙ B)
  exact ⟨G, hG, ⟨i ≪≫ l ≪≫ Functor.isoWhiskerLeft (chartComplex y')
    (Functor.isoWhiskerRight (directImageComp φ (Y.p.map g).hom).symm (shiftFunctor _ d))⟩⟩

/-- **Composites.** -/
theorem comp {T' : sheafColours Z.deRham ⥤ sheafColours Y.deRham} {z : Z.obj}
    [Algebra.Smooth k (Z.p.obj z)] {ψ : Y.p.obj y →ₐ[k] Z.p.obj z} {e : ℤ}
    (h' : IsDirectImageAt T' y z ψ e) (h : IsDirectImageAt T x y φ d) :
    IsDirectImageAt (T' ⋙ T) x z (ψ.comp φ) (e + d) := by
  obtain ⟨G, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨G', ⟨i'⟩, ⟨j'⟩⟩ := h'
  exact ⟨G' ⋙ G, ⟨Functor.isoWhiskerRight i' T ≪≫ Functor.isoWhiskerLeft G' i⟩,
    ⟨Functor.isoWhiskerLeft G' j ≪≫
      Functor.isoWhiskerRight j' (directImage φ ⋙ shiftFunctor _ d) ≪≫
      Functor.isoWhiskerLeft (chartComplex z ⋙ directImage ψ)
        (Functor.isoWhiskerRight ((directImage φ).commShiftIso e) (shiftFunctor _ d)) ≪≫
      Functor.isoWhiskerLeft (chartComplex z)
        (Functor.isoWhiskerRight (directImageComp φ ψ).symm _ ≪≫
          Functor.isoWhiskerLeft _ (shiftFunctorAdd _ e d).symm)⟩⟩

/-- **Base change**: the condition can be seen at isomorphic points of a base change. -/
theorem of_baseChange {X' Y' : ClassicalPrestack k} {F : X'.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {F' : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {T' : sheafColours Y'.deRham ⥤ sheafColours X'.deRham}
    (e : T ⋙ colourPullback (deRhamMap F) ≅ colourPullback (deRhamMap F') ⋙ T') {x' : X'.obj}
    {y' : Y'.obj} [Algebra.Smooth k (X'.p.obj x')] [Algebra.Smooth k (Y'.p.obj y')]
    (g : x ⟶ F.obj x') {σ : X.p.obj x ⟶ X'.p.obj x'} [hg : X.p.IsHomLift σ g]
    (hσ : Function.Bijective σ.hom) (g' : y ⟶ F'.obj y') {τ : Y.p.obj y ⟶ Y'.p.obj y'}
    [hg' : Y.p.IsHomLift τ g'] (hτ : Function.Bijective τ.hom)
    {φ' : X'.p.obj x' →ₐ[k] Y'.p.obj y'} (hφ : τ.hom.comp φ = φ'.comp σ.hom)
    (h : IsDirectImageAt T' x' y' φ' d) : IsDirectImageAt T x y φ d := by
  obtain ⟨G', ⟨i'⟩, ⟨j⟩⟩ := h
  obtain ⟨G, ⟨i⟩⟩ := exists_iso_comp_toSheafColours T
  let c : StableHomotopy (isStableCategory_qcoh X'.deRham) ⥤ sheafColours X'.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let q' : (G ⋙ hoPull (deRhamMap F)) ⋙ c ≅ (hoPull (deRhamMap F') ⋙ G') ⋙ c :=
    Functor.isoWhiskerLeft G (toSheafColoursIso (deRhamMap F)) ≪≫
      Functor.isoWhiskerRight i.symm (colourPullback (deRhamMap F)) ≪≫
      Functor.isoWhiskerLeft (toSheafColours _) e ≪≫
      Functor.isoWhiskerRight (toSheafColoursIso (deRhamMap F')).symm T' ≪≫
      Functor.isoWhiskerLeft (hoPull (deRhamMap F')) i'
  let q : G ⋙ hoPull (deRhamMap F) ≅ hoPull (deRhamMap F') ⋙ G' :=
    Functor.fullyFaithfulCancelRight c q'
  obtain ⟨a⟩ := nonempty_hoPull_chartComplex_iso F g (φ := σ)
  obtain ⟨a'⟩ := nonempty_hoPull_chartComplex_iso F' g' (φ := τ)
  have := isIso_unit_of_bijective hσ
  have := isIso_unit_of_bijective hτ
  let S := directImage σ.hom
  let B := directImage φ' ⋙ shiftFunctor _ d
  let l : G ⋙ chartComplex x ⋙ derivedPullback σ.hom ≅
      chartComplex y ⋙ derivedPullback τ.hom ⋙ B :=
    Functor.isoWhiskerLeft G a.symm ≪≫ Functor.isoWhiskerRight q (chartComplex x') ≪≫
      Functor.isoWhiskerLeft (hoPull (deRhamMap F')) j ≪≫ Functor.isoWhiskerRight a' B
  let m : directImage φ' ⋙ S ≅ directImage τ.hom ⋙ directImage φ :=
    (directImageComp σ.hom φ').symm ≪≫ eqToIso (congrArg directImage hφ.symm) ≪≫
      directImageComp φ τ.hom
  let n : B ⋙ S ≅ directImage τ.hom ⋙ directImage φ ⋙ shiftFunctor _ d :=
    Functor.isoWhiskerLeft (directImage φ') (S.commShiftIso d) ≪≫
      Functor.isoWhiskerRight m (shiftFunctor _ d)
  exact ⟨G, ⟨i⟩, ⟨Functor.isoWhiskerLeft (G ⋙ chartComplex x)
      (asIso (directImageAdjunction σ.hom).unit) ≪≫ Functor.isoWhiskerRight l S ≪≫
    Functor.isoWhiskerLeft (chartComplex y ⋙ derivedPullback τ.hom) n ≪≫
    Functor.isoWhiskerLeft (chartComplex y) (Functor.isoWhiskerRight
      (asIso (directImageAdjunction τ.hom).unit).symm (directImage φ ⋙ shiftFunctor _ d))⟩⟩

end IsDirectImageAt

/-- The identity is a direct image. -/
theorem isDirectImageAt_id (x : X.obj) [Algebra.Smooth k (X.p.obj x)] :
    IsDirectImageAt (𝟭 _) x x (AlgHom.id k _) 0 := by
  obtain ⟨i⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (X.p.obj x))).nonempty_id_iso
  obtain ⟨j⟩ := nonempty_derivedPullback_iso_directImage (f := AlgHom.id k (X.p.obj x))
    (g := AlgHom.id k _) Function.bijective_id (AlgHom.id_comp _)
  exact ⟨𝟭 _, ⟨Iso.refl _⟩, ⟨Functor.isoWhiskerLeft (chartComplex x)
    (i.symm ≪≫ j ≪≫ Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ).symm)⟩⟩

/-- **An inverse image** is, at isomorphic points, the direct image along the inverse map. -/
theorem isDirectImageAt_colourPullback (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (g : y ⟶ F.obj x) {σ : Y.p.obj y ⟶ X.p.obj x} [hg : Y.p.IsHomLift σ g]
    (hφ : Function.Bijective φ) (h : φ.comp σ.hom = AlgHom.id k _) :
    IsDirectImageAt (colourPullback (deRhamMap F)) x y φ 0 := by
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso F g (φ := σ)
  obtain ⟨j⟩ := nonempty_derivedPullback_iso_directImage hφ h
  exact ⟨hoPull (deRhamMap F), ⟨(toSheafColoursIso _).symm⟩, ⟨i ≪≫ Functor.isoWhiskerLeft _
    (j ≪≫ Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ).symm)⟩⟩

end MainEquivalence

end SatakeTheory

end
