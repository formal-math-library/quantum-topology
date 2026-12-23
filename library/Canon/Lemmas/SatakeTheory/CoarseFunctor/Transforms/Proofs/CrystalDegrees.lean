import Canon.Lemmas.Homology.LeftDerivedMinus
import Canon.Lemmas.RingTheory.FlatCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Proofs.InverseImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCohomology

/-!
# Degrees of crystals at points with smooth algebras

A crystal gives a complex of modules over the differential operators at each point with a smooth
algebra.  The degrees of these complexes are bounded above by those on charts that reach all points,
and inverse images do not raise them.

## Main definitions

* `SatakeTheory.Transforms.pointComplex`: the complexes of crystals at a point.
* `SatakeTheory.Transforms.Crystals.IsLE`: crystals in degrees at most `n`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isLE_derivedPullback`: derived inverse image is right exact.
* `SatakeTheory.Transforms.Crystals.IsLE.pull`: inverse images.
* `SatakeTheory.Transforms.Crystals.IsLE.of_isLocallyReached`: degrees are read on charts.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor.Joint

/-- Complexes that are isomorphic to one in degrees at most `n` are so. -/
theorem DerivedCategory.IsLE.of_iso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {X Y : DerivedCategory C} {n : ℤ} (h : X.IsLE n) (e : X ≅ Y) : Y.IsLE n :=
  TStructure.t.isLE_of_iso e n

namespace SatakeTheory.CoarseFunctor.Joint

open DerivedCategory

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B]
  [Algebra k B] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Derived inverse image is right exact.** -/
theorem isLE_derivedPullback (f : A →ₐ[k] B)
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {n : ℤ} (hL : L.IsLE n) :
    ((derivedPullback f).obj L).IsLE n := by
  obtain ⟨K, hK, ⟨e⟩⟩ := L.exists_iso_Q_obj_of_isLE n
  obtain ⟨P, p, hp, hP, hP'⟩ := CochainComplex.exists_quasiIso_projective K n
  have := CochainComplex.isKProjective_of_projective P n
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨i⟩ := Spencer.nonempty_inverseImage_iso (isInverseImageAlong_derivedPullback f) P
  exact TStructure.t.isLE_of_iso
    (((derivedPullback f).mapIso (asIso (Q.map p) ≪≫ e.symm)).symm ≪≫ i).symm n

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The complexes of crystals at a point with a smooth algebra. -/
abbrev pointComplex {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    Crystals X ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) :=
  Crystals.toStable X ⋙ chartComplex w

namespace Crystals

variable {X Y : ClassicalPrestack k}

/-- **Crystals in degrees at most `n`** at all points with smooth algebras. -/
def IsLE (M : Crystals X) (n : ℤ) : Prop :=
  ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], ((pointComplex w).obj M).IsLE n

variable {M N : Crystals X} {n : ℤ}

/-- Crystals that are isomorphic to one in degrees at most `n` are so. -/
theorem IsLE.of_iso (h : M.IsLE n) (e : M ≅ N) : N.IsLE n := fun w _ =>
  (h w).of_iso ((pointComplex w).mapIso e)

/-- The zero crystal is in all degrees. -/
theorem IsLE.of_isZero (h : IsZero M) (n : ℤ) : M.IsLE n := fun w _ =>
  (DerivedCategory.isLE_iff _ n).2 fun i _ => (toStable X ⋙ chartCohomology w i).map_isZero h

/-- Larger bounds. -/
theorem IsLE.of_le (h : M.IsLE n) {m : ℤ} (hm : n ≤ m) : M.IsLE m := fun w _ =>
  have := h w
  DerivedCategory.TStructure.t.isLE_of_le _ n m hm

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Images of points have the same algebra. -/
theorem smooth_obj (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] : Algebra.Smooth k (Y.p.obj (f.obj w)) :=
  (show Y.p.obj (f.obj w) = X.p.obj w from f.w_obj w) ▸ ‹_›

/-- **Inverse images** of crystals in degrees at most `n` are so. -/
theorem IsLE.pull {M : Crystals Y} (h : M.IsLE n) (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ((pull f).obj M).IsLE n := fun w _ => by
  have := smooth_obj f w
  obtain ⟨e⟩ := nonempty_chartComplex_pull f (𝟙 (f.obj w))
  exact (isLE_derivedPullback (imageMap f (𝟙 (f.obj w))).hom (h (f.obj w))).of_iso (e.app M)

/-- Maps of points do not raise degrees. -/
theorem isLE_pointComplex_of_hom {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') (h : ((pointComplex w).obj M).IsLE n) :
    ((pointComplex w').obj M).IsLE n := by
  obtain ⟨e⟩ := nonempty_chartComplex_iso g
  exact (isLE_derivedPullback (X.p.map g).hom h).of_iso (e.app ((toStable X).obj M))

/-- **Degrees are local** for smooth maps. -/
theorem isLE_pointComplex_of_cover {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    (h : ∀ p : PrimeSpectrum (X.p.obj w), ∃ (w' : X.obj) (g : w ⟶ w')
      (_ : Algebra.Smooth k (X.p.obj w')), (X.p.map g).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map g).hom.toRingHom) ∧
        ((pointComplex w').obj M).IsLE n) :
    ((pointComplex w).obj M).IsLE n := by
  refine (DerivedCategory.isLE_iff _ n).2 fun i hi => ?_
  let F := (toStable X).obj M
  let := SmoothCrystals.functionsModule (k := k) (R := X.p.obj w) ((chartCohomology w i).obj F)
  have key : Subsingleton ((chartCohomology w i).obj F) := by
    refine Module.subsingleton_of_forall_flat (R := X.p.obj w) fun p => ?_
    obtain ⟨w', g, _, hg, hp, hw⟩ := h p
    obtain ⟨e⟩ := nonempty_chartCohomology_iso i g hg
    let := (X.p.map g).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hg
    exact ⟨X.p.obj w', inferInstance, inferInstance, inferInstance, hp,
      ModuleCat.subsingleton_of_isZero (((DerivedCategory.isLE_iff _ n).1 hw i hi).of_iso
        (e.app F))⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ key

/-- **Degrees are read on charts** that reach all points. -/
theorem IsLE.of_isLocallyReached {Λ : Type*} {a : Λ → X.obj} [∀ l, Algebra.Smooth k (X.p.obj (a l))]
    (ha : ∀ w [Algebra.Smooth k (X.p.obj w)], X.IsLocallyReached RingHom.Smooth a w)
    (h : ∀ l, ((pointComplex (a l)).obj M).IsLE n) : M.IsLE n := fun w _ =>
  isLE_pointComplex_of_cover fun p =>
    let ⟨b, m, hm, hp, l, ⟨g⟩⟩ := ha w p
    have := smooth_of_smooth_map hm
    ⟨b, m, this, hm, hp, isLE_pointComplex_of_hom g (h l)⟩

end Crystals

end SatakeTheory.Transforms

end
