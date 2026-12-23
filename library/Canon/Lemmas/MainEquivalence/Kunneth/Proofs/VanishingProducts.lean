import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ProductSigns
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.VanishingImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover

/-!
# Maps from exterior products to crystals that vanish on a part

Let the maps from a half-twisted crystal `S` to those that vanish on a class of points be seen along
an arrow `w`.  Then the maps from the exterior products of `S` with crystals on tuples of points of
a curve are seen along the exterior products of `w`, for the half-twisted crystals with a parameter
that vanish on the class.  For direct images of these along the tuples are half-twisted and vanish
on the class.

## Main definitions

* `SatakeTheory.MainEquivalence.halfTwistedSheaf`, `SatakeTheory.MainEquivalence.halfTwistedProdSheaf`:
  half-twisted crystals as sheaves.
* `SatakeTheory.MainEquivalence.vanishingHalfTwistedProd`: those that vanish on a class of points.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_isDirectImage`: direct images.
* `SatakeTheory.MainEquivalence.bijective_exteriorArrow_of_vanishing`: maps from exterior products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)
open InfinityCat.Operators (isEquivalence_underlyingToColours)
open Limits (IsZero)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (bundlePart isIso_lift_bundlePart)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k}

/-- The sheaf of a half-twisted crystal on the gerbe of square roots. -/
abbrev halfTwistedSheaf (L : StackLine B) :
    HoHalfTwisted L ⥤ sheafColours (squareRootGerbe L).deRham :=
  ofHalfTwisted L ⋙ toSheafColours (squareRootGerbe L).deRham

/-- The sheaf of a half-twisted crystal with a parameter. -/
abbrev halfTwistedProdSheaf (L : StackLine B) (T : ClassicalPrestack k) :
    HoHalfTwistedProd L T ⥤ sheafColours ((squareRootGerbe L).prod T).deRham :=
  ofHalfTwistedProd L T ⋙ toSheafColours ((squareRootGerbe L).prod T).deRham

/-- The half-twisted crystals with a parameter that vanish on a class of points. -/
def vanishingHalfTwistedProd (L : StackLine B) (U : ObjectProperty B.obj)
    (T : ClassicalPrestack k) : ObjectProperty (HoHalfTwistedProd L T) :=
  fun N => ZeroOver {y | U (SquareRootPoint.point (L := L)
    (ClassicalPrestack.FiberProductPoint.fst y))} ((ofHalfTwistedProd L T).obj N)

variable {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

section Part

variable {G : ClassicalPrestack k} {O : ObjectProperty G.obj}
  (hO : ∀ {a b : G.obj}, (a ⟶ b) → O a → O b)

variable (X ι) in
/-- The points of a part of a prestack with a tuple. -/
def partWithTuples :
    ((ClassicalPrestack.restrictPoints G O hO).prod (pointsStack X ι)).toBasedCategory ⥤ᵇ
      (G.prod (pointsStack X ι)).toBasedCategory :=
  ClassicalPrestack.prodLift ((fiberProductFst _ _).comp (ClassicalPrestack.restrictPointsι G O hO))
    (fiberProductSnd _ _)

omit [CharZero k] in
/-- Such a point as one of the prestack. -/
theorem partWithTuples_bundlePart : deRhamMap (partWithTuples X ι hO) ≫ bundlePart X G ι =
    bundlePart X _ ι ≫ deRhamMap (ClassicalPrestack.restrictPointsι G O hO) :=
  rfl

omit [CharZero k] in
/-- The tuple of such a point. -/
theorem partWithTuples_tuplePart :
    deRhamMap (partWithTuples X ι hO) ≫ Tori.tuplePart G ι = Tori.tuplePart _ ι :=
  rfl

/-- A crystal with a parameter that vanishes over a part has inverse image zero. -/
theorem isZero_partWithTuples
    {N : StableHomotopy (isStableCategory_qcoh (G.prod (pointsStack X ι)).deRham)}
    (hN : ZeroOver {y | O (ClassicalPrestack.FiberProductPoint.fst y)} N) :
    IsZero ((hoPull (deRhamMap (partWithTuples X ι hO))).obj N) :=
  (isZero_pullback_iff _ _).2 fun y ⟨x, hx⟩ => hN y (hx ▸ x.fst.property)

end Part

variable {L : StackLine B} {U : ObjectProperty B.obj} (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)
  {N : HoHalfTwistedProd L (pointsStack X ι)} (hN : vanishingHalfTwistedProd L U _ N)

include hU hN

/-- **Direct images of half-twisted crystals with a parameter** are half-twisted crystals that
vanish where these do. -/
theorem exists_iso_of_isDirectImage {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    {c : Y ⟶ tuplesDeRham X ι}
    {d : prod (squareRootGerbe L).deRham Y ⟶ ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    (hd : d ≫ bundlePart X (squareRootGerbe L) ι = prod.fst _ _)
    (hd' : d ≫ Tori.tuplePart (squareRootGerbe L) ι = prod.snd _ _ ≫ c) (V : sheafColours Y)
    {F : sheafColours (squareRootGerbe L).deRham}
    {a : (colourPullback (prod.fst (squareRootGerbe L).deRham Y)).obj F ⟶
      (colourPullback d).obj ((halfTwistedProdSheaf L _).obj N) ⊗
        (colourPullback (prod.snd (squareRootGerbe L).deRham Y)).obj V} (ha : IsDirectImage _ a) :
    ∃ T, vanishingHalfTwisted L U T ∧ Nonempty ((halfTwistedSheaf L).obj T ≅ F) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨T, ⟨e⟩⟩ := exists_halfTwisted_iso_of_isDirectImage hd hd' N V ha
  let hO {a b : SquareRootPoint L} (f : a ⟶ b) : U a.point → U b.point := hU f.point
  have h₀ := (isZero_colourPullback_iff_of_iso (Iso.refl _) _).2 (isZero_partWithTuples
    (G := squareRootGerbe L) (O := fun a => U (SquareRootPoint.point (L := L) a)) hO hN)
  have h₁ := isZero_of_isDirectImage hY (isIso_lift_bundlePart X _ ι) (isIso_lift_bundlePart X _ ι)
    (partWithTuples_bundlePart hO) (partWithTuples_tuplePart hO) h₀ hd hd' ha
  exact ⟨T, (isZero_restrictCrystals_iff (X := squareRootGerbe L) hO).1
    ((isZero_colourPullback_iff_of_iso e _).1 h₁), ⟨e⟩⟩

variable [Smooth X.hom] [IsProper X.hom] [Finite ι] [Nonempty ι]

/-- **Maps from exterior products** of a half-twisted crystal `S` to those that vanish on a class of
points are seen along exterior products of an arrow if the maps from `S` are seen along it. -/
theorem bijective_exteriorArrow_of_vanishing {A Z : Prestack k}
    {z : A ⟶ (squareRootGerbe L).deRham} {p : Z ⟶ A} {t : Z ⟶ tuplesDeRham X ι}
    (hZ : IsIso (prod.lift p t)) {ζ : Z ⟶ ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    (hp : p ≫ z = ζ ≫ bundlePart X (squareRootGerbe L) ι)
    (ht : ζ ≫ Tori.tuplePart (squareRootGerbe L) ι = t) {S : HoHalfTwisted L} {E : sheafColours A}
    (w : E ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S))
    (hw : ∀ T, vanishingHalfTwisted L U T → Function.Bijective fun φ : S ⟶ T =>
      w ≫ (colourPullback z).map ((halfTwistedSheaf L).map φ))
    (P : sheafColours (tuplesDeRham X ι)) :
    Function.Bijective fun φ :
        (colourPullback (bundlePart X (squareRootGerbe L) ι)).obj ((halfTwistedSheaf L).obj S) ⊗
          (colourPullback (Tori.tuplePart (squareRootGerbe L) ι)).obj P ⟶
            (halfTwistedProdSheaf L _).obj N =>
      exteriorArrow hp ht w P ≫ (colourPullback ζ).map φ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Y, c, hc⟩ := exists_isPerfectCover_tuplesDeRham X ι
  refine bijective_exteriorArrow_comp hp ht w (isIso_lift_bundlePart X _ ι) hZ hc
    (fun {d} hd hd' V _ _ F a ha => ?_) P
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_iso_of_isDirectImage hU hN hc.isPerfectArtinStack hd hd' V ha
  have : (toSheafColours (squareRootGerbe L).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor _)
  have hf : Function.Bijective ((halfTwistedSheaf L).map : (S ⟶ T) → _) :=
    ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).comp
      (.ofFullyFaithful (toSheafColours (squareRootGerbe L).deRham))).map_bijective S T
  refine (Function.Bijective.of_comp_iff _ (e.homToEquiv.bijective.comp hf)).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((colourPullback z).mapIso e).homToEquiv.bijective.comp (hw T hT))
  exact (Category.assoc _ _ _).trans (congrArg (w ≫ ·) ((colourPullback z).map_comp _ _).symm)

end SatakeTheory.MainEquivalence

end
