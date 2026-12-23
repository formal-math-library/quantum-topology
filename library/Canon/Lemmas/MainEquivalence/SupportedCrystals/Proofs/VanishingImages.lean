import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SeenAtFields
import Canon.Lemmas.MainEquivalence.Truncation.FiniteTypePoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Images of crystals that vanish over an open part

The image of a crystal along a morphism of prestacks in groupoids vanishes over an open part of the
target, if the crystal vanishes at the points over fields that lie above it.

## Main results

* `MainEquivalence.zeroOver_of_forall_vanishesAt`: a crystal that vanishes at points over fields.
* `MainEquivalence.zeroOver_of_vanishesAt`: the image of a crystal.
-/

noncomputable section

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsι)
open SatakeTheory.OneLabel (ZeroOver crystalPullback zeroOver_of_isZero_crystalPullback)
open SSet (hoObj)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}

/-- **A crystal vanishes over an open part** if it does so at the points over fields. -/
theorem zeroOver_of_forall_vanishesAt
    (hW : ∀ x : W.obj, IsReduced (W.p.obj x) →
      ∃ a : W.obj, Nonempty (a ⟶ x) ∧ Algebra.FiniteType k (W.p.obj a))
    {O : ObjectProperty W.obj} (hO : W.IsOpenPart O) {M : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ a, O a → IsField (W.p.obj a) → VanishesAt (sheafClass M) a) :
    ZeroOver {a | O a} (hoObj M) := by
  let ι := restrictPointsι W O hO.of_hom
  have hs : IsSeenAtFields (restrictPoints W O hO.of_hom) :=
    isSeenAtFields_of_exists_hom fun x hx => by
      obtain ⟨a, ⟨m⟩, ha⟩ := hW x.obj hx
      obtain ⟨y, hy, hy', ⟨n⟩⟩ := hO.exists_finiteType m x.property
      exact ⟨⟨y, hy⟩, ⟨O.homMk n⟩, hy'⟩
  have hz : IsZeroAtFields Set.univ ((crystalPullback ι).obj (hoObj M)).as.as :=
    isZeroAtFields_iff_vanishesAt.2 fun a _ ha =>
      pullbackClass_sheafClass (deRhamMap ι) M ▸ (vanishesAt_pullbackClass_iff ι).2
        (h _ a.property ha)
  exact fun y hy => zeroOver_of_isZero_crystalPullback (hs _ fun a ha => hz a trivial ha) y
    ⟨⟨_, hy⟩, rfl⟩

variable {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **Images of crystals vanish** over an open part if the crystals vanish at the points over
fields above it. -/
theorem zeroOver_of_vanishesAt (hb : IsUniversallyLeftAdjointable (deRhamMap b))
    (hW : ∀ x : W.obj, IsReduced (W.p.obj x) →
      ∃ a : W.obj, Nonempty (a ⟶ x) ∧ Algebra.FiniteType k (W.p.obj a))
    {U : ObjectProperty V.obj} (hU : V.IsOpenPart U) {M : sheafColours W.deRham}
    {N : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    {u : M ⟶ (colourPullback (deRhamMap b)).obj ((toSheafColours _).obj (hoObj N))}
    (hu : (colourPullback (deRhamMap b)).IsUniversalArrowTo u)
    (h : ∀ a : W.obj, IsField (W.p.obj a) → U (b.obj a) → VanishesAt (toSkeleton M) a) :
    ZeroOver {a | U a} (hoObj N) := by
  have : (toSheafColours W.deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor W.deRham)
  let m := (toSheafColours W.deRham).objPreimage M
  let i : (toSheafColours W.deRham).obj m ≅ M := (toSheafColours W.deRham).objObjPreimageIso M
  let e := (InfinityCat.Operators.underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback (deRhamMap b))).app (hoObj N)
  obtain ⟨v, hv⟩ := (toSheafColours W.deRham).map_surjective (i.hom ≫ u ≫ e.hom)
  have hv' : (toSheafColours W.deRham).map v ≫ e.inv = i.hom ≫ u :=
    (congrArg (· ≫ e.inv) hv).trans (by simp)
  refine zeroOver_of_isUniversalArrowTo hb hU.of_hom (K := m) (η := v)
    (zeroOver_of_forall_vanishesAt hW (hU.inverseImage b) (M := m.as.as) fun a ha ha' => ?_)
    ((isUniversalArrowTo_colourPullback_iff (deRhamMap b) v).1
      (hv' ▸ (Functor.IsUniversalArrowTo.precomp_iff i.hom u).2 hu))
  exact (congrArg (VanishesAt · a) (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)).mpr
    (h a ha' ha)

end MainEquivalence
