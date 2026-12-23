import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract
import Canon.Lemmas.SatakeTheory.Existence.Assembly.HalfTwist.Proofs.RegularSums
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Maps between pullbacks to a torsor

Let `v : Y ⟶ BG` be a map to the classifying stack of a connected reductive group, and `q : P ⟶ Y`
the torsor that it gives.  The pushforward of the structure sheaf of `P` is the pullback of the
regular representation, a sum of finite-dimensional ones.  So the maps `q^* U ⟶ q^* M` are known
from the maps `U ⊗ v^* V ⟶ M`, if `U` is compact.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Theorem 2.4;
Theorem 2.3(1).

## Main results

* `SatakeTheory.CoarseFunctor.exists_isColimit_torsor`: the functions on the torsor.

-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral Triangulated.CompactThick InfinityCat.Operators

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A composite into a coproduct vanishes if the middle object is compact and all composites into
the summands vanish. -/
theorem comp_eq_zero_of_isColimit {C : Type*} [Category* C] [Preadditive C] {U U' : C}
    (hU : factorsFiniteSums.{u} C U') (f : U ⟶ U') {J : Type u} {Y : Discrete J ⥤ C} {c : Cocone Y}
    (hc : IsColimit c) (h : ∀ j (t : U' ⟶ Y.obj j), f ≫ t = 0) (g : U' ⟶ c.pt) : f ≫ g = 0 := by
  let Y' (j : J) : C := Y.obj ⟨j⟩
  let e : Discrete.functor Y' ≅ Y := Discrete.natIso fun _ => Iso.refl _
  let hc' := (IsColimit.precomposeHomEquiv e c).symm hc
  have : HasCoproduct Y' := ⟨⟨⟨_, hc'⟩⟩⟩
  let i : c.pt ≅ ∐ Y' := hc'.coconePointUniqueUpToIso (coproductIsCoproduct Y')
  obtain ⟨s, hs⟩ := hU Y' (g ≫ i.hom)
  rw [← cancel_mono i.hom, Category.assoc, ← hs, sigmaRestrict, Preadditive.comp_sum,
    Preadditive.comp_sum, zero_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Category.assoc, ← Category.assoc, Category.assoc f, h ⟨j⟩, zero_comp]

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Y B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (v : Y ⟶ B)

/-- **The functions on a torsor** of a connected reductive group are a sum of pullbacks of
dualisable sheaves on the classifying stack. -/
theorem exists_isColimit_torsor (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) {Γ : sheafColours (torsor η v) ⥤ sheafColours Y}
    (adj : colourPullback (torsor.proj η v) ⊣ Γ) :
    ∃ (J : Type u) (V V' : J → sheafColours B) (a : Cofan fun j => (colourPullback v).obj (V j)),
      (∀ j, Nonempty (ExactPairing (V j) (V' j))) ∧ Nonempty (IsColimit a) ∧
        Nonempty (a.pt ≅ Γ.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  have ha := (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm _ hp ha
  obtain ⟨i⟩ := nonempty_pullback_pushforward_iso _ hp ha adjS v
    (strictPullback.condition v _ hp).symm (strictPullback.isPullback_points v _ hp).flip adj
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton (S.obj (𝟙_ _)))
  obtain ⟨J, V, F, c, hF, ⟨L⟩, hc⟩ := exists_isColimit_regularSheaf hH hη adjS hE
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hE
  let T := toSheafColours B
  have : T.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor B)
  have : PreservesColimitsOfShape (Discrete J) (colourPullback v) :=
    Tori.preservesCoproducts_pullbackColourMap (hq := hm) v J
  choose V' hV' using fun j => exists_exactPairing_of_isRepresentationClass hη (V j)
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  choose o ho using fun j => exists_sheafClass_eq (x (degreeZero (V' j)))
  refine ⟨J, fun j => T.obj (hoObj (F j)), fun j => T.obj (hoObj (o j)),
    Cofan.mk _ fun j => (T ⋙ colourPullback v).map (c.inj j),
    fun j => (hV' j).2 (hF j) (show IsRepresentationClass η _ (sheafClass (o j)) from ho j ▸ hx _),
    ⟨isColimitCofanMkObjOfIsColimit (T ⋙ colourPullback v) _ _ L⟩,
    ⟨(T ⋙ colourPullback v).mapIso (eqToIso hc) ≪≫ (colourPullback v).mapIso j ≪≫ i⟩⟩

end SatakeTheory.CoarseFunctor

end
