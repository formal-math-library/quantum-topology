import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviColours
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Inverse images of integrals of products

A map `r : W ⟶ W'` of targets gives a map from local systems with values in `W` to those with values
in `W'`.  Along this map, integrals of products of crystals and of values at the points go to such
integrals, if the sheaves on `W'` restrict to the given sheaves on `W`.  This holds for the sheaves
of representations and a map of classifying stacks that a homomorphism of groups induces.

## Main results

* `SatakeTheory.MainEquivalence.IsProductColour.inverseImage`
* `SatakeTheory.MainEquivalence.nonempty_restrictRep_iso`: sheaves of representations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori SatakeTheory.CoarseFunctor DerivedGeometry.Prestack
open LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {W W' : Prestack k} {r : W ⟶ W'}

variable (X r) in
/-- Local systems with tuples of points, along a map of values. -/
abbrev mapWithTuples (ι : Type u) : localSystemsWithTuples X W ι ⟶ localSystemsWithTuples X W' ι :=
  prod.map (localSystemsMap X r) (𝟙 (tuplesDeRham X ι))

/-- Diagonals. -/
theorem mapWithTuples_comp_tupleChange {ι κ : Type u} (φ : ι → κ) :
    mapWithTuples X r κ ≫ tupleChange X W' φ = tupleChange X W φ ≫ mapWithTuples X r ι := by
  rw [tupleChange_eq_map, tupleChange_eq_map]
  refine (prodMap_comp_prodMap _ _ _ _).trans (Eq.trans ?_ (prodMap_comp_prodMap _ _ _ _).symm)
  simp only [Category.comp_id, Category.id_comp]

/-- Values at the points. -/
theorem mapWithTuples_comp_entryValue {ι : Type u} (i : ι) :
    mapWithTuples X r ι ≫ restrictToTuple X W' ι ≫ entryValue X W' i =
      (restrictToTuple X W ι ≫ entryValue X W i) ≫ r := by
  have h : mapWithTuples X r ι ≫ prod.map (𝟙 (localSystems X W')) (entryPoint X i) =
      prod.map (𝟙 (localSystems X W)) (entryPoint X i) ≫
        prod.map (localSystemsMap X r) (𝟙 (schemeDeRham X)) := by
    refine (prodMap_comp_prodMap _ _ _ _).trans (Eq.trans ?_ (prodMap_comp_prodMap _ _ _ _).symm)
    simp only [Category.comp_id, Category.id_comp]
  refine (congrArg (_ ≫ ·) (restrictToTuple_entryValue X W' i)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ r) (restrictToTuple_entryValue X W i)).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (prodMap_localSystemsMap_universal X r)).trans
      (Category.assoc _ _ _).symm)))

variable [CharZero k] {A A' : Type*} [Category* A] [Category* A']
  {V : A ⥤ sheafColours W} {V' : A' ⥤ sheafColours W'}
  (hr : ∀ U : A', ∃ U₀ : A,
    Nonempty (V.obj U₀ ≅ (LanglandsSpectral.colourPullback r).obj (V'.obj U)))

include hr

/-- Inverse images of products are products. -/
theorem ColourProduct.exists_nonempty_iso {ι : Type u} (M : ColourProduct A' X ι) :
    ∃ M₀ : ColourProduct A X ι, Nonempty (M₀.colour V ≅
      (LanglandsSpectral.colourPullback (mapWithTuples X r ι)).obj (M.colour V')) := by
  induction M with
  | crystal P =>
    exact ⟨.crystal P, ⟨eqToIso (colourPullback_obj_comp
      ((prod.map_snd _ _).trans (Category.comp_id _)) P).symm⟩⟩
  | value i U =>
    obtain ⟨U₀, ⟨e⟩⟩ := hr U
    refine ⟨.value i U₀, ⟨(LanglandsSpectral.colourPullback (tupleChange X W fun _ => i)).mapIso
      ((LanglandsSpectral.colourPullback _).mapIso e) ≪≫ eqToIso ?_⟩⟩
    exact ((congrArg _ (colourPullback_obj_comp (mapWithTuples_comp_entryValue _).symm _)).trans
      (colourPullback_obj_comp rfl _)).trans (((colourPullback_obj_comp
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (mapWithTuples_comp_tupleChange _)).trans (Category.assoc _ _ _))) _).symm.trans
            (congrArg _ (colourPullback_obj_comp rfl _).symm)))
  | tensor M N hM hN =>
    obtain ⟨M₀, ⟨e⟩⟩ := hM
    obtain ⟨N₀, ⟨e'⟩⟩ := hN
    exact ⟨.tensor M₀ N₀, ⟨(e ⊗ᵢ e') ≪≫ Functor.Monoidal.μIso _ _ _⟩⟩

/-- **Inverse images of integrals of products** are such integrals. -/
theorem IsProductColour.inverseImage [IsProper X.hom] {N} (h : IsProductColour V' N) :
    IsProductColour V ((inverseImage (localSystemsMap X r)).obj N) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨m, M, η, hη⟩ := h
  obtain ⟨M₀, ⟨e⟩⟩ := M.exists_nonempty_iso hr
  have hu := isUniversalArrowTo_prodMap hm (isUniversallyLeftAdjointable_prodFst_tuplesDeRham
    (S := localSystems X W') X _) (localSystemsMap X r) hη
  let i : (pullbackColourMap hm (localSystemsMap X r)).obj ((toColours _).obj N) ≅
    (toColours _).obj ((MainEquivalence.inverseImage (localSystemsMap X r)).obj N) :=
      ((hoToColoursSquare hm (localSystemsMap X r)).app N).symm
  exact ⟨m, M₀, e.hom ≫ _, (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff i.hom _).2 hu)⟩

omit hr in
/-- Sheaves of representations, along a homomorphism of groups. -/
theorem nonempty_restrictRep_iso {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} {η : classifyingPoints k H ⟶ W'.obj}
    {η' : classifyingPoints k H' ⟶ W.obj} (hη : IsClassifyingStack k H' η')
    (hr : IsInducedClassifyingMap π η' η r) {V : FDComod.{u, u} k H' ⥤ sheafColours W}
    (hV : ∀ U, IsRepresentationClass η' (degreeZero U) (toSkeleton (V.obj U)))
    {V' : FDComod.{u, u} k H ⥤ sheafColours W'}
    (hV' : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V'.obj U)))
    (U : FDComod.{u, u} k H) : Nonempty (V.obj (restrictRep π U) ≅
      (LanglandsSpectral.colourPullback r).obj (V'.obj U)) := by
  have h := (hV _).unique hη (isRepresentationClass_restrictRep hr (hV' U))
  rw [← toSkeleton_colourPullback] at h
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h

end SatakeTheory.MainEquivalence
