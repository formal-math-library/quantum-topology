import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.SatakeTwist
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.ConstantValues
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.NaiveUniqueness
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.Uniqueness
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.MateWords

/-!
# Satake functors and the naive Satake functor

The naive Satake functor on a smooth projective curve takes a representation to its image under the
geometric Satake equivalence at a point, spread along the curve.  A Satake functor need not have
such values, because a twist by a local system of the centre of the dual group changes them.  This
is the only difference.  So Satake functors are the twists of the naive one, and a Satake functor is
naturally equivalent to the naive one exactly if its values over one moving point are constant along
the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
Proposition 4.4.4.

## Main results

* `SatakeTheory.isSatakeMap_and_isSpread_iff`: **Satake functors with constant values**.
* `SatakeTheory.isSatakeMap_iff_exists_twist`: **Satake functors are twists** of the naive one.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel SatakeTheory.MainEquivalence
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory HasDerivedCategory.standard

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hH : HopfAlgebra.IsReductive k H} {θ : CanonicalSquareRoot X.hom}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {S S₀ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- A sheaf over one moving point that is isomorphic to one that a crystal spreads to is one as
well. -/
theorem IsSpread.of_iso {N : Crystals (loopPrestack k H (Fin 2))}
    {G G' : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))} (h : IsSpread hH θ N G)
    (i : G ≅ G') (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    IsSpread hH θ N G' := by
  obtain ⟨ι, C, hC, F, j, hj⟩ := h
  exact ⟨ι, C, hC, F, j ≪≫ i, IsHomLift.comp_of_lift_id _ _ j.hom i.hom⟩

variable (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)

include hA hdual hη

/-- **A value of a Satake functor that is constant along the curve** is that of a constructed Satake
functor, if the representation is irreducible. -/
theorem IsSpread.isConstructedValue (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {V : FDComod.{u, u} k A} (hV : Simple V) {v}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) {N}
    (h : IsSpread hH θ N
      ((mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v))) :
    IsConstructedValue η P Pd hH θ V
      ((mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v)) := by
  have := hH.1
  have := hA.1
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨ι, C, hC, F, i, hi⟩ := h
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, hEr⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have hE' : AreMonoidalComparisons E :=
    { isCrystalComparison := hE
      isLocalization := hloc
      nonempty_pullback := hpull
      nonempty_unit := hE₀
      extendsReductionPoints := hEr
      keepsExternalProducts := hext
      map_smul := hEc }
  obtain ⟨T⟩ := nonempty_constructedSatake hH (.ofCharts C hC) F
    (leftFibrations_chains (X := X) hH).1 hA hE hloc hpull hEc hE₀ hext hdual hη
  exact ⟨ι, C, hC, F, E, hE', T, ConstructedSatake.exists_iso_of_stepSheaf hA hdual hV hη T
    hE'.toAreComparisons hext.takesExternalFunctors hS hv i hi⟩

/-- **The naive Satake functor is the Satake functor with constant values.**  Let `S₀` be the naive
Satake functor for a square root `θ` of the canonical bundle of the curve.  It exists and is unique
up to equivalence (`existsUnique_isNaiveSatake`).  A map `S` of families is a Satake functor whose
values on irreducible representations over one moving point are constant along the curve if and only
if it is the identity on tuples and naturally equivalent over the operators to `S₀`.

A value is constant if some crystal on pairs of bundles on a formal disc spreads to it: where the
disc of the point has a coordinate and a generator of `θ`, it is the pullback of this crystal.  Like
`S₀`, a Satake functor is equal to the identity on tuples, and a map that is only naturally
equivalent to `S₀` need not be, so the right side asks for it. -/
theorem isSatakeMap_and_isSpread_iff
    (hS₀ : IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S₀) :
    (IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ∧
      ∀ (V : FDComod.{u, u} k A) v, Simple V →
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
          ∃ N, IsSpread hH θ N
            ((mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v))) ↔
      IsIdentityOnTuples S ∧ AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S₀ := by
  have := hA.1
  refine ⟨fun ⟨hS, h⟩ => ⟨hS.2.1, ?_⟩, fun ⟨ht, h⟩ => ?_⟩
  · obtain ⟨R, -, -, -, hR⟩ := exists_representationLabels X hη
    refine areNaturallyEquivalentOver_of_isConstructedValue (hH := hH) (θ := θ) hA hdual hη hS.1
      hS.2.1 hS₀.1 hS₀.2.1 (List.forall_mem_cons.2 ⟨fun V hV => ?_, List.forall_mem_singleton.2
        fun V hV => (hR V).imp fun v hv => ⟨hv.2, hS₀.isConstructedValue hA hdual hη hV hv.2⟩⟩)
    obtain ⟨v, -, hv⟩ := hR V
    obtain ⟨N, hN⟩ := h V v hV hv
    exact ⟨v, hv, hN.isConstructedValue hA hdual hη hS hV hv⟩
  · have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
    have : InnerFibration (automorphicFamily.proj k H X) :=
      (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    have h' := areNaturallyEquivalentOver_symm h
    have hS := isSatakeMap_of_areNaturallyEquivalentOver (hS₀.isSatakeMap hA hdual hη) h' ht
    refine ⟨hS, fun V v _ hv => ?_⟩
    obtain ⟨-, -, ρ, _, C, _, -, -, -, hN⟩ := hS₀
    obtain ⟨N, -, hN⟩ := hN V v hv
    have hS₁ := hS.1
    obtain ⟨i, hi⟩ := CoarseFunctor.exists_iso_mapHo h' (HomotopyCategory.mk v) (S := steps 1)
      (_root_.MainEquivalence.twistedIndex_value (n := 0) (b := true) hS₁
        ⟨v, (vertex_mem_fibre_iff _ _ _).2 hv.choose⟩)
    exact ⟨N, hN.of_iso ((mapHo (automorphicFamily k H X).ι).mapIso i) (Hecke.isHomLift_map
      ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor
        (preservesValuesAndColimits_automorphicInclusion (X := X) hH).choose)) hi)⟩

/-- **Satake functors are the twists of the naive Satake functor** by local systems of the centre of
the dual group: a map of families is one if and only if it is the identity on tuples and naturally
equivalent over the operators to such a twist. -/
theorem isSatakeMap_iff_exists_twist
    (hS₀ : IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S₀) :
    IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ↔ IsIdentityOnTuples S ∧
      ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
        (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
        (_ : IsClassifyingStack k Hz ηZ)
        (m : Over.mk (Limits.pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
        (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
        AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S
          (representationFamily.twist X m τ ≫ S₀) := by
  have := hA.1
  have hS₁ := hS₀.isSatakeMap hA hdual hη
  refine ⟨fun hS => ⟨hS.2.1, MainEquivalence.exists_twist_of_isSatakeMap hH hA θ hdual hη hS₁ hS⟩,
    ?_⟩
  rintro ⟨ht, Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm, τ, h⟩
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  exact isSatakeMap_of_areNaturallyEquivalentOver
    (_root_.MainEquivalence.isSatakeMap_twist hH hA hη hηZ hm τ hS₁)
      (areNaturallyEquivalentOver_symm h) ht

end SatakeTheory

end
