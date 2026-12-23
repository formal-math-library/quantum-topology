import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstructedRealisations
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.IndependentChoices
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.NaiveExistence
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.ValueComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeUnique

/-!
# The naive Satake functor is the Satake functor

The geometric Satake equivalence at a point spreads along a curve with a square root of the
canonical bundle.  The map of families with these values over one moving point exists.  It is a
Satake functor, and it is unique up to natural equivalence over the operators: its values are those
of Satake functors constructed from the same data, and these do not depend on the data.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
Proposition 4.4.4.

## Main results

* `SatakeTheory.existsUnique_isNaiveSatake`: **the naive Satake functor**.
* `SatakeTheory.IsNaiveSatake.isSatakeMap`: it is a Satake functor.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Simplicial DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel SatakeTheory.LocalHecke
  SatakeTheory.MainEquivalence
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory HasDerivedCategory.standard

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  {S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Maps that are equivalent to Satake functors** over the operators are Satake functors, if they
are the identity on tuples. -/
theorem isSatakeMap_of_areNaturallyEquivalentOver {P : HopfAlgebra.BorelTorus k H Λ}
    {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} (hS : IsSatakeMap P Pd η S)
    (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S')
    (ht : IsIdentityOnTuples S') : IsSatakeMap P Pd η S' := by
  obtain ⟨hp, -, hperv, hsimple, hdelta, hd, -⟩ := hS
  have := hd.1.2
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hd.1.1
  have := hq.1
  have hproj (F : (representationFamily X W) _⦋0⦌) : (S.app _ F).1.1 = (S'.app _ F).1.1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h) (Opposite.op ⦋0⦌)) F
    exact h.symm
  refine isSatakeMap_of_hasSatakeValues ⟨preservesValuesAndColimits_of_areNaturallyEquivalentOver
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hd.1.1)) h hp, ht,
    fun n V F hF hM => ?_, fun V μ F hV hμ hF hM x => ?_, fun V F hV hV' hF hM x => ?_, hd⟩
  all_goals
    have hM' := (hproj F).trans hM
    obtain ⟨i⟩ := nonempty_grassmannianRestriction_iso h F hM' hM
  · exact isShiftedPerverse_of_retract (Retract.ofIso i.symm) (hperv n V F hF hM')
  · exact isSimpleOfWeightAt_of_iso i.symm x ((vertex_mem_fullSubcomplex_iff _).1 (S'.app _ F).2)
      (hsimple V μ F hV hμ hF hM' x)
  · exact isDeltaAtUnit_of_iso i.symm x (hdelta V F hV hV' hF hM' x)

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {hH : HopfAlgebra.IsReductive k H} {θ : CanonicalSquareRoot X.hom}

variable (η P Pd hH θ) in
/-- The sheaf `G` over one moving point is the value on `V` of a Satake functor that is constructed
from the Satake category and the square root `θ` of the canonical bundle. -/
def IsConstructedValue (V : FDComod.{u, u} k A)
    (G : HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X))) : Prop :=
  haveI := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  ∃ (ι : Type) (C : ι → HalfFormChart θ) (hC : ∀ x, ∃ i, x ∈ (C i).domain) (F : AdjointForm k H)
    (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (CrystalPoint.schemePrestack Y.obj)) (_ : AreMonoidalComparisons E)
    (T : ConstructedSatake hH (.ofCharts C hC) F (leftFibrations_chains hH).1 E P.toBorelTorus
      Pd.toBorelTorus η) (i : T.functor.toFunctor.obj V ≅ G),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom

/-- **Maps with the values of constructed Satake functors** on irreducible representations, for one
square root of the canonical bundle, are naturally equivalent over the operators. -/
theorem areNaturallyEquivalentOver_of_isConstructedValue (hA : HopfAlgebra.IsReductive k A)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    (hS : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X)
      S) (hSt : IsIdentityOnTuples S)
    (hS' : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X)
      S') (hSt' : IsIdentityOnTuples S')
    (h : ∀ Φ ∈ [S, S'], ∀ V : FDComod.{u, u} k A, Simple V → ∃ v : (representationFamily X W) _⦋0⦌,
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v ∧
        IsConstructedValue η P Pd hH θ V
          ((mapHo (Φ ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v))) :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S' := by
  have := hA.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hH
  obtain ⟨-, -, ι, C, hC, F, E, hE, T, -⟩ := h S (by simp) (𝟙_ _)
    (FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit)
  refine areNaturallyEquivalentOver_fullSubfamily (T.areNaturallyEquivalentOver_of_values
    (preservesValuesAndColimits_comp hS hι) (preservesValuesAndColimits_comp hS' hι) hA hη hSt hSt'
    ?_)
  have key (Φ) (hΦ : Φ ∈ [S, S']) (V : FDComod.{u, u} k A) (hV : Simple V) :
      ∃ v : (representationFamily X W) _⦋0⦌,
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v ∧
          ∃ i : T.functor.toFunctor.obj V ≅
              (mapHo (Φ ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨v, hv, _, _, _, _, _, hE', T', i, hi⟩ := h Φ hΦ V hV
    obtain ⟨j, hj⟩ := ConstructedSatake.exists_iso_of_simple hA hdual hV hη T T' hE.toAreComparisons
      hE.keepsExternalProducts.takesExternalFunctors hE'.toAreComparisons
    exact ⟨v, hv, j ≪≫ i, IsHomLift.comp_of_lift_id _ _ j.hom i.hom⟩
  exact List.forall_mem_cons.2 ⟨key S (by simp), List.forall_mem_singleton.2 (key S' (by simp))⟩

namespace IsNaiveSatake

variable (hS : IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S)
  (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)

include hS hA hdual hη

/-- **The values of a naive Satake functor** on irreducible representations are those of Satake
functors constructed from the same data. -/
theorem isConstructedValue {V : FDComod.{u, u} k A} (hV : Simple V) {v}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) :
    IsConstructedValue η P Pd hH θ V
      ((mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v)) := by
  have := hH.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  obtain ⟨-, -, ρ, _, C, _, hρ, ⟨j, hj⟩, hC, h⟩ := hS
  obtain ⟨N, ⟨E, L, hE, hL, ⟨e⟩⟩, ι, D, hD, F, i, hi⟩ := h V v hv
  obtain ⟨T, rfl⟩ := exists_constructedSatake_of_place hH (.ofCharts D hD) F
    (leftFibrations_chains hH).1 hA hE.isCrystalComparison hE.isLocalization hE.nonempty_pullback
      hE.map_smul hE.nonempty_unit hE.keepsExternalProducts hdual hη hρ hj
  obtain ⟨μ, hμ, -⟩ := ((representationsOfReductiveGroups_proved k A _ hA Pd.toBorelTorus).2.1 V
    hV).2.1
  have hμ' := isDominant_of_isHighestWeight hH hA hdual hμ
  obtain ⟨f⟩ := (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hH P.toBorelTorus
    T.realisation hμ' hμ' (T.isIntersectionCohomologySystem μ V hV hμ)
      (hC.isIntersectionCohomologySystem μ V hV hμ)).2 rfl
  obtain ⟨g⟩ := LatticeCrystals.nonempty_toCrystals_obj_iso (T.crystal_eq.trans hL.symm)
    (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k f
  let f' := (stepSheaf hH (.ofCharts D hD) F (leftFibrations_chains hH).1).mapIso (g ≪≫ e.symm)
  have : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) f'.hom :=
    isHomLift_stepSheaf_map hH _ F _ _
  refine ⟨ι, D, hD, F, E, hE, T, ?_⟩
  rw [T.toFunctor_eq]
  exact ⟨f' ≪≫ i, IsHomLift.comp_of_lift_id _ _ f'.hom i.hom⟩

/-- **Naive Satake functors** for one square root of the canonical bundle are naturally equivalent
over the operators. -/
theorem areNaturallyEquivalentOver
    (hS' : IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S') :
    AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S' := by
  have := hA.1
  obtain ⟨R, -, -, -, hR⟩ := exists_representationLabels X hη
  have key {Φ : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
      (hΦ : IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η Φ) (V : FDComod.{u, u} k A)
      (hV : Simple V) :=
    (hR V).imp fun v hv => And.intro hv.2 (hΦ.isConstructedValue hA hdual hη hV hv.2)
  exact areNaturallyEquivalentOver_of_isConstructedValue hA hdual hη hS.1 hS.2.1 hS'.1 hS'.2.1
    (List.forall_mem_cons.2 ⟨key hS, List.forall_mem_singleton.2 (key hS')⟩)

/-- **Naive Satake functors are Satake functors.** -/
theorem isSatakeMap : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S := by
  obtain ⟨_, h, h'⟩ := exists_isNaiveSatake hH hA hdual hη θ
  exact isSatakeMap_of_areNaturallyEquivalentOver h'
    (h.areNaturallyEquivalentOver hA hdual hη hS) hS.2.1

end IsNaiveSatake

/-- **The naive Satake functor** exists, it is a Satake functor, and it is unique up to natural
equivalence over the operators. -/
theorem existsUnique_isNaiveSatake (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    (θ : CanonicalSquareRoot X.hom) :
    ∃ S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S ∧
        IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ∧
          ∀ S', IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S' →
            AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S' S := by
  obtain ⟨S, hS, hS'⟩ := exists_isNaiveSatake hH hA hdual hη θ
  exact ⟨S, hS, hS', fun _ h => h.areNaturallyEquivalentOver hA hdual hη hS⟩

end SatakeTheory

end
