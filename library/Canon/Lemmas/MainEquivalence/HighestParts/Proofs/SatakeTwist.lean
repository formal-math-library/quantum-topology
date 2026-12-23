import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.PointLines
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TwistedPerverse
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TwistClass
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Twists of Satake functors

The composite of a Satake functor with the twist by a local system of the centre of the dual group
is a Satake functor.  The twist multiplies the sheaf of an irreducible representation by a line
bundle over the curve, which is trivial at each point.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `MainEquivalence.isSatakeMap_twist`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.LocalHecke SSet

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {A : Type u} [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  (hA : HopfAlgebra.IsReductive k A) {Pd : BorelTorus k A (Module.Dual ℤ Λ)} {Hz : Type u}
  [CommRing Hz] [HopfAlgebra k Hz] {i : A →ₐc[k] Hz} {hi : IsCentreInclusion i}
  {BG BZ : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  (hη : IsClassifyingStack k A η) (hηZ : IsClassifyingStack k Hz ηZ)
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj} (hm : IsCentralAction η ηZ hi m)
  (τ : LanglandsStatement.schemeDeRham X ⟶ BZ)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

include hH hA hη hηZ hm

/-- **At a rational point the value on an irreducible representation** does not change under a
twist. -/
theorem nonempty_fibreRestriction_twist_iso
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hS' : IsIdentityOnTuples S) {V : FDComod.{u, u} k A}
    (hV : Simple V) {v : (representationFamily X BG) _⦋0⦌}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) (hM)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ hM', Nonempty (hoObj (fibreRestriction
      (S.app _ ((representationFamily.twist X m τ).app _ v)).1 hM x) ≅
        hoObj (fibreRestriction (S.app _ v).1 hM' x)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hF : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hF.1
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨l, l', hll', hl, hl', hlc⟩ := exists_centralLine hA hη hηZ hm τ hV (hc V)
  have hy := twistedIndex_value (n := 0) (b := true) hS
    ⟨v, (vertex_mem_fibre_iff _ _ _).2 hv.choose⟩
  exact ⟨ComposableArrows.ext₀ hy, nonempty_fibreRestriction_iso_of_line hL x
    (pullbackClass_point_eq_one_of_mul hll' hl.1 hl'.1) (crystalClass_twist hL hH hF hη hS hS'
      (hc V) hv hlc hy (congrArg (fun σ => σ.obj 0) hM))⟩

/-- **A twist of a Satake functor by the centre is a Satake functor.** -/
theorem isSatakeMap_twist (hS : IsSatakeMap P Pd η S) :
    IsSatakeMap P Pd η (representationFamily.twist X m τ ≫ S) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hS
  refine isSatakeMap_of_hasSatakeValues
    ⟨preservesValuesAndColimits_comp (preservesValuesAndColimits_centralTwist hη hηZ hm τ) h₁,
    isIdentityOnTuples_twist_comp m τ h₂,
    sendsRepresentationsToPerverse_twist hH hA hη hηZ hm τ h₁ h₂ h₃,
    fun V μ v hV hμ hv hM x => ?_, fun V v hV hV' hv hM x => ?_, h₆⟩
  · obtain ⟨hM', ⟨i⟩⟩ := nonempty_fibreRestriction_twist_iso hH hA hη hηZ hm τ h₁ h₂ hV hv hM x
    have h := h₄ V μ v hV hμ hv hM' x
    exact ⟨h.1, isSimplePerverse_of_iso i h.2.1, isSupportedIn_of_retract (.ofIso i) h.2.2.1,
      fun h' => h.2.2.2.1 (isSupportedIn_of_retract (.ofIso i.symm) h'),
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
        ((representationFamily.twist X m τ ≫ S).app _ v).2⟩
  · obtain ⟨hM', ⟨i⟩⟩ := nonempty_fibreRestriction_twist_iso hH hA hη hηZ hm τ h₁ h₂
      (FDComod.simple_of_finrank_eq_one _ hV) hv hM x
    exact (h₅ V v hV hV' hv hM' x).imp fun _ h => ⟨h.1, isDeltaCrystal_of_iso i h.2⟩

end MainEquivalence

end
