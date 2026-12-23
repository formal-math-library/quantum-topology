import Canon.Lemmas.MainEquivalence.Comparison.Proofs.SimpleGroups
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.AnisotropicUnits
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.InvertibleUnit
import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.LocalSystems.IrreducibleFamilies
import Canon.Lemmas.MainEquivalence.Slice.Proofs.ClassUnits
import Canon.Lemmas.MainEquivalence.TypeA.IrreducibleClasses

/-!
# The left adjoints of the Langlands functors are fully faithful

This is proved by induction over the number of simple roots.  For a simple, simply connected group
the left adjoint is fully faithful at the reducible local systems, then at the irreducible ones that
have a reducible one in their class, then at all others, which exist in type A only.  Isogenies and
products give the other groups with as many simple roots.

## Main results

* `SatakeTheory.MainEquivalence.isIso_unit_of_isSimplyConnectedSimple`: simple, simply connected
  groups.
* `SatakeTheory.MainEquivalence.hasInvertibleUnits_all`: all groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack SSet.ArrowRetraction

open _root_.MainEquivalence (IsSimplyConnectedSimple isKilling_of_closure_positiveCoroots)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

/-- **Simple, simply connected groups**: the left adjoint of a Langlands functor is fully faithful,
if this is known for the groups with less simple roots. -/
theorem isIso_unit_of_isSimplyConnectedSimple
    [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})} {θ : X.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (hP : IsSimplyConnectedSimple P)
    (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard) : IsIso adj.unit := by
  obtain ⟨f, hf⟩ := exists_isLocalSystemDictionary (X := X) hGd hη
  have hred := fun (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))))
    (hA : IsField A.toBunPoint.algebra) (hA' : ¬ A.IsIrreducible) =>
      hasUnitAt_of_not_isIrreducible hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf hM hA hA'
  have hirr {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
      (hA' : A.IsIrreducible) : HasUnitAt e f A := by
    by_cases h : IsAnisotropic A
    · obtain ⟨m, α, hα⟩ := exists_isTypeA_of_forall_isIrreducible hG hGd hdual
        hP.nonempty_simpleRoots hP.eq_simpleRoots h.1 h.2
      exact hasUnitAt_of_isAnisotropic hG hGd hdual hθ hθω hη hL hS hcoeff hc hc' adj hf
        hP.closure_positiveCoroots hα hM h
    · simp only [IsAnisotropic, hA, true_and, not_forall] at h
      obtain ⟨B, hB, hAB, hB'⟩ := h
      exact hasUnitAt_of_sameClass hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf
        hP.closure_positiveCoroots hred hA hA' hB hB' hAB
  refine isIso_unit_of_localSystemPoints hG hGd hη hL hS hc hc' adj hf fun A hA => ?_
  by_cases hA' : A.IsIrreducible
  · obtain ⟨C, _, hC, ⟨m⟩⟩ := LocalSystemPoint.exists_finiteType_of_isIrreducible hGd hA hA'
    exact hasUnitAt_of_isClosedPoint hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf hC
      (fun B hB ⟨m'⟩ => hirr hB (hC.of_hom m')) hA m
  · exact hred A hA hA'

variable (X) in
/-- The left adjoints are fully faithful for all groups with less than `n` simple roots. -/
theorem hasSmallerInvertibleUnits (n : ℕ) : HasSmallerInvertibleUnits X n := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro H _ _ _ _ Λ _ _ _ Hd _ _ _ _ P Pd hG hGd hdual hn
    have hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard :=
      fun H _ _ _ _ Λ _ _ _ Hd _ _ _ _ P Pd hG hGd hdual h =>
        ih H Λ Hd P Pd hG hGd hdual (h.trans_le (Nat.le_of_lt_succ hn))
    refine hasInvertibleUnits_of_simple hG hGd hdual hM ?_
    intro H _ _ _ _ Λ _ _ _ Hd _ _ _ _ P' Pd' hG hGd hdual hs hP' θ BG η L S coeff c hθ hθω hη hL hS
      hcoeff hc hc' e adj
    have := isKilling_of_closure_positiveCoroots hGd hdual hs.closure_positiveCoroots
    exact isIso_unit_of_isSimplyConnectedSimple hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hs
      (hP' ▸ hM)

/-- **The left adjoint of each Langlands functor is fully faithful.** -/
theorem hasInvertibleUnits_all (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd) : HasInvertibleUnits X P Pd :=
  hasSmallerInvertibleUnits X _ H Λ Hd P Pd hG hGd hdual (Nat.lt_succ_self _)

end SatakeTheory.MainEquivalence
