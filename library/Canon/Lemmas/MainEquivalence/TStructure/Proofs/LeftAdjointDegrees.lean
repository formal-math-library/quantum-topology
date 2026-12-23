import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LanglandsLeftExact
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.TruncatedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.Proofs.Coefficient

/-!
# The left adjoint of a Langlands functor is right exact up to a shift

Representations act at a point of the curve by functors that are exact up to what the Langlands
functor kills.  So the left adjoint takes connective sheaves on local systems to half-twisted
crystals with bounded degrees.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_le_of_connectiveHo`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsStatement LanglandsTheory
  ClassicalLanglands LanglandsSpectral DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor hiding unitObject

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

/-- **The left adjoint of a Langlands functor** takes connective sheaves to half-twisted crystals
with bounded degrees. -/
theorem exists_forall_le_of_connectiveHo
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (hcoeff : IsVacuumCoefficient P θ coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) :
    ∃ d : ℤ, ∀ E, connectiveHo (localSystems X BG) E →
      (halfTwistedTStructure hG L).le d (e.obj E) := by
  have : Algebra.Smooth k Hd := hGd.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have ht := isReadOn_halfTwistedTStructure hG L
  have := ht.isClosedUnderColimitsOfShape_ge (ULift.{u} ℕ) 0
  obtain ⟨T, hT, -⟩ := CoarseFunctor.exists_tStructure_stableHomotopy (isStableCategory_qcoh _)
    (CoarseFunctor.isTStructure_connectiveSheaves (isPerfectArtinStack_localSystems (X := X)
      hGd hη).1)
  have hT' (E) : T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG) := hT E.as.as
  have hcorep : IsCompactlyCorepresented coeff := by
    obtain ⟨_, χ, _, d, _, _, i, -, -, hε, -, h⟩ := hcoeff
    exact ((coefficient_clauses hG _ χ hε (2 * d)).2 coeff h).2.2
  obtain ⟨χ, hχ, h⟩ := exists_bound_of_hasLanglandsLaws hG hGd hη hS hcorep hc hc' hT'
    (t := halfTwistedTStructure hG L) fun _ => ht.exists_isLE_of_factorsFiniteSums
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := CoarseFunctor.exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨n, -, hn⟩ := h hb fun p O F hF =>
    (isZero_langlands_trunc hθ hG hGd hdual hη hL hS hcoeff hc hc' hb p O F).1 hF
  have := CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcorep hc' hc
  exact ⟨n, fun E hE => ((halfTwistedTStructure hG L).le n).prop_of_iso
    (((Adjunction.ofIsRightAdjoint _).leftAdjointUniq adj).app E) (hn E ((hT' E).2 hE))⟩

end SatakeTheory.MainEquivalence

end
