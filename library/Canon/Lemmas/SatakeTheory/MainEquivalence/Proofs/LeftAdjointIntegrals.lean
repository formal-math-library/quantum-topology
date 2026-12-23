import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ColourIntegrals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.TupleIntegrals

/-!
# The left adjoint of a Langlands functor and integrals of colours

Let a Langlands functor have the left adjoint `e`, and let the half-twisted crystal `A` corepresent
its coefficient.  Sheaves on the local systems are built from integrals over tuples of points of
restrictions of colours.  The functor `e` takes such an integral to the integral of the value of the
same colour on `A`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.prop_leftAdjoint_of_integrals`: values at compact sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory ClassicalLanglands
  LanglandsStatement DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor LanglandsSpectral
  LanglandsTheory SatakeTheory.Tori
open DerivedGeometry.Prestack (QCoh sheafClass isStableCategory_qcoh)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {Q : ObjectProperty (HoHalfTwisted L)} [Q.IsTriangulated] [Q.IsStableUnderRetracts]

include hG hGd hη hS in
/-- **Values of the left adjoint** of a Langlands functor at compact sheaves are built from
integrals of colours on the object that corepresents its coefficient. -/
theorem prop_leftAdjoint_of_integrals [Algebra.FiniteType k Hd]
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (Prestack.underlyingPullback
      (Prestack.toPoint (squareRootGerbe L).deRham)) (Ψ ≫ (halfTwisted L).ι))
    (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc' : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c)
    (hQ : ∀ (m : ℕ) {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))},
      IsColourValue hS.1 hG' b → ∀ O, sheafClass O ∈ crystalClasses X BG (Labels.{u} m) →
        ∀ T, IsColourIntegral b O (hoObj A) T → Q T)
    {K : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hK : factorsFiniteSums.{u} _ K) : Q (e.obj K) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc'
  let : e.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
  have : e.IsTriangulated := adj.isTriangulated_leftAdjoint
  have : (Q.inverseImage e).IsStableUnderRetracts := ⟨fun r hY => Q.prop_of_retract (r.map e) hY⟩
  refine prop_of_tupleIntegrals hGd hη (Q.inverseImage e) (fun m I a O hO => ?_) hK
  obtain ⟨b, hb⟩ := exists_isColourValue (hS := hS.1) (hG := hG')
    (leftFibrations_chains (X := X) hG).1
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) m
  obtain ⟨r, r', ⟨a₁⟩, ⟨a₂⟩, h⟩ := exists_sectionsIso hG hGd hη hS hΨ hΨc hA hc hb
  obtain ⟨J, -, ⟨a₃⟩⟩ := exists_halfTwistedIntegral (X := X) (ι := Labels.{u} m) L
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _), StableHomotopy.map_comp
    (hD := isStableCategory_qcoh _), StableHomotopy.map_comp
      (hD := isStableCategory_halfTwistedProd L _)] at i
  have i' := ((a₁.comp a₃).ofNatIsoRight i.symm).leftAdjointUniq ((a₂.comp a).comp adj)
  exact Q.prop_of_iso (i'.app (hoObj O))
    (hQ m hb O hO _ ⟨a₃.unit.app _, a₃.isUniversalArrowTo_unit _⟩)

end SatakeTheory.MainEquivalence
