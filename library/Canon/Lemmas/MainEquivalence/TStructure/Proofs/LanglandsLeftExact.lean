import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LeftExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Langlands functors are left exact up to a shift

Let a Langlands functor kill the part of negative degrees of the values of the representations at
the points of the curve at the half-twisted crystals of degrees at least zero.  Then it lowers the
degrees of all half-twisted crystals by a bounded number, and its left adjoint raises the degrees of
all sheaves on the local systems by at most this number.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Theorem 2.1.2.

## Main results

* `SatakeTheory.MainEquivalence.exists_bound_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori Triangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] uniqueLabels

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Langlands functors are left exact up to one shift**, and their left adjoints are right exact
up to this shift, if they kill the part of negative degrees of the values of representations at
objects of degrees at least zero. -/
theorem exists_bound_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc' : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (ht : ∀ A, factorsFiniteSums.{u} _ A → ∃ n, t.IsLE A n)
    [(t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))] :
    have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc'
    let R := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
      ∀ {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
        {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
        IsColourValue hS.1 hG' b →
        (∀ p (O : RepresentationSheaf X η) F, t.ge 0 F → IsZero (R.obj ((t.truncLT 0).obj
          ((StableHomotopy.map _ _ (actionAtPoint b p O.1)).obj F)))) →
        ∃ n : ℤ, (∀ F, t.ge 0 F → T.ge (-n) (R.obj F)) ∧
          ∀ E, T.le 0 E → t.le n (R.leftAdjoint.obj E) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc'
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc
  choose z p hz hp using exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0)
  refine ⟨χ, hχ, fun {hG' b} hb hex => exists_bound_of_truncLT hGd hη hT
    (isCocomplete_halfTwisted L) hc' ht (J := fun _ => RepresentationSheaf X η)
    (Φ := fun x O => StableHomotopy.map _ _ (actionAtPoint b (p x) O.1))
    (fun x O F hF => hex (p x) O F hF) fun F x V w hw => ?_⟩
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) w)
  have h' := h hb (hp x _) hO F
  rw [hz] at h'
  exact ⟨⟨O, V, w, hw, hO⟩, h'⟩

end SatakeTheory.MainEquivalence

end
