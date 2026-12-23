import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Langlands functors and sheaves bounded below

A Langlands functor with a compactly corepresented coefficient sends compact half-twisted crystals
to sheaves on the local systems that are bounded below.  For it has a left adjoint, and it carries
the values of a representation at a point of the curve to the products with the value of this
representation at local systems.  The maps from a compact half-twisted crystal to the values at
another one have one bound for all representations.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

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

/-- **Langlands functors send compact objects to sheaves bounded below.** -/
theorem isEventuallyCoconnective_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc' : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hF : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} F) :
    IsEventuallyCoconnective (connectiveSheaves (localSystems X BG)) (c.app _ F) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hCc := isCocomplete_halfTwisted L
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc'
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  choose z p hz hp using exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0)
  refine isEventuallyCoconnective_of_boundedMaps (hC := isStableCategory_halfTwisted L)
    (F := ⟨⟨F⟩⟩) hGd hη hCc hc' (J := fun _ => RepresentationSheaf X η)
    (Φ := fun x O => StableHomotopy.map _ _ (actionAtPoint b (p x) O.1))
    (fun x A hA => hasBoundedMaps_actionAtPoint (hS := hS) hG hL hb (p x) hA
      ((Vanishing.factorsFiniteSums_iff_isCardinalCompact hCc _).2 hF)) fun x V w hw => ?_
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) w)
  have h' := h hb (hp x _) hO ⟨⟨F⟩⟩
  rw [hz] at h'
  exact ⟨⟨O, V, w, hw, hO⟩, h'⟩

end SatakeTheory.CoarseFunctor

end
