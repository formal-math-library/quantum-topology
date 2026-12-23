import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FusedColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SatakeGeneration

/-!
# Actions of tensor products with base colours

The action of the tensor product of a Hecke colour with a crystal on a power of the curve is the
tensor product of the crystal, at the tuple of points, with the action of the Hecke colour.

## Main results

* `SatakeTheory.ModuleFibre.IsAction.tensor_base`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (isCoCartesianFibration_representationFamily)

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ} {K : SSet.{u + 1}}

include hS in
/-- A map of colours that keeps transport. -/
theorem carries_source {P Q : FactorisationOperad.{u + 1}} {f : P ⟶ Q}
    (hR : IsCoCartesianFibration (automorphicFamily.proj k H X))
    {a : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1})}
    {b : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm Q) : SSet.{u + 1})}
    (h : Carries (representationFamily.proj X BG) f a b) :
    Carries (automorphicFamily.proj k H X) f (a ≫ fibreMap S hS.choose _)
      (b ≫ fibreMap S hS.choose _) :=
  h.map hS.choose fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2
    (hS.choose_spec.1 e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
      (isCoCartesianFibration_representationFamily X BG) _).1 he))

include hI hG hL hA in
/-- **The action of a tensor product with a base colour.** -/
theorem IsAction.tensor_base
    {V : K ⟶ (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
    {O t : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
    (ht : IsTensorOfSheaves ![V ≫ Prestack.underlyingPullback (spreadProj X BG (Labels.{u} n)), O]
      t) {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) : SSet.{u + 1})}
    {m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1))) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    {N N' : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})}
    (hN : IsAction χ hχ id (O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m
      (N ≫ crystalsToFibre hG (n + 1))) {x pr u}
    (h : IsPointwiseTensorOf (Prestack.qcohProj (rootedTuples L (n + 1)).deRham)
      ![V ≫ Prestack.underlyingPullback (actingTuple L id), N ≫ (halfTwistedProd L _).ι] x pr
        (N' ≫ (halfTwistedProd L _).ι) u) :
    IsAction χ hχ id (t ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m
      (N' ≫ crystalsToFibre hG (n + 1)) := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_baseBesideHecke ht
  let F := fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (t ≫ F) m
  obtain ⟨xv, hxv⟩ := exists_isColoured hG hL hA (O ≫ F) m₀
  obtain ⟨xt, hxt⟩ := exists_isColoured hG hL hA (t ≫ F) m₀
  obtain ⟨y, hy⟩ := exists_isColoured hG hL hA (V ≫ crystalColour X BG n ≫ fibreMap S hS.choose _)
    (N ≫ crystalsToFibre hG (n + 1))
  have h₁ := carries_baseAction hA hR (isCoCartesianEdge_keepColours hL hA)
    (identifiesFibre_forgetColours hG hL hA) (carries_source hS hR hd₁) (carries_source hS hR hd₂)
    (carries_source hS hR hd₃) hxv hxt (hN.carries_heckeMap hG hL hA hxv hm)
    (ha.carries_heckeMap hG hL hA hxt hm) hy
  have h₂ := carries_baseAction_of_tensor hG id hL hA
    (congrArg (V ≫ ·) (crystalColour_source hS hI (n := n))) hy h
  exact ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) (h₁.unique hA h₂)

end SatakeTheory.ModuleFibre

end
