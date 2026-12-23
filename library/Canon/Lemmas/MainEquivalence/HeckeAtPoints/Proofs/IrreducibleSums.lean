import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RepresentationSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound

/-!
# Actions of representations as sums of actions of irreducible ones

Representations of the dual group are sums of irreducible ones. So the action of a representation at
a point of the curve is, on every half-twisted crystal, the sum of the actions of finitely many
irreducible representations.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_biproduct_irreducible`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory SSet DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)

/-- Functors that preserve coproducts carry direct sums to direct sums. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.nonempty_obj_iso_biproduct {C D : Type*}
    [Category* C] [HasZeroMorphisms C] [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {J : Type*} [Finite J] {S : J → C} {b : Bicone S} (hb : b.IsBilimit) (F : C ⥤ D)
    [PreservesColimitsOfShape (Discrete J) F] {Y : J → D} (φ : ∀ j, Nonempty (F.obj (S j) ≅ Y j)) :
    Nonempty (F.obj b.pt ≅ ⨁ Y) :=
  ⟨(isColimitOfPreserves F hb.isColimit).coconePointsIsoOfNatIso (biproduct.isColimit Y)
    (Discrete.natIso fun j => (φ j.as).some)⟩

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
  [ConnectedSpace (PrimeSpectrum Hd)] {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))

include hH hHd hη hb

/-- **The action of a representation at a point** is a sum of actions of irreducible ones. -/
theorem exists_iso_biproduct_irreducible (O : RepresentationSheaf X η) :
    ∃ (n : ℕ) (O' : Fin n → RepresentationSheaf X η) (l : Fin n → Λ →+ ℤ),
      (∀ j hM, IsSimpleOfWeightAt P ((S ≫ (automorphicFamily k H X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ (O' j).1).1) hM (x ⟨0⟩) (l j)) ∧
      ∀ F, Nonempty ((hoActionAtPoint b x O.1).obj F ≅
        ⨁ fun j => (hoActionAtPoint b x (O' j).1).obj F) := by
  have : Algebra.Smooth k Hd := hHd.1
  obtain ⟨V, d, hd, hO⟩ := O.2
  obtain ⟨hss, hhw, -⟩ := representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hHd Pd
  obtain ⟨n, W, B, hW, ⟨hB⟩, ⟨e⟩⟩ := hss.isSemisimpleObject V
  obtain ⟨d', hd', -⟩ := exists_isRepresentationClass hη
  have h (j : Fin n) : ∃ (O' : RepresentationSheaf X η) (l : Λ →+ ℤ),
      Prestack.sheafClass O'.1 =
        Prestack.pullbackClass (Tori.entryValue X BG ⟨0⟩) (d' (degreeZero (W j))) ∧
      ∀ hM, IsSimpleOfWeightAt P ((S ≫ (automorphicFamily k H X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ O'.1).1) hM (x ⟨0⟩) l := by
    obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ := hhw (W j) (hW j)
    obtain ⟨M, hM⟩ : ∃ M : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
      Prestack.sheafClass M = Prestack.pullbackClass (Tori.entryValue X BG ⟨0⟩)
        (d' (degreeZero (W j))) := Prestack.exists_sheafClass_eq _
    exact ⟨⟨M, W j, _, hd' _, hM⟩, μ.toAddMonoidHom, hM, fun hM' => hS.2.2.2.1 (W j) μ _ (hW j) hμ
      (isGivenByRepresentation_ofComodule (hd' _) hM) hM' (x ⟨0⟩)⟩
  choose O' l hO' hl using h
  refine ⟨n, O', l, hl, fun F => ?_⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_representationValues hH (hS := hS) hη hb x F
  obtain ⟨i₀⟩ := hΨ' V d O.1 hd hO
  obtain ⟨i₁⟩ := hB.nonempty_obj_iso_biproduct Ψ fun j => hΨ' (W j) _ (O' j).1 (hd' _) (hO' j)
  exact ⟨i₀.symm ≪≫ Ψ.mapIso e ≪≫ i₁⟩

end SatakeTheory.MainEquivalence
