/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.LanglandsFunctor.Proofs
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames

/-!
# Langlands functors of a torus

For a torus one Langlands functor is an equivalence, and Langlands functors are unique. So all of
them are equivalences.

## Main result

* `SatakeTheory.MainEquivalence.isEquivalence_of_hasLanglandsLaws`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands HopfAlgebra
  DerivedGeometry InfinityCat LanglandsStatement

namespace SatakeTheory.MainEquivalence

/-- **Every Langlands functor of a torus is an equivalence.** -/
theorem isEquivalence_of_hasLanglandsLaws {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus)
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (hL : IsDetLine L)
    {F : SchemeTorsor
      ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k))) X}
    (hF : IsRhoTorsor P.toBorelTorus θ F)
    {χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsExtensionCharacter P F χN)
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {d : ℤ}
    (hd : (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
      (F := F)).IsSmoothOfDimension d)
    (V : ModuleCat.{u} k) [Module.Invertible k V]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
      (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e) (2 * d) coeff)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hcL : HasLanglandsLaws η S coeff c) : InfinityCat.IsEquivalence c := by
  obtain ⟨c₀, h₀, hL₀⟩ := ((langlandsForTori_proved k X θ hθ hθω H hG P Hd hGd Pd hdual hT).2 BG η
    hη).2.2.2 L hL F χN e d hF hχ he hd V i |>.2 coeff hcoeff S hS
  have h := CoarseFunctor.areEquivalentFunctors_of_hasLanglandsLaws hG hGd hη hS
    ((CoarseFunctor.coefficient_clauses hG _ χN he (2 * d)).2 coeff hcoeff).2.2
    hL₀.hasLanglandsLaws hcL
  obtain ⟨_, _, -⟩ := id h₀
  exact h₀.of_areNaturallyEquivalent
    (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv h)

end SatakeTheory.MainEquivalence
