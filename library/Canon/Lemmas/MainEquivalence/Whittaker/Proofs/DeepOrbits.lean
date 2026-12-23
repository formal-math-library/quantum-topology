import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerImages
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.CleanOrbits
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ExactOrbits

/-!
# Whittaker coefficients are exact on deep families of bundles

The coefficients of half-twisted crystals on the orbit of a dominant coweight are exact at deep
families of bundles, since the Whittaker crystal of this orbit is clean.

## Main results

* `SatakeTheory.MainEquivalence.exists_isTExact_orbitCoefficient`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **Coefficients on the orbit of a dominant coweight are exact** at deep families of bundles. -/
theorem exists_isTExact_orbitCoefficient {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
    (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
    (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb : P.HasBasedRootDatum D.P b)
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    (hGd : HopfAlgebra.IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {ν : Λ →+ ℤ} (hν : P.IsDominant ν) :
    ∃ m : ℕ, ∀ (E : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k E.algebra],
      IsDeep L ht m E → ∀ {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)} {Θ},
        IsLoopValue hH 𝒜 F hG ht c₀.discSection hL Θ → ∀ {c : OrbitRoot L ht D b E ν}
          [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)],
          c₀.HasValues Θ (ofHalfTwisted L) c → IsTExact (halfTwistedTStructure hH L)
            DerivedCategory.TStructure.t (orbitCoefficient L ht D b c) := by
  refine (exists_isExponentialCrystal (k := k)).elim fun e he => ?_
  refine (exists_isWhittakerCrystal hH R hroot hev htor hlpos
    ((toSheafColours _).obj (hoObj e)) ν).elim fun W hW => ?_
  refine (exists_hasInfinitesimalLifting_orbitRoot (L := L) ht D b ν).elim fun m hm => ?_
  refine (exists_hasCompactImage_orbitRoot hH 𝒜 F hG (ht := ht) hL R hroot hev htor hlpos he hW
    (exists_isUniversalArrowTo_whittaker hH R hroot hev htor hlpos hb hGd hdual he hν hW)).elim
      fun n hn => ?_
  exact ⟨max m n, fun E _ hE c₀ Θ hΘ c _ hc => isTExact_orbitCoefficient hH c
    (hm E (hE.anti (le_max_left _ _)) c) (hn E (hE.anti (le_max_right _ _)) hΘ hc)⟩

end SatakeTheory.MainEquivalence

end
