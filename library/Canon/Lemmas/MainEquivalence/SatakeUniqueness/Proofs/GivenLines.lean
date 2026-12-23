import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.SatakeTwist
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.TwistedMaps

/-!
# Satake functors with given lines

The kernels of a Satake functor on irreducible representations are those of a constructed one times
line bundles with connection on the curve, which multiply (`ConstructedSatake.exists_lines`).  All
line bundles that multiply arise in this way: they are the factors of a twist by the centre.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_isSatakeMap`: the Satake functor of line
  bundles.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsTheory SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands hiding schemePrestack
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence.ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : HopfAlgebra.IsReductive k H} {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (T : ConstructedSatake hH 𝒜 F₀ hL E P Pd η) [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  (hη : IsClassifyingStack k A η) [InnerFibration (automorphicFamily.proj k H X)]

include hA hη

/-- **Line bundles on the curve that multiply** are those of the kernels of a Satake functor. -/
theorem exists_isSatakeMap
    (l : FDComod.{u, u} k A → (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ)
    (hl : ∀ U V W : FDComod.{u, u} k A, Simple U → Simple V → Simple W →
      ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W) :
    ∃ S, IsSatakeMap P Pd η S ∧ ∀ V, Simple V → IsKernelUpTo hL η S V (l V).val.1
      ((rootedCrystals hH 𝒜 F₀ hasOneLabel_identity hL startEnd).obj
        ((T.crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
          (T.system.obj V))) := by
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  obtain ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm⟩ := exists_centre_classifyingStack_action hη
  obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
  obtain ⟨τ, hτ⟩ := exists_crystalClass_twist hL hH hA₀ hA hη hηZ hm l hl
  have hS := _root_.MainEquivalence.isSatakeMap_twist hH hA hη hηZ hm τ T.isSatakeMap
  refine ⟨_, hS, fun V hV => T.hasKernel hA hRe hRl hR hA₀ hQ hη hS.1.choose fun v hv hv' hy => ?_⟩
  have h {y y'} (e : y = y') (hy hy') : crystalClass hL (y := y) hy (alone (heckeColour.{u} 0)) =
      crystalClass hL (y := y') hy' (alone (heckeColour.{u} 0)) := by
    subst e
    rfl
  exact (hτ T.isSatakeMap.1 T.isSatakeMap.2.1 V hV v hv'
    (twistedIndex_app_eq T.isSatakeMap.1.choose hv) hy).trans (congrArg (_ * ·)
      (h (congrArg (mapHo T.map).obj hv.symm) _ _))

end SatakeTheory.MainEquivalence.ConstructedSatake

end
