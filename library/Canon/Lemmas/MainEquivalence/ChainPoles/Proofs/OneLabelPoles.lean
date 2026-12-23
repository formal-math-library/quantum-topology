import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OneLabelLifts
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WindowPoles
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SemisimpleValues

/-!
# Poles at the points where a Satake crystal does not vanish

Where the Satake crystal of a representation does not vanish, the crystal of one of its irreducible
parts does not.  So the modification has the poles of the highest weight of this part.

## Main results

* `MainEquivalence.exists_hasSmallPoles_of_not_vanishesAt`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
  SSet Simplicial LanglandsSpectral SatakeTheory SatakeTheory.LocalHecke
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (sheafClass)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- The class of a crystal that vanishes at a point over a field does so, too. -/
theorem vanishesAt_sheafClass {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {M : HoCrystals P} {a : P.obj} (ha : IsField (P.p.obj a)) (h : Tori.VanishesAt M a) :
    VanishesAt (sheafClass M.as.as) a :=
  ⟨a, ha, ⟨𝟙 a⟩, fun _ hN => (vanishesAt_iff_zeroOver.1 h).of_iso
    (Prestack.sheafClass_eq_iff.1 hN).some.symm⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H Hd K Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Field K] [Algebra k K] [IsAlgClosed K]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]

/-- **Poles at the points where a Satake crystal does not vanish**: where the crystal of a
representation does not vanish at a point over an algebraically closed field, the modification has
the poles of a weight of the representation. -/
theorem exists_hasSmallPoles_of_not_vanishesAt (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {V : FDComod.{u, u} k Hd}
    {v} (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {y : (twistedIndex k H X).Fiber (steps 1)} (hy : y.1 = HomotopyCategory.mk (S.app _ v))
    {z : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (e : z.1.chain.algebra ≅ CommAlgCat.of k K)
    (hz : ¬ VanishesAt (sheafClass ((stepCrystals hL).obj y).as.as) z) :
    ∃ μ : Module.Dual ℤ Λ, FDComod.weightSpace Pd.torus V μ ≠ ⊥ ∧
      P.toBorelTorus.IsDominant μ.toAddMonoidHom ∧
        HasSmallPoles P.toBorelTorus μ.toAddMonoidHom z.1.chain := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves (X := X) hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have : Algebra.Smooth k H := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨σ, hσ, J, hJ, hJS⟩ := SatakeTheory.MainEquivalence.exists_constantKernel hH 𝒜 F₀ hL hHd
    hE hloc hpull hEc hE₀ hext hdual hη
  by_contra! h
  refine hz (vanishesAt_sheafClass ((CommAlgCat.algEquivOfIso e).toMulEquiv.isField
    (Field.toIsField K)) (vanishesAt_of_isSemisimpleObject hL hH hη hA hS.1
      (hHd.isSemisimple_comod.isSemisimpleObject V) (fun U f hU hf v hv y hy => ?_) hv hy))
  obtain ⟨μ, hμ, -⟩ :=
    ((representationsOfReductiveGroups_proved k Hd _ hHd Pd.toBorelTorus).2.1 U hU).2.1
  have hμ' := isDominant_of_isHighestWeight hH hHd hdual hμ
  refine vanishesAt_of_isKernelUpToLine hL (hJS S hS _ hU) ?_ hv hy
  by_contra hJ'
  refine h μ ?_ hμ' (hasSmallPoles_of_hasWeightWindows hH 𝒜 F₀ P.toBorelTorus hσ hE hμ'
    (fun hV hs => hJ hU hμ hV hs) e hJ')
  obtain ⟨L, ⟨h₁, -⟩, h₂⟩ := hμ
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L) fun h => by
    rw [h, finrank_bot] at h₁
    exact zero_ne_one h₁
  have := mono_of_nonzero_from_simple hf
  exact (Submodule.ne_bot_iff _).2 ⟨_, SatakeCategory.map_mem_weightSpace Pd.torus f (h₂ hx),
    fun h => hx₀ (FDComod.injective_of_mono f (h.trans (map_zero _).symm))⟩

end MainEquivalence

end
