import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.ModifiedEigenobjects
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointCovectors
import Canon.Lemmas.MainEquivalence.Higgs.Proofs.ConstantDerivations
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LoopFamilies
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NoCodirection

/-!
# Covectors of eigenobjects

All covectors of an eigenobject are nilpotent. Let a translation be the only loop in the closure of
its orbit that changes a bundle with a covector into one with a covector of an eigenobject. Then the
covector belongs to the eigenobject.

## Main results

* `SatakeTheory.MainEquivalence.IsEigenobject.isNilpotentAt`: nilpotency.
* `SatakeTheory.MainEquivalence.IsEigenobject.isCovectorOf_of_modifyingLoops`: bundles changed by a
  loop.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands LanglandsTheory LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  HopfAlgebra Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)} (hN : IsEigenobject η S α)
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

include hG hGd hdual hη hS hN

variable (ht) in
/-- **Covectors of eigenobjects are nilpotent.** -/
theorem IsEigenobject.isNilpotentAt {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E} (hξ : IsCovectorOf α ξ) :
    IsNilpotentAt ht ξ :=
  isNilpotentAt_of_hasNoCodirection hG hGd hdual hη hS hN.hasNoCodirection ht hE hξ

/-- **Covectors of eigenobjects from changed bundles.** -/
theorem IsEigenobject.isCovectorOf_of_modifyingLoops {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} (hD : D.torus = P.torus)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (r : DiscFrame ht ⟨.of k k, T⟩)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {l : Λ →+ ℤ} (hl : b.IsDominantCoweight l) (h : D.tpow (ofAdd l) ∈ modifyingLoops α r ξ)
    (h' : ∀ g ∈ modifyingLoops α r ξ, g ∈ D.schubertUnion b l →
      (D.tpow (ofAdd l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) : IsCovectorOf α ξ := by
  have : Algebra.Smooth k H := hG.1
  have hnil (E : BunPoint X (hopfGroup k H)) (hE : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (hξ : IsCovectorOf α ξ)
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t) :
      IsNilpotentAt ht ξ := hN.isNilpotentAt hG hGd hdual hη hS ht hE hξ
  obtain ⟨p, rfl⟩ := exists_ratPoint_eq x
  obtain ⟨χL, hχL, hS', hl', v, hv, hN⟩ := hN
  exact hN.isCovectorOf_of_modifyingLoops hG (fun E hE ξ hξ => hξ.toFun_id_eq_zero hG hnil hE) hD
    hev (fun r _ h h' => exists_isCovectorFor_actionAtPoint hG hGd hdual hη hS hD hev hb hl hv r h
      h') r h h'

end SatakeTheory.MainEquivalence

end
