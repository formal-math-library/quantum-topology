import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Linear
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CurveCovectors
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NilpotentCovectors

/-!
# Nilpotent covectors of crystals that do not vary along the curve

If the crystals that representations make of a half-twisted crystal do not vary along the curve, its
covectors at the points with values in fields are nilpotent everywhere.

## Main result

* `SatakeTheory.MainEquivalence.isNilpotentAt_of_hasNoCodirection`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.CoarseFunctor HopfAlgebra
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Crystals that do not vary along the curve have nilpotent covectors.** -/
theorem isNilpotentAt_of_hasNoCodirection (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A]
    [IsNoetherianRing A] [Algebra k A] {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
    (hN : HasNoCodirection η S α) {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E} (hξ : IsCovectorOf α ξ) :
    IsNilpotentAt ht ξ := by
  obtain ⟨_, _, D, b, _, hD, -, hD', _, hev, -, -, -, hb, -⟩ := P.exists_cellDatum hG
  obtain ⟨_, _, _, _, v, hv, hN⟩ := hN
  refine isNilpotentAt_of_velocity hG hD' (b := b) (α := α) (fun r ξ l hl h h' => ?_) hE hξ
  obtain ⟨V, c, -, hc, key⟩ :=
    exists_isCharacteristic_valuesAlong hG hGd hdual hη hS hD hev hb hv hl r h h'
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (pullbackClass (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0)) c)
  obtain ⟨β, hβ⟩ := exists_valuesAction hG hv O α
  obtain ⟨_, _, _, _, _, g, D', _, m, hζ, hD', key⟩ := key hO β hβ
  exact key (hN hc hO β hβ hζ g D' m hD')

end SatakeTheory.MainEquivalence

end
