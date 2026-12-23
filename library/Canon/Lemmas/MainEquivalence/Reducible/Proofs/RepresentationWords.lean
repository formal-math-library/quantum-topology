import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords

/-!
# Values of words of representations

A Satake map lets words of representations of the dual group act on half-twisted crystals.  Their
values are sheaves on the products of the stack of bundles with tuples of points of the curve.

## Main definition

* `SatakeTheory.MainEquivalence.IsWordValue`: these values.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open MainEquivalence (LabelWord)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (x : point k ⟶ schemeDeRham X) {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (K : 𝒱 ⥤ FDComod.{u, u} k Hd) [K.Monoidal] {U : 𝒱} {W' : HoHalfTwisted L ⥤ HoHalfTwisted L}

/-- The values of words on half-twisted crystals, where the labels act by the duals of their
representations `K`. -/
inductive IsWordValue (hS : IsSatakeMap P Pd η S) :
    WordValues (LabelWord x 𝒱) (LabelWord.mul U).obj W' (squareRootGerbe L).deRham → Prop
  | of_crystalWords (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L)
    (hχ : IsDetRatio χ) (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (G : _)
    (hR : IsRealisation η G) (V : 𝒱ᵒᵖ ⥤ sheafColours BG) [V.Monoidal]
    (p : DualPairing (K ⋙ hR.sheaves) V) (A : CrystalWords hS.1 hG x V U W'
      (satakeRead hH (isCoCartesianFamily_moduleFamilyProj k) hS.1)) :
    IsWordValue hS (A.modules.values (splitProd X (squareRootGerbe L)))

end SatakeTheory.MainEquivalence
