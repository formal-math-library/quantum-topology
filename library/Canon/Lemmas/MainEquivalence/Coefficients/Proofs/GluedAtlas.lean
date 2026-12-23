import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.MainEquivalence.GluedAtlas

/-!
# Coefficients of half-twisted crystals on glued bundles

The integral of a half-twisted crystal over the bundles for a Borel subgroup with a given torus
bundle, against the exponential of a character, is computed on an atlas of bundles glued by root
elements.

## Main definitions

* `LanglandsStatement.TorusFrame.GluedAtlas.coefficient`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace LanglandsStatement.TorusFrame.GluedAtlas

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {n : ℕ} {i : Fin n → ι} {f : Fin n → w.curve.A}
  {L : StackLine (bunStack X P.ambientGroup)} (A : w.GluedAtlas D i f L)

instance smooth_rootPoint : Algebra.Smooth k ((squareRootGerbe L).p.obj A.rootPoint) :=
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
  .of_equiv (AlgEquiv.ofBijective _ A.bijective_aeval)

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The coefficient** of half-twisted crystals for linear forms on the cohomology of the lines. -/
def coefficient (l : ι → Module.Dual k w.curve.A) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k)) :=
  ofHalfTwisted L ⋙ Joint.coefficient A.rootPoint (Algebra.ofId k _) (A.character l)

end LanglandsStatement.TorusFrame.GluedAtlas

end
