import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactCoefficients
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections

/-!
# Langlands functors with other coefficients

Every compact half-twisted crystal corepresents a coefficient, which has a Langlands functor for the
same Satake functor as the vacuum coefficient.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LanglandsDatum.CompactFunctor`: these Langlands functors.
* `SatakeTheory.MainEquivalence.LanglandsDatum.vacuumFunctor`: the one with the vacuum coefficient.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_compactFunctor`: they exist for all compact
  crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement HopfAlgebra CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)

set_option genInjectivity false in
/-- **A Langlands functor with a compactly corepresented coefficient**, and its left adjoint. -/
structure CompactFunctor where
  /-- The coefficient. -/
  coeff : (halfTwisted D.L : SSet.{u + 1}) ⟶ QCoh (point k)
  /-- The Langlands functor. -/
  c : (halfTwisted D.L : SSet.{u + 1}) ⟶ QCoh D.LS
  /-- Its left adjoint. -/
  e : D.Sheaves ⥤ D.Crystals
  isCompactlyCorepresented : IsCompactlyCorepresented coeff
  preservesSmallColimits : SSet.PreservesSmallColimits.{u} c
  hasLanglandsLaws : HasLanglandsLaws D.η D.S coeff c
  /-- The functors are adjoint. -/
  adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted D.L) (isStableCategory_qcoh D.LS) c

namespace CompactFunctor

variable {D} (C : D.CompactFunctor)

/-- The Langlands functor on homotopy categories. -/
abbrev functor : D.Crystals ⥤ D.Sheaves :=
  StableHomotopy.map _ _ C.c

/-- The object that corepresents the coefficient. -/
abbrev object : D.Crystals :=
  C.e.obj D.unit

/-- The Langlands functor commutes with shifts, and is linear over the ground field. -/
theorem exists_commShift_linear [ConnectedSpace (PrimeSpectrum H)]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) (hGd : IsReductive k Hd) :
    ∃ _ : C.functor.CommShift ℤ, C.functor.Additive ∧ C.functor.Linear k := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    C.preservesSmallColimits
  exact ⟨inferInstance, inferInstance, linear_of_hasLanglandsLaws hG hGd D.isClassifyingStack
    D.isDetLine D.isSatakeMap C.hasLanglandsLaws⟩

end CompactFunctor

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

/-- The Langlands functor with the vacuum coefficient. -/
def vacuumFunctor : D.CompactFunctor :=
  ⟨D.coeff, D.c, D.e, isCompactlyCorepresented_of_isVacuumCoefficient hG D.isVacuumCoefficient,
    D.preservesSmallColimits, D.hasLanglandsLaws, D.adj⟩

include hG in
/-- **Every compact crystal** has a Langlands functor. -/
theorem exists_compactFunctor [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {M : D.Crystals} (hM : factorsFiniteSums.{u} _ M) :
    ∃ C : D.CompactFunctor, Nonempty (C.object ≅ M) := by
  obtain ⟨coeff, c, e, h, hc, hc', ⟨adj⟩, hi⟩ := exists_hasLanglandsLaws_of_isCompact hG hGd
    D.isClassifyingStack D.isDetLine D.isSatakeMap hM
  exact ⟨⟨coeff, c, e, h, hc, hc', adj⟩, hi⟩

end SatakeTheory.MainEquivalence.LanglandsDatum

end
