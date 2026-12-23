import Canon.Lemmas.MainEquivalence.Connected.ClassFamily
import Canon.Lemmas.MainEquivalence.Connected.GeneralConnection
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.MainEquivalence.Slice.CoordinateFrames

/-!
# Each class of bundles contains a local system

For a semisimple group on a curve of positive genus the bundles of each class are members of one
versal family, and one of these has a connection.

## Main results

* `SatakeTheory.MainEquivalence.exists_localSystem_sameClass`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- **Every class of bundles under a semisimple group contains a local system** on a curve of
positive genus. -/
theorem exists_localSystem_sameClass (hH : IsReductive k H) (hX : 1 ≤ curveGenus X)
    (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    ∃ B : LocalSystemPoint X (hopfGroup k H),
      Function.Bijective (algebraMap k B.toBunPoint.algebra) ∧
        BunPoint.SameClass (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)) B.toBunPoint := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨C, E, -, -, -, -, -, -, hE, -⟩ := _root_.MainEquivalence.exists_coordinateFrame X
  obtain ⟨w, _, _, hw, ⟨m⟩, -⟩ := BunPoint.SameClass.exists_isVersalFamily C hH
    Function.bijective_id (.refl (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)))
  obtain ⟨φ₀, -, h₀⟩ := hE.exists₀
  obtain ⟨φ₁, -, h₁⟩ := hE.exists₁
  obtain ⟨z, T', ⟨h⟩, ⟨K⟩⟩ := hw.exists_member_connection hH
    (F₀ := FractionRing C.toTwoChartCurve.A) (by rwa [genus_eq_curveGenus C]) h₀ h₁
  obtain ⟨P, c, q₀, q₁, hr, -⟩ :=
    _root_.MainEquivalence.exists_isConnectionOf_mk hE (R := .of k k) K
  let B : LocalSystemPoint X (hopfGroup k H) := ⟨⟨.of k k, P⟩, c⟩
  obtain ⟨t, -⟩ := (restriction C w).exists_hom_eq (⟨T', q₀, q₁, hr⟩ : Restriction C B.toBunPoint)
    (f := CommAlgCat.ofHom z) h
  exact ⟨B, Function.bijective_id, .rel _ _ ⟨Function.bijective_id, Function.bijective_id, w, ‹_›,
    inferInstance, ⟨m⟩, ⟨⟨_, t⟩⟩⟩⟩

end SatakeTheory.MainEquivalence
