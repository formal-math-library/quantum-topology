import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.MainEquivalence.CentralCharacters.InducedMaps
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Isogeny.ReductionBaseChange
import Canon.Lemmas.MainEquivalence.LocalSystems.CommonMembers

/-!
# Reductions over the ground field

Let a local system over an algebraically closed field have a reduction after an extension of the
field.  Then it has one over the field itself: the reduction is a member of a family over an algebra
of finite type, and this algebra has closed points.

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction_of_isField`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsSpectral HopfAlgebra

namespace SatakeTheory.MainEquivalence

/-- **Reductions over a field** of a local system over the ground field give reductions over the
ground field. -/
theorem exists_reduction_of_isField {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H H' : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
    {π : H →ₐc[k] H'} {a : Reduction π X} (ha : IsField a.bundle.toBunPoint.algebra)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (m : A ⟶ a.bundle) : ∃ b : Reduction π X, IsClosedPoint b.bundle ∧ Nonempty (A ⟶ b.bundle) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : Algebra.FiniteType k A.toBunPoint.algebra := .of_surjective (Algebra.ofId k _) hA.2
  -- the reduction is a member of a family of finite type
  obtain ⟨C, hC, ⟨n⟩⟩ := LocalSystemPoint.exists_finiteType_hom hH' a.small ha
  obtain ⟨P, c, w, hw⟩ := exists_inducedBundle π C.toBunPoint.torsor C.connection
  let r : Reduction π X :=
    ⟨⟨⟨C.toBunPoint.algebra, P⟩, c⟩, C.toBunPoint.torsor, C.connection, w, hw⟩
  have : Algebra.FiniteType k r.bundle.toBunPoint.algebra := hC
  obtain ⟨f, -⟩ := Reduction.exists_hom (a := r) n
  -- a member over the ground field that comes from this family and from `A`
  obtain ⟨υ, l, _, hl, ⟨i⟩, ⟨j⟩⟩ := LocalSystemPoint.exists_descended_pair m f.bundle
  have := ha.nontrivial
  have : Nontrivial υ.toBunPoint.algebra := l.toBunHom.map.hom.toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal υ.toBunPoint.algebra
  obtain ⟨B, b, -, -, hB⟩ := exists_hom_of_isMaximal M
  obtain ⟨T, c, w, hw, -⟩ := exists_reduction_hom r (j ≫ b)
  exact ⟨⟨B, T, c, w, hw⟩, hB, ⟨i ≫ b⟩⟩

end SatakeTheory.MainEquivalence
