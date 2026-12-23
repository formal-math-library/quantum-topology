import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypeModifications

/-!
# Modifications with a root come from algebras of finite type

Pairs of bundles on a curve over an algebra over `S`, with an isomorphism where a section has no
zeros and a square root of a line at the second one, come from such pairs over algebras of finite
type.

## Main result

* `MainEquivalence.SectionOfLine.exists_finiteType_rootedPairs`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement HopfAlgebra
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Square roots of a line come from algebras of finite type if the points do. -/
theorem exists_finiteType_squareRootPoint {k : Type u} [CommRing k] {Y : ClassicalPrestack k}
    {L : StackLine Y} (y : (squareRootGerbe L).obj)
    (h : ∃ x : Y.obj, Algebra.FiniteType k (Y.p.obj x) ∧
      Nonempty (x ⟶ (squareRootGerbeProj L).obj y)) :
    ∃ x : (squareRootGerbe L).obj,
      Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ y) := by
  obtain ⟨x, hx, ⟨m⟩⟩ := h
  obtain ⟨x', m', -, hx', hm', -⟩ := ReducedPoints.exists_injective_factor _ m
  obtain ⟨z, n, hz, -⟩ := SquareRootPoint.exists_descended y ⟨x', m', hx', hm'⟩
  exact ⟨z, hz, ⟨n⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} [Algebra.FiniteType k S]
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Modifications with a root come from algebras of finite type.** -/
theorem SectionOfLine.exists_finiteType_rootedPairs (hH : IsReductive k H) (s : SectionOfLine ℓ)
    (L : StackLine ((bunStack X (hopfGroup k H)).prod (affineBase S)))
    (a : (fiberProduct (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve)
      ((squareRootGerbeProj L).comp (restrictBundles s.partToBase _ s.partToCurve))).obj) :
    ∃ x, Algebra.FiniteType k ((fiberProduct _ _).p.obj x) ∧ Nonempty (x ⟶ a) := by
  obtain ⟨_, _⟩ := s.compactSpace_part
  exact exists_finiteType_fiberProduct (exists_finiteType_bundlesOver hH)
    (fun y => exists_finiteType_squareRootPoint y (exists_finiteType_bundlesOver hH _))
    PartialBundle.exists_finiteType_factor a

end MainEquivalence

end
