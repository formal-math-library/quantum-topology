import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ClassifiedPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.OrderedSlices
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PartsOffPoints

/-!
# Pairs of bundles that agree where a section has no zeros

Let a section of a line over a family of curves have finitely many zeros on each fibre. The pairs of
bundles on the curve that agree where the section has no zeros are ind-proper over the second
bundle.

## Main result

* `MainEquivalence.SectionOfLine.HasDegree.isUniversallyLeftAdjointable_pairs`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ}

include hH

/-- Bundles that agree with a given one where a section has no zeros are ind-proper if the zeros are
points of the curve. -/
theorem SectionOfLine.HasZeros.isUniversallyLeftAdjointable_slice {V : ClassicalPrestack k}
    {b : V.toBasedCategory ⥤ᵇ (partialBundles s.partToBase (hopfGroup k H)).toBasedCategory}
    {z : V.obj} {E : BunPoint X (hopfGroup k H)} {f : S ⟶ E.algebra}
    {m : ℕ} {x : Fin m → ((algSpec (.of k)).obj (op E.algebra) ⟶ X)}
    (hx : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros x)
    (i : PartialBundle.restriction s.partToCurve E f ≅ b.obj z)
    (hE : Algebra.FiniteType k E.algebra) (hE' : IsReduced E.algebra) :
    IsUniversallyLeftAdjointable (deRhamMap (sliceMap (fiberProductSnd
      (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve) b) z)) := by
  have h : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros
      (x ∘ (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m)) := by
    rw [SectionOfLine.HasZeros, graphsIdeal_comp_equiv]
    exact hx
  exact isUniversallyLeftAdjointable_pairSlice h.isOffPoints hH i hE hE'

variable [Algebra.FiniteType k S] {m : ℕ} (hs : s.HasDegree m)

include hs

/-- **The pairs of bundles that agree where a section has no zeros** are ind-proper over the second
bundle. -/
theorem SectionOfLine.HasDegree.isUniversallyLeftAdjointable_pairs :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd
      (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve)
      (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve))) :=
  hs.isUniversallyLeftAdjointable_of_ordered hH _ fun _ _ hv hv' hx =>
    hx.isUniversallyLeftAdjointable_slice hH (Iso.refl _) hv hv'

end MainEquivalence

end
