import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Covectors.FieldCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts

/-!
# Charts of the gerbe of square roots at points with values in fields

The gerbe of square roots of a line on the stack of bundles has affine diagonal, and charts at all
points with values in fields.

## Main results

* `SatakeTheory.CoarseFunctor.hasAffineDiagonal_squareRootGerbe`: fibre products.
* `SatakeTheory.CoarseFunctor.hasFieldCharts_squareRootGerbe`: charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))

/-- **The gerbe of square roots** of a line on the stack of bundles has affine diagonal. -/
theorem hasAffineDiagonal_squareRootGerbe : (squareRootGerbe L).HasAffineDiagonal :=
  exists_coproduct_squareRootGerbe_bunStack L

/-- **Charts of the gerbe of square roots** at points with values in fields. -/
theorem hasFieldCharts_squareRootGerbe [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) : (squareRootGerbe L).HasFieldCharts := by
  intro x hx
  obtain ⟨I, a, h₁, h₂, h₃⟩ := exists_smooth_gerbeCharts hG C L
  have := hx.isDomain
  obtain ⟨i, b, m, ⟨n⟩, -, q, -⟩ := h₃ x ⟨⊥, Ideal.isPrime_bot⟩
  have := h₁ i
  obtain ⟨y, l, e, -⟩ := (squareRootGerbe L).exists_lift_iso b (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k ((squareRootGerbe L).p.obj b) q.asIdeal.ResidueField))
  have hy : IsField ((squareRootGerbe L).p.obj y) :=
    (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.isField (Field.toIsField q.asIdeal.ResidueField)
  obtain ⟨w, f, g, j, c, -, hf⟩ := exists_coordinates_near hy (n ≫ l)
  exact ⟨y, m ≫ l, w, g, j, c, trivial, hy, smooth_of_smooth_map hf,
    hasInfinitesimalLifting_of_smooth (h₂ i) f hf⟩

end SatakeTheory.CoarseFunctor

end
