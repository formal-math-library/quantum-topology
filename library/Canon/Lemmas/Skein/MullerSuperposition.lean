/-
The product of the skein algebra of a marked surface is superposition.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.StackAbove

/-!
# The superposition product

The product of the skein algebra of a marked surface stacks two tangles after moving them to the
positive and to the negative heights.  If the first already lies above the second, then nothing has
to be moved: the product is the class of their union, as in the source.

## Main results

* `Skein.MullerSkein.mul_mk_mk_of_above`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- **The product is the superposition product of the source**: if the tangle `T₁` lies above the
tangle `T₂` over every point of the surface and at every marked point, then the product of their
classes is the class of their union. -/
theorem mul_mk_mk_of_above {T₁ T₂ U : StatedTangle I P Unit}
    (habove : ∀ x ∈ T₁.1.1, ∀ y ∈ T₂.1.1, x.1 = y.1 → y.2 < x.2)
    (hends : ∀ x ∈ T₁.1.1, ∀ y ∈ T₂.1.1, x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn P x.1 = connectedComponentIn P y.1 → y.2 < x.2)
    (hU : U.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l)) :
    mul o P R q (mk o P R q T₁) (mk o P R q T₂) = mk o P R q U := by
  rw [mul_apply, mk_mul_mk]
  exact mk_eq_of_isotopic o P R q (StatedTangle.stack_isotopic_union habove hends hU)

end Skein.MullerSkein

end
