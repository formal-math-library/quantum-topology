import Canon.Lemmas.WKnot.ArrowAlgebra
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The graded completion of the space of arrow diagrams and `GradedCompletion`

The space of arrow diagrams on a long line is a graded algebra under the juxtaposition
product, so it has a graded completion in the sense of `GradedCompletion`: the power series
over the space whose coefficient of index `m` has degree `m`. This file identifies it with
`WKnot.ArrowSpace.Completion`, the sequences with one term in each degree: the two have the
same terms and the same products.
-/

namespace WKnot.ArrowSpace

/-- The parts of given degree make the space of arrow diagrams a graded algebra. -/
instance : SetLike.GradedMonoid degreePart where
  one_mem := one_mem_degreePart
  mul_mem := fun _ _ _ _ hx hy => mul_mem_degreePart hx hy

namespace Completion

/-- The sequence of the terms of an element of `GradedCompletion degreePart`. -/
noncomputable def ofGraded (x : GradedCompletion degreePart) : Completion :=
  fun m => ⟨GradedCompletion.component degreePart m x, GradedCompletion.component_mem m x⟩

/-- The term of degree `m` of `ofGraded x` is the component of degree `m` of `x`. -/
theorem coe_ofGraded_apply (x : GradedCompletion degreePart) (m : ℕ) :
    (ofGraded x m : ArrowSpace) = GradedCompletion.component degreePart m x :=
  rfl

/-- The power series of the sequence `ofGraded x` is the power series underlying `x`. -/
theorem toPowerSeries_ofGraded (x : GradedCompletion degreePart) :
    toPowerSeries (ofGraded x) = (x : PowerSeries ArrowSpace) :=
  PowerSeries.ext fun m => by
    rw [coeff_toPowerSeries, coe_ofGraded_apply, GradedCompletion.component_apply]

/-- The power series whose coefficients are the terms of an element of the completion. -/
noncomputable def toGraded (a : Completion) : GradedCompletion degreePart :=
  GradedCompletion.mk degreePart fun m => a m

/-- The component of degree `m` of `toGraded a` is the term `a m`. -/
theorem component_toGraded (a : Completion) (m : ℕ) :
    GradedCompletion.component degreePart m (toGraded a) = a m :=
  GradedCompletion.component_mk _ m

/-- The linear bijection from the graded completion `GradedCompletion` of the graded algebra
of arrow diagrams to `WKnot.ArrowSpace.Completion`: a power series is sent to the sequence of
its coefficients. -/
noncomputable def gradedEquiv : GradedCompletion degreePart ≃ₗ[ℚ] Completion where
  toFun := ofGraded
  invFun := toGraded
  map_add' x y := funext fun m =>
    Subtype.ext (map_add (GradedCompletion.component degreePart m) x y)
  map_smul' c x := funext fun m =>
    Subtype.ext (map_smul (GradedCompletion.component degreePart m) c x)
  left_inv x := GradedCompletion.ext fun m => by rw [component_toGraded, coe_ofGraded_apply]
  right_inv a := funext fun m => Subtype.ext (by rw [coe_ofGraded_apply, component_toGraded])

/-- The term of degree `m` of `gradedEquiv x` is the component of degree `m` of `x`. -/
theorem coe_gradedEquiv_apply (x : GradedCompletion degreePart) (m : ℕ) :
    (gradedEquiv x m : ArrowSpace) = GradedCompletion.component degreePart m x :=
  rfl

/-- The bijection carries the product of power series to the product of the completion. -/
theorem gradedEquiv_mul (x y : GradedCompletion degreePart) :
    gradedEquiv (x * y) = mul (gradedEquiv x) (gradedEquiv y) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_mul]
  change toPowerSeries (ofGraded (x * y)) = toPowerSeries (ofGraded x) * toPowerSeries (ofGraded y)
  rw [toPowerSeries_ofGraded, toPowerSeries_ofGraded, toPowerSeries_ofGraded]
  rfl

/-- The terms of the image of a product: the sum of the juxtaposition products of the terms
of the factors. -/
theorem coe_gradedEquiv_mul_apply (x y : GradedCompletion degreePart) (m : ℕ) :
    (gradedEquiv (x * y) m : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m,
        ArrowSpace.mul (gradedEquiv x p.1 : ArrowSpace) (gradedEquiv y p.2 : ArrowSpace) := by
  rw [gradedEquiv_mul, coe_mul_apply]
  rfl

end Completion

end WKnot.ArrowSpace
