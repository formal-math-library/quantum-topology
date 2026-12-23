/-
The calculus of push-forward of cohomology classes.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# The calculus of push-forward

Push-forward is the adjoint of pull-back for two integrations, so it is linear and functorial and
satisfies the projection formula, with no hypothesis on the spaces.  It is unique when the pairing
of the target has no kernel.

## Main results

* `StableMappingClass.IsPushforward.projection`: `f_*α · δ = f_*(α · f^*δ)`.
* `StableMappingClass.IsPushforward.projection_left`: the same for a central class on the left.
* `StableMappingClass.IsPushforward.comp`: `g_* f_* = (g ∘ f)_*`.
* `StableMappingClass.IsPushforward.unique`: uniqueness.
-/

open DirectSum AlgebraicTopology

universe u

noncomputable section

namespace StableMappingClass

open _root_.ModuliIntersectionData

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
  {α α' : ComplexCohomology X} {β β' : ComplexCohomology Y}

/-- The push-forward of zero is zero. -/
theorem isPushforward_zero : IsPushforward f I J 0 0 := fun γ => by
  rw [zero_mul, zero_mul, map_zero, map_zero]

/-- Push-forward is additive. -/
theorem IsPushforward.add (h : IsPushforward f I J α β) (h' : IsPushforward f I J α' β') :
    IsPushforward f I J (α + α') (β + β') := fun γ => by
  rw [add_mul, add_mul, map_add, map_add, h γ, h' γ]

/-- Push-forward commutes with negation. -/
theorem IsPushforward.neg (h : IsPushforward f I J α β) : IsPushforward f I J (-α) (-β) :=
  fun γ => by rw [neg_mul, neg_mul, map_neg, map_neg, h γ]

/-- Push-forward commutes with subtraction. -/
theorem IsPushforward.sub (h : IsPushforward f I J α β) (h' : IsPushforward f I J α' β') :
    IsPushforward f I J (α - α') (β - β') := by
  simpa only [sub_eq_add_neg] using IsPushforward.add h (IsPushforward.neg h')

/-- Push-forward commutes with scalars. -/
theorem IsPushforward.smul (c : ℂ) (h : IsPushforward f I J α β) :
    IsPushforward f I J (c • α) (c • β) := fun γ => by
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, h γ]

/-- Push-forward commutes with finite sums. -/
theorem IsPushforward.sum {ι : Type*} {s : Finset ι} {a : ι → ComplexCohomology X}
    {b : ι → ComplexCohomology Y} (h : ∀ i ∈ s, IsPushforward f I J (a i) (b i)) :
    IsPushforward f I J (∑ i ∈ s, a i) (∑ i ∈ s, b i) := fun γ => by
  rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ

/-- **The projection formula.** -/
theorem IsPushforward.projection (h : IsPushforward f I J α β) (δ : ComplexCohomology Y) :
    IsPushforward f I J (α * ComplexCohomology.pullback f δ) (β * δ) := fun γ => by
  rw [mul_assoc, h, map_mul (ComplexCohomology.pullback f), mul_assoc]

/-- **The projection formula**, for a class on the left which commutes with the push-forward and
whose pull-back commutes with the pushed class, as every class of even degree does. -/
theorem IsPushforward.projection_left (h : IsPushforward f I J α β) {δ : ComplexCohomology Y}
    (hβ : Commute δ β) (hα : Commute (ComplexCohomology.pullback f δ) α) :
    IsPushforward f I J (ComplexCohomology.pullback f δ * α) (δ * β) := by
  rw [hβ.eq, hα.eq]
  exact IsPushforward.projection h δ

/-- **The projection formula** for a homogeneous class of even degree on the left. -/
theorem IsPushforward.projection_of_even (h : IsPushforward f I J α β) {n : ℕ} (hn : Even n)
    (a : singularCohomologyB ℂ Y ℂ n) :
    IsPushforward f I J (ComplexCohomology.pullback f (ComplexCohomology.of n a) * α)
      (ComplexCohomology.of n a * β) :=
  (IsPushforward.projection_left h) (commute_of_even ℂ hn a β) (by
    rw [ComplexCohomology.of, DirectSum.lof_eq_of, ComplexCohomology.pullback,
      singularCohomologyRingMap_of]
    exact commute_of_even ℂ hn _ α)

/-- **Push-forward is functorial.** -/
theorem IsPushforward.comp {g : C(Y, Z)} {K : ComplexCohomology Z →ₗ[ℂ] ℂ}
    {γ : ComplexCohomology Z} (h : IsPushforward f I J α β) (h' : IsPushforward g J K β γ) :
    IsPushforward (g.comp f) I K α γ := fun δ => by
  rw [h', h]
  exact congrArg (fun t => I (α * t)) (singularCohomologyRingMap_map ℂ g f δ)

/-- If the pairing of the target has no kernel, push-forwards are unique. -/
theorem IsPushforward.unique (hJ : ∀ b, (∀ γ, J (b * γ) = 0) → b = 0)
    (h : IsPushforward f I J α β) (h' : IsPushforward f I J α β') : β = β' :=
  sub_eq_zero.1 (hJ _ fun γ => by rw [sub_mul, map_sub, h γ, h' γ, sub_self])

end StableMappingClass
