import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Uniqueness of the connection of Levi-Civita

For a covariant derivative on the tangent bundle of a Riemannian manifold that has no torsion
and is compatible with the metric, the formula of Koszul
(`CovariantDerivative.two_mul_inner_apply_eq_koszul`) expresses the inner products of a
covariant derivative of a vector field through derivatives of inner products and brackets of
vector fields.  Hence two such covariant derivatives agree on every vector field at every point
where the field is differentiable
(`CovariantDerivative.apply_eq_of_torsion_eq_zero_of_isMetricCompatible`).
-/

open Bundle Manifold
open scoped ContDiff

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The formula of Koszul: for a covariant derivative on the tangent bundle without torsion and
compatible with the metric, twice the inner product of the covariant derivative of `Y` along `X`
with `Z` is expressed by derivatives of inner products and by brackets of the three fields. -/
theorem two_mul_inner_apply_eq_koszul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ht : cov.torsion = 0)
    (hm : CovariantDerivative.IsMetricCompatible (I := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (by exact cov))
    {X Y Z : Π x : M, TangentSpace I x}
    {x : M} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * inner ℝ (cov Y x (X x)) (Z x) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (Y x) -
        mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (Z x) +
        inner ℝ (VectorField.mlieBracket I X Y x) (Z x) -
        inner ℝ (VectorField.mlieBracket I Y Z x) (X x) -
        inner ℝ (VectorField.mlieBracket I X Z x) (Y x) := by
  have m1 := hm.mvfderiv_inner_eq X hY hZ
  have m2 := hm.mvfderiv_inner_eq Y hZ hX
  have m3 := hm.mvfderiv_inner_eq Z hX hY
  have i4 := congrArg (fun u ↦ inner ℝ u (Z x)) ((cov.torsion_eq_zero_iff.1 ht) hX hY)
  have i5 := congrArg (fun u ↦ inner ℝ u (X x)) ((cov.torsion_eq_zero_iff.1 ht) hY hZ)
  have i6 := congrArg (fun u ↦ inner ℝ u (Y x)) ((cov.torsion_eq_zero_iff.1 ht) hX hZ)
  simp only [inner_sub_left] at i4 i5 i6
  beta_reduce at m1 m2 m3
  rw [real_inner_comm (cov Z x (X x)) (Y x)] at m1
  rw [real_inner_comm (cov X x (Y x)) (Z x)] at m2
  rw [real_inner_comm (cov Y x (Z x)) (X x)] at m3
  linear_combination -m1 - m2 + m3 + i4 - i5 - i6

/-- Two covariant derivatives on the tangent bundle that have no torsion and are compatible with
the metric agree on every vector field at every point where the field is differentiable: the
connection of Levi-Civita is unique. -/
theorem apply_eq_of_torsion_eq_zero_of_isMetricCompatible
    (cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ht : cov.torsion = 0)
    (hm : CovariantDerivative.IsMetricCompatible (I := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (by exact cov))
    (ht' : cov'.torsion = 0)
    (hm' : CovariantDerivative.IsMetricCompatible (I := I) (F := E)
      (V := fun x : M ↦ TangentSpace I x) (by exact cov'))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) : cov Y x = cov' Y x := by
  apply VectorBundle.injective_eval_mdifferentiableAt_sec I E (fun x : M ↦ TangentSpace I x)
    (TangentSpace I x) x
  funext X hX
  refine ext_inner_right ℝ fun w ↦ ?_
  have hZ : MDiffAt (T% (FiberBundle.extend E w)) x := FiberBundle.mdifferentiableAt_extend ..
  have k := two_mul_inner_apply_eq_koszul cov ht hm hX hY hZ
  have k' := two_mul_inner_apply_eq_koszul cov' ht' hm' hX hY hZ
  rw [FiberBundle.extend_apply_self] at k k'
  linarith

end CovariantDerivative
