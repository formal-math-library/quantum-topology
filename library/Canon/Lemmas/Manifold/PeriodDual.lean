/-
Poincaré duality between forms and loops, read on closed one-forms with integral periods.
-/
import Canon.Manifold.Period

/-!
# Duality with the closed one-forms with integral periods

`Manifold.IsPeriodDual` pairs a form with the pull-backs of `dθ / 2π` by smooth maps to the unit
circle.  These pull-backs are the forms of `Manifold.HasPeriods`, and this file states the
duality for them.

* `Manifold.IsPeriodDual.integral_eq`: the pairing of a dual form with a form of periods `α`.
* `Manifold.isPeriodDual_of_forall_hasPeriods`: a form is dual to `r` times `c` when it pairs in
  this way with every form with integral periods.
-/

universe u

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  {o : Orientation I M} {k : ℕ} {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {r : ℝ}
  {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- A form dual to `r` times `c` pairs with a closed one-form of periods `α` as `r * α c`. -/
theorem IsPeriodDual.integral_eq (h : IsPeriodDual I o β r c)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ} (hη : HasPeriods I η α) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η β) = r * α c := by
  obtain ⟨F, hF, hα, rfl⟩ := hη
  exact h.2.2.2 F α hF hα.2.1 hα

/-- On a compact manifold without boundary of dimension `k + 1`, a form of degree `k` which pairs
with every closed one-form of periods `α` as `r * α c` is dual to `r` times `c`. -/
theorem isPeriodDual_of_forall_hasPeriods [CompactSpace M] [BoundarylessManifold I M]
    (hk : k + 1 = Module.finrank ℝ E)
    (h : ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
      HasPeriods I η α → integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η β) = r * α c) :
    IsPeriodDual I o β r c :=
  ⟨inferInstance, inferInstance, hk, fun F α hF _ hα => h _ α ⟨F, hF, hα, rfl⟩⟩

end Manifold
