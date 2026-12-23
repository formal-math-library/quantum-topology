import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.Manifold.DeRham

/-!
# The de Rham cohomology of a manifold, defined twice

The library has two complexes of differential forms.  In `Manifold.deRhamCohomology` a form is read
in a chart by the change of coordinates, in `DeRham.cohomology` by the derivative of the inverse
chart.  Both have the same smooth forms and the same exterior derivative, so closed and exact forms
are the same, and so is the cohomology.

## Main results

* `SharedLemmasB.DeRhamClasses.smoothForms_eq`, `extDeriv_eq`: smooth forms and their derivatives.
* `SharedLemmasB.DeRhamClasses.exists_equiv`: the cohomology, with the classes of closed forms.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace SharedLemmasB.DeRhamClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

variable {M} in
/-- On the image of a chart the two ways to read a form in the chart agree. -/
theorem formInChart_eq (σ : M → E [⋀^Fin q]→L[ℝ] ℝ) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    LieGroup.formInChartFin I σ x y = Manifold.formInChartB I x σ y :=
  congrArg (σ ((extChartAt I x).symm y)).compContinuousLinearMap
    (DeRham.mfderivWithin_extChartAt_symm_eq_tangentCoordChange hy)

/-- The smooth forms are the same. -/
theorem smoothForms_eq (q : ℕ) : DeRham.smoothForms I M q = Manifold.smoothForms I M q :=
  Submodule.ext fun σ => forall_congr' fun x =>
    contDiffOn_congr fun _ hy => formInChart_eq I σ x hy

variable {M} in
/-- The exterior derivative is the same. -/
theorem extDeriv_eq (σ : M → E [⋀^Fin q]→L[ℝ] ℝ) :
    LieGroup.extDerivForm I σ = Manifold.extDeriv I σ := by
  funext x
  exact Filter.EventuallyEq.extDerivWithin_eq
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x)
      fun _ hy => formInChart_eq I σ x hy) (formInChart_eq I σ x (mem_extChartAt_target x))

/-- The exact forms are the same. -/
theorem exactForms_eq (q : ℕ) : DeRham.exactForms I M q = Manifold.exactForms I M q := by
  obtain - | q := q
  · rfl
  refine Submodule.ext fun τ => ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ.1, (smoothForms_eq I M q).le σ.2⟩, (extDeriv_eq I σ.1).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ.1, (smoothForms_eq I M q).ge σ.2⟩, extDeriv_eq I σ.1⟩

/-- **The two definitions of de Rham cohomology agree**: the class of a closed form corresponds to
its class. -/
theorem exists_equiv (q : ℕ) :
    ∃ e : Manifold.deRhamCohomology I M q ≃ₗ[ℝ] DeRham.cohomology I M q,
      ∀ η : LinearMap.ker (Manifold.extDerivLinear I M q),
        (e (Submodule.Quotient.mk η)).1 = Submodule.Quotient.mk η.1.1 := by
  let L : LinearMap.ker (Manifold.extDerivLinear I M q) →ₗ[ℝ]
      (M → E [⋀^Fin q]→L[ℝ] ℝ) ⧸ DeRham.exactForms I M q :=
    (DeRham.exactForms I M q).mkQ ∘ₗ (Manifold.smoothForms I M q).subtype ∘ₗ
      (LinearMap.ker (Manifold.extDerivLinear I M q)).subtype
  have hL : LinearMap.ker L = (Manifold.exactForms I M q).comap
      ((Manifold.smoothForms I M q).subtype ∘ₗ
        (LinearMap.ker (Manifold.extDerivLinear I M q)).subtype) := by
    rw [← exactForms_eq, LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hr : LinearMap.range L = (DeRham.closedForms I M q).map (DeRham.exactForms I M q).mkQ := by
    refine Submodule.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨η, rfl⟩
      exact ⟨_, ⟨⟨η.1.1, (smoothForms_eq I M q).ge η.1.2⟩,
        (extDeriv_eq I η.1.1).trans η.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨⟨⟨σ.1, (smoothForms_eq I M q).le σ.2⟩, (extDeriv_eq I σ.1).symm.trans hσ⟩, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hL.symm).trans
    (L.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)), fun η => rfl⟩

end SharedLemmasB.DeRhamClasses
