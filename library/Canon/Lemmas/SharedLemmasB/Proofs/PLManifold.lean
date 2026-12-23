import Canon.Bridge.Proofs.PL.Basic

/-!
# The two definitions of a piecewise-linear manifold agree

`PL.IsPLManifold` asks for piecewise-linear changes of charts, `Canon.IsPLManifold` also for a
Hausdorff space with a countable base. For finite-dimensional models the changes of charts are the
same, so the second notion is the first one for Hausdorff, second countable spaces.
-/

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The piecewise-linear manifolds of the second definition are those of the first that are
Hausdorff and second countable. -/
theorem isPLManifold_iff :
    Canon.IsPLManifold I M ↔ T2Space M ∧ SecondCountableTopology M ∧ PL.IsPLManifold I M := by
  refine ⟨fun h => ⟨h.toT2Space, h.toSecondCountableTopology, ?_⟩, fun ⟨_, _, _⟩ =>
    PL.IsPLManifold.toOther⟩
  have := h.toHasGroupoid
  rw [← PL.plGroupoid_eq] at this
  exact { }

end SharedLemmasB
