import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two-level system

The Hilbert space `ℂ²` with its ground state `e₀` and excited state `e₁`, and the lowering and
raising operators `a`, `a†` between them: `a e₁ = e₀`, `a e₀ = 0`, `a† e₀ = e₁`, `a† e₁ = 0`.
-/

namespace TwoLevelSystem

/-- The state space `ℂ²` of the two-level system. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 2)

/-- The ground state `e₀`. -/
noncomputable def ground : Space := EuclideanSpace.single 0 1

/-- The excited state `e₁`. -/
noncomputable def excited : Space := EuclideanSpace.single 1 1

/-- The lowering operator `a`, `x ↦ x₁ e₀`. -/
noncomputable def lower : Module.End ℂ Space :=
  (LinearMap.toSpanSingleton ℂ Space ground).comp (EuclideanSpace.proj (1 : Fin 2)).toLinearMap

/-- The raising operator `a†`, `x ↦ x₀ e₁`. -/
noncomputable def raise : Module.End ℂ Space :=
  (LinearMap.toSpanSingleton ℂ Space excited).comp (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

/-- The lowering operator sends `x` to `x₁ e₀`. -/
theorem lower_apply (x : Space) : lower x = x 1 • ground := rfl

/-- The raising operator sends `x` to `x₀ e₁`. -/
theorem raise_apply (x : Space) : raise x = x 0 • excited := rfl

/-- The lowering operator annihilates the ground state. -/
@[simp] theorem lower_ground : lower ground = 0 := by
  simp [lower_apply, ground]

/-- The lowering operator sends the excited state to the ground state. -/
@[simp] theorem lower_excited : lower excited = ground := by
  simp [lower_apply, excited]

/-- The raising operator sends the ground state to the excited state. -/
@[simp] theorem raise_ground : raise ground = excited := by
  simp [raise_apply, ground]

/-- The raising operator annihilates the excited state. -/
@[simp] theorem raise_excited : raise excited = 0 := by
  simp [raise_apply, excited]

/-- The ground state has norm `1`. -/
@[simp] theorem norm_ground : ‖ground‖ = 1 := by
  simp [ground]

/-- The inner product of the ground state with itself is `1`. -/
@[simp] theorem inner_ground_ground : inner ℂ ground ground = 1 := by
  simp [ground]

/-- The ground state and the excited state are orthogonal. -/
@[simp] theorem inner_ground_excited : inner ℂ ground excited = 0 := by
  simp [ground, excited, EuclideanSpace.inner_single_left]

end TwoLevelSystem
