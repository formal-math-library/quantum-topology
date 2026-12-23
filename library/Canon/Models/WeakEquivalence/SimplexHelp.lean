import Canon.Models.WeakEquivalence.BallHelp
import Canon.Models.WeakEquivalence.BallHomotopy
import Canon.Models.WeakEquivalence.CubeHelp

namespace WeakEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A weak homotopy equivalence has `Help` for every pair (closed ball, sphere). -/
theorem help_ball {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    Help f (Ball n) (ballSphere n) := by
  cases n with
  | zero => exact help_ball_zero hf
  | succ m => exact (cubeHelp f hf m).help_ball

/-- A weak homotopy equivalence has `HelpHomotopy` for every pair (standard simplex, boundary). -/
theorem helpHomotopy_simplex {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    HelpHomotopy f (Simplex n) (simplexBoundary n) := by
  obtain ⟨e, he⟩ := exists_simplex_homeomorph_ball n
  exact HelpHomotopy.of_homeomorph e he (help_ball hf n).helpHomotopy_ball

end WeakEquivalence
