import Canon.Lemmas.NormalSurface.Gluing.Indecomposable
import Canon.Published3.NormalSurface.FundamentalSolution

/-!
# Minimal Hilbert bases and indecomposable solutions

`NormalSurface.IsIndecomposableSolution E x` speaks of a homogeneous system given by a list `E` of
equations, and asks that no solution lies between `0` and `x`.  The official elements of the minimal
Hilbert basis belong to a system given by a matrix, and are not sums of two nonzero solutions.  For
the matrix whose rows are the equations of the list both are the same.
-/

open Matrix

namespace Published3.Links.FundamentalSolution

variable {n : Type*} [Fintype n] {E : List (n → ℤ)}

/-- The solutions of the equations of the list are those of the matrix. -/
theorem solvesAll_iff (x : n → ℕ) :
    NormalSurface.SolvesAll E x ↔ of E.get *ᵥ (fun i => (x i : ℤ)) = 0 := by
  rw [funext_iff, NormalSurface.SolvesAll, List.forall_mem_iff_get]
  rfl

/-- **Minimal Hilbert bases**: the indecomposable solutions of a list of equations are the minimal
Hilbert basis of the system with these equations. -/
theorem isIndecomposableSolution_iff (x : n → ℕ) :
    NormalSurface.IsIndecomposableSolution E x ↔
      Published3.NormalSurface.IsHilbertBasisElement (of E.get) x := by
  simp only [NormalSurface.IsIndecomposableSolution,
    Published3.NormalSurface.IsHilbertBasisElement, ← solvesAll_iff]
  constructor
  · rintro ⟨h0, hx, h⟩
    refine ⟨hx, h0, fun y z hy _ e => (h y hy (e ▸ le_self_add)).imp_right fun hyx => ?_⟩
    rw [hyx] at e
    exact left_eq_add.1 e
  · rintro ⟨hx, h0, h⟩
    refine ⟨h0, hx, fun y hy hle => (h y (x - y) hy (hx.sub hy hle)
      (funext fun i => (Nat.add_sub_cancel' (hle i)).symm)).imp_right fun hxy => ?_⟩
    exact hle.antisymm fun i => Nat.sub_eq_zero_iff_le.1 (congrFun hxy i)

end Published3.Links.FundamentalSolution
