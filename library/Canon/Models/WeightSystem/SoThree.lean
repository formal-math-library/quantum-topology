import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace JacobiDiagram.SoThreeWeight

def eps (a b c : Fin 3) : ℤ :=
  if a = b ∨ b = c ∨ a = c then 0 else if b = a + 1 then 1 else -1

theorem eps_cyclic (a b c : Fin 3) : eps b c a = eps a b c := by
  revert a b c; decide

theorem eps_anti (a b c : Fin 3) : eps a c b = -eps a b c := by
  revert a b c; decide

theorem eps_jacobi (a b c d : Fin 3) :
    ∑ e, eps a b e * eps e c d + ∑ e, eps b c e * eps e a d + ∑ e, eps c a e * eps e b d = 0 := by
  revert a b c d; decide

def rho (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun b c => eps a b c

def omegaZ {n : ℕ} (i j : Fin n) : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℤ :=
  Matrix.of fun p q => ∑ a : Fin 3, ∏ k, if k = i ∨ k = j then rho a (p k) (q k)
    else if p k = q k then 1 else 0

theorem omegaZ_mul_ne :
    omegaZ (0 : Fin 3) 1 * omegaZ 0 2 ≠ omegaZ 0 2 * omegaZ 0 1 := by
  intro h
  have := congrFun (congrFun h ![0, 0, 1]) ![1, 2, 2]
  revert this
  decide

end JacobiDiagram.SoThreeWeight
