/-
Points of a constant group scheme that do not commute.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.GroupTheory.Perm.Fin

/-!
# A constant group scheme

The functions on a finite group are the functions on a constant group scheme, and the elements of
the group are points of it.

## Main results

* `Published5.exists_points_not_commute`: an affine group scheme over the rational numbers with two
  rational points `g` and `h` such that `g * g` does not commute with `h`.
-/

open AffineGroup

namespace Published5

/-- The constant group scheme of the symmetric group on three letters has two rational points `g`
and `h` such that `g * g` does not commute with `h`: a cycle of length three and a transposition. -/
theorem exists_points_not_commute : ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra ℚ H)
    (g h : Points ℚ H ℚ), g * g * h ≠ h * (g * g) := by
  let _ := Hadic.FunctionMonoid.hopfAlgebra ℚ (Equiv.Perm (Fin 3))
  let p (a : Equiv.Perm (Fin 3)) : Points ℚ (Equiv.Perm (Fin 3) → ℚ) ℚ :=
    Points.of (Pi.evalAlgHom ℚ (fun _ : Equiv.Perm (Fin 3) => ℚ) a)
  have hp' : ∀ a f, (p a).hom f = f a := fun _ _ => rfl
  have hp : ∀ a b, p a * p b = p (a * b) := fun a b => by
    ext f
    have h : Bialgebra.comulAlgHom ℚ (Equiv.Perm (Fin 3) → ℚ) f =
        Hadic.FunctionMonoid.comul ℚ (Equiv.Perm (Fin 3)) f := rfl
    rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, h, Hadic.FunctionMonoid.comul_apply]
    simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, hp', Pi.single_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · exact fun y _ hy => by simp [Ne.symm hy]
    · simp
    · exact fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · simp
  refine ⟨Equiv.Perm (Fin 3) → ℚ, inferInstance, Hadic.FunctionMonoid.hopfAlgebra ℚ _,
    p (finRotate 3), p (Equiv.swap 0 1), fun h => ?_⟩
  rw [hp, hp, hp] at h
  have h₁ := congrArg (fun g => g.hom (Pi.single (finRotate 3 * finRotate 3 * Equiv.swap 0 1) 1)) h
  simp only [hp'] at h₁
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h₁
  exact one_ne_zero h₁

end Published5
