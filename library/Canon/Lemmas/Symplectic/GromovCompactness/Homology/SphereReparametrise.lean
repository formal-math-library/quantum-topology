/-
The class of a sphere does not depend on its parametrisation.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass
import Canon.Lemmas.Kleinian.Uniformisation.LimitCurve.Mobius
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The class of a reparametrised sphere

The invertible matrices over `ℂ` form a connected space: on the complex line through the identity
and a given one only finitely many are singular.  So a sphere composed with a Möbius
transformation is homotopic to the sphere and has its class.

## Main result

* `JHolomorphic.sphereClass_comp_smul`: the invariance.
-/

open Set Filter Topology OnePoint Matrix
open scoped unitInterval

noncomputable section

universe u

namespace JHolomorphic

/-- An invertible matrix is joined to the identity through invertible matrices. -/
theorem exists_path_gl (g : GL (Fin 2) ℂ) :
    ∃ γ : I → GL (Fin 2) ℂ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun c => 1 + c • ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)
  let P : Polynomial ℂ := (1 + Polynomial.C (g 0 0 - 1) * Polynomial.X) *
    (1 + Polynomial.C (g 1 1 - 1) * Polynomial.X) -
      Polynomial.C (g 0 1 * g 1 0) * Polynomial.X ^ 2
  have hP : ∀ c, P.eval c = (A c).det := fun c => by
    simp only [P, A, det_fin_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
    rw [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  have hP0 : P.eval 0 = 1 := by simp [hP, A]
  have hne : P ≠ 0 := fun h => by simp [h] at hP0
  obtain ⟨c, hc⟩ := ((Polynomial.finite_setOfPred_isRoot hne).countable.isPathConnected_compl_of_one_lt_rank
    (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)).joinedIn 0 (by simp [hP0]) 1
    (fun h => Matrix.GeneralLinearGroup.det_ne_zero g (by simpa [hP, A] using h))
  have hdet : ∀ s, (A (c s)).det ≠ 0 := fun s h => hc s ((hP _).trans h)
  have hA : Continuous fun s : I => A (c s) :=
    continuous_const.add (c.continuous.smul continuous_const)
  refine ⟨fun s => GeneralLinearGroup.mkOfDetNeZero _ (hdet s), Units.continuous_iff.2 ⟨hA, ?_⟩,
    Units.ext ?_, Units.ext ?_⟩
  · refine Continuous.congr (f := fun s => (A (c s))⁻¹)
      (continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet s))) hA.continuousAt) fun s => ?_
    rw [coe_units_inv]
    rfl
  · show A (c 0) = 1
    simp [A]
  · show A (c 1) = _
    simp [A]

variable {M : Type u} [TopologicalSpace M]

/-- **A sphere composed with a Möbius transformation has the class of the sphere.** -/
theorem sphereClass_comp_smul {S : OnePoint ℂ → M} (hS : Continuous S) (g : GL (Fin 2) ℂ) :
    sphereClass (fun x => S (g • x)) = sphereClass S := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_path_gl g
  have h := sphereClass_eq_of_homotopy (H := fun s x => S (γ s • x))
    (hS.comp (continuous_gl_smul_prod.comp
      ((hγ.comp continuous_fst).prodMk continuous_snd)))
  simpa [h0, h1] using h.symm

end JHolomorphic
