/-
Schur functions as limits of quotients of alternants.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Values

/-!
# Schur functions and alternants

`SymmetricFunction.schur` defines a Schur function by the determinant of Jacobi and Trudi. Macdonald
defines it as the limit, for growing numbers of variables, of the quotients of alternants. Here the
two are compared.

## Main results

* `SymmetricFunctionRing.eq_ofComplete_schur_iff`: the Schur function of a diagram is the one
  symmetric function whose values are the quotients of alternants.
-/

namespace SymmetricFunctionRing

open MvPolynomial FurtherTheory.SymmetricLimit

variable {R : Type*} [CommRing R]

/-- Two symmetric functions with the same values in all large numbers of variables are equal. -/
theorem eq_of_forall_le_proj_eq {f g : SymmetricFunctionRing R} {M : ℕ}
    (h : ∀ N, M ≤ N → proj N f = proj N g) : f = g := by
  have key : ∀ k N, M ≤ N + k → proj N f = proj N g := fun k => by
    induction k with
    | zero => exact fun N hN => h N hN
    | succ k ih =>
      intro N hN
      rw [← killCompl_proj N f, ← killCompl_proj N g, ih (N + 1) (by omega)]
  exact ext_proj fun N => key M N (Nat.le_add_left M N)

/-- **Schur functions by alternants.** The Schur function `s_μ` is the one symmetric function whose
value in any number `N` of variables, at least the number of rows of `μ`, is the quotient
`det (x_j ^ (μ_i + N - i)) / det (x_j ^ (N - i))`. -/
theorem eq_ofComplete_schur_iff [IsDomain R] {f : SymmetricFunctionRing R} {μ : YoungDiagram} :
    f = ofComplete R (SymmetricFunction.schur R μ) ↔ ∀ N, μ.colLen 0 ≤ N →
      proj N f * Matrix.det (Matrix.of fun i j : Fin N =>
          (X j : MvPolynomial (Fin N) R) ^ (N - 1 - (i : ℕ))) =
        Matrix.det (Matrix.of fun i j : Fin N =>
          (X j : MvPolynomial (Fin N) R) ^ (μ.rowLen i + (N - 1 - (i : ℕ)))) := by
  refine ⟨fun h N hN => h ▸ proj_ofComplete_schur_mul N μ hN, fun h =>
    eq_of_forall_le_proj_eq fun N hN => mul_right_cancel₀ (fun h0 => ?_)
      ((h N hN).trans (proj_ofComplete_schur_mul N μ hN).symm)⟩
  have hv : (Matrix.of fun i j : Fin N => (X j : MvPolynomial (Fin N) R) ^ (N - 1 - (i : ℕ))) =
      (Matrix.vandermonde fun j => X j).transpose.submatrix Fin.revPerm id := by
    ext1 i j
    simp [Matrix.vandermonde_apply, Fin.val_rev, Nat.sub_sub, add_comm]
  rw [hv, Matrix.det_permute, Matrix.det_transpose] at h0
  exact Matrix.det_vandermonde_ne_zero_iff.2 (X_injective (R := R))
    (((Units.isUnit _).map (Int.castRingHom _)).mul_right_eq_zero.1 h0)

end SymmetricFunctionRing
