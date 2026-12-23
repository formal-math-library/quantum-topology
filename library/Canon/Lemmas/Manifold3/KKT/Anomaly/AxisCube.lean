/-
The cube of the Maurer–Cartan form of moving orthonormal rows.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Triangular
import Canon.Lemmas.Manifold3.KKT.Anomaly.RotationForm

/-!
# The cube of the connection of a moving frame

For a change of frame whose rows are a moving positive orthonormal frame, the Maurer–Cartan form
is conjugate to the matrix of the cross product with the axial vector of the frame.  So the trace
of its cube is six times the determinant of the three values of the axial vector.

## Main definitions

* `Manifold3.KKT.rowMap`: the endomorphism with given rows.

## Main results

* `Manifold3.KKT.cubeTraceForm_rows`
* `Manifold3.KKT.isFrameVelocity_mfderiv`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

/-- The endomorphism of three-space with given rows. -/
def rowMap : (Fin 3 → R3) →L[ℝ] EndThree :=
  LinearMap.toContinuousLinearMap (endMatrix.symm.toLinearMap.comp
    (LinearMap.pi fun i => LinearMap.pi fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.comp (LinearMap.proj i)))

theorem endMatrix_rowMap (h : Fin 3 → R3) :
    endMatrix (rowMap h) = Matrix.of fun i j => h i j :=
  endMatrix.apply_symm_apply _

theorem rowMap_apply (h : Fin 3 → R3) (w : R3) (i : Fin 3) : rowMap h w i = ⟪h i, w⟫ := by
  rw [inner_eq_sum]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp [Fin.sum_univ_three, ← endMatrix_apply, endMatrix_rowMap, mul_comm]

/-- A change by orthonormal rows is invertible with the transpose as inverse. -/
theorem endMatrix_inverse_rowMap {h : Fin 3 → R3} (hh : Orthonormal ℝ h) :
    endMatrix (Ring.inverse (rowMap h)) = (Matrix.of fun i j => h i j)ᵀ := by
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => h i j with hH
  have h1 : H * Hᵀ = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 hh i j
    rw [inner_eq_sum] at this
    simpa [hH, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have h2 : Hᵀ * H = 1 := mul_eq_one_comm.1 h1
  let u : EndThreeˣ := ⟨rowMap h, endMatrix.symm Hᵀ,
    endMatrix.injective (by rw [map_mul, endMatrix_rowMap, AlgEquiv.apply_symm_apply, map_one, h1]),
    endMatrix.injective (by rw [map_mul, endMatrix_rowMap, AlgEquiv.apply_symm_apply, map_one, h2])⟩
  show endMatrix (Ring.inverse (u : EndThree)) = Hᵀ
  rw [Ring.inverse_unit]
  exact endMatrix.apply_symm_apply _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → Fin 3 → R3} {x : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a moving positive orthonormal frame is a velocity of it. -/
theorem isFrameVelocity_mfderiv (hh : ∀ y, IsFrame (h y))
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x) (v : R3) :
    IsFrameVelocity (h x) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x v) := by
  intro a b
  have hF : HasFDerivAt (fun H : Fin 3 → R3 => ⟪H a, H b⟫)
      ((fderivInnerCLM ℝ (h x a, h x b)).comp
        ((ContinuousLinearMap.proj a).prod (ContinuousLinearMap.proj b))) (h x) :=
    (hasFDerivAt_apply a (h x)).inner ℝ (hasFDerivAt_apply b (h x))
  have h0 := (hF.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
  have hc : ((fun H : Fin 3 → R3 => ⟪H a, H b⟫) ∘ h) = fun _ => if a = b then (1 : ℝ) else 0 :=
    funext fun y => orthonormal_iff_ite.1 (hh y).1 a b
  rw [hc, mfderiv_const] at h0
  have h1 := (DFunLike.congr_fun h0 v :)
  have h2 : ⟪h x a, (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x v : Fin 3 → R3) b⟫ +
      ⟪(mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x v : Fin 3 → R3) a, h x b⟫ = 0 :=
    (fderivInnerCLM_apply (𝕜 := ℝ) _ _).symm.trans h1.symm
  rw [← h2, real_inner_comm (h x b)]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a change by rows. -/
theorem mvfderiv_rowMap (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x) (v : R3) :
    mvfderiv (𝓡 3) (fun y => rowMap (h y)) x v =
      rowMap (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x v) := by
  show mfderiv (𝓡 3) 𝓘(ℝ, EndThree) (rowMap ∘ h) x v = _
  rw [(rowMap.hasFDerivAt.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The cube of the Maurer–Cartan form of moving rows.** -/
theorem cubeTraceForm_rows {g : M → EndThree} (hg : ∀ y w i, g y w i = ⟪h y i, w⟫)
    (hh : ∀ y, IsFrame (h y)) (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x)
    (v : Fin 3 → R3) :
    cubeTraceForm g x v =
      6 * tripleDet (frameAxis (h x) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x (v 0)))
        (frameAxis (h x) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x (v 1)))
        (frameAxis (h x) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x (v 2))) := by
  obtain rfl : g = fun y => rowMap (h y) := funext fun y => ContinuousLinearMap.ext fun w =>
    PiLp.ext fun i => (hg y w i).trans (rowMap_apply _ w i).symm
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => h x i j
  set w : R3 → Fin 3 → R3 := fun u => mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → R3) h x u
  set a : R3 → R3 := fun u => frameAxis (h x) (w u)
  let N : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun u =>
    (Matrix.of fun i j => w u i j) * Hᵀ
  have hN : ∀ u i j, N u i j = cross (a u) (EuclideanSpace.single i 1) j := by
    intro u i j
    have h1 : N u i j = ⟪h x j, w u i⟫ := by
      simp [N, H, Matrix.mul_apply, Fin.sum_univ_three, inner_eq_sum]
      ring
    have hv : w u i = frameCombination (h x) (cross (a u) (EuclideanSpace.single i 1)) :=
      frameVelocity_eq (hh x) (isFrameVelocity_mfderiv hh hd u) i
    rw [h1, hv, frameCombination_apply, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, orthonormal_iff_ite.1 (hh x).1, if_pos rfl, mul_one]
    · intro k _ hk
      rw [real_inner_smul_right, orthonormal_iff_ite.1 (hh x).1, if_neg (Ne.symm hk), mul_zero]
    · simp
  have hcube : ∀ b₀ b₁ b₂, traceThree (maurerCartan (fun y => rowMap (h y)) x b₀ *
      maurerCartan (fun y => rowMap (h y)) x b₁ * maurerCartan (fun y => rowMap (h y)) x b₂) =
      tripleDet (a b₀) (a b₁) (a b₂) := by
    intro b₀ b₁ b₂
    have hm : ∀ u, endMatrix (maurerCartan (fun y => rowMap (h y)) x u) =
        Hᵀ * Matrix.of fun i j => w u i j := fun u => by
      refine (congrArg endMatrix (maurerCartan_apply (fun y => rowMap (h y)) x u)).trans ?_
      rw [map_mul, endMatrix_inverse_rowMap (hh x).1]
      exact congrArg (Hᵀ * ·) ((congrArg endMatrix (mvfderiv_rowMap hd u)).trans
        (endMatrix_rowMap _))
    rw [traceThree_eq_sum, map_mul, map_mul, hm, hm, hm]
    show Matrix.trace _ = _
    rw [Matrix.mul_assoc Hᵀ, Matrix.mul_assoc Hᵀ, Matrix.trace_mul_comm Hᵀ,
      show (Matrix.of fun i j => w b₀ i j) * (Hᵀ * Matrix.of fun i j => w b₁ i j) *
        (Hᵀ * Matrix.of fun i j => w b₂ i j) * Hᵀ = N b₀ * N b₁ * N b₂ by
        simp only [N, Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, hN, tripleDet, cross_apply]
    ring
  refine (cubeTraceForm_apply _ x v).trans ?_
  simp only [hcube]
  have e : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  rw [e]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', Equiv.swap_apply_def, tripleDet, a, w]
  ring

end Manifold3.KKT

end
