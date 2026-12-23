/-
The Dirac operator of a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.SpinConnection
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Direction

/-!
# The Dirac operator of a rotated frame

Let `e` and `e'` be smooth frames of a three-manifold such that the matrix `A` of `e'` in `e`
is a rotation at every point, and let `u` be a smooth vector field without zeros.  In the frame
model the spinors of both frames are quaternion valued functions; a spinor `ψ` of `e`
corresponds to the spinor `rotQ A ψ` of `e'` (`SeibergWitten.rotQ`), and a one-form with the
components `a` in `e` to the one-form with the components `A (a - β)` in `e'`, where `β` is the
one-form `SeibergWitten.frameRotationForm` by which the base gauge fields of the two frames
differ.

* `SeibergWitten.frameDeriv_imQ_direction_of_rotation`: the derivatives of the direction of `u`
  in the two frames.
* `SeibergWitten.spinorDeriv_of_rotation`: the covariant derivatives of the rotated spinor are
  `∑ k, A i k • rotQ A (∇_k ψ)`.
* `SeibergWitten.dirac_of_rotation`: the Dirac operator of `e'` at the rotated spinor is the
  rotation of the Dirac operator of `e`.
-/

open Set Manifold MeasureTheory Matrix Quaternion
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The quaternion identity behind the covariant derivative of a spinor in a rotated frame. -/
theorem spinorDeriv_rotation_algebra (ψ dψ Γ W N dN : ℍ[ℝ]) (a β : ℝ) (hNN : N * N = -1)
    (hW : W - N * W * N = (2 * β) • N) :
    dψ + (1 / 2 : ℝ) • (W * ψ - ψ * W) + (1 / 2 : ℝ) • ((Γ - W) * ψ)
        - (1 / 2 : ℝ) • (ψ * (dN + (1 / 2 : ℝ) • (W * N - N * W)) * N)
        - ((a - β) / 2) • (ψ * N) =
      dψ + (1 / 2 : ℝ) • (Γ * ψ) - (1 / 2 : ℝ) • (ψ * dN * N) - (a / 2) • (ψ * N) := by
  have h1 : ψ * (W * N) * N = -(ψ * W) := by
    rw [mul_assoc, mul_assoc, hNN, mul_neg, mul_one, mul_neg]
  have h2 : ψ * (N * W) * N = ψ * W - (2 * β) • (ψ * N) := by
    have h : N * W * N = W - (2 * β) • N := by rw [← hW]; abel
    rw [mul_assoc, h, mul_sub, mul_smul_comm]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  module

/-- The terms of the covariant derivative of a rotated spinor, as one sum of rotated terms. -/
theorem sum_smul_rotQ_spinorDeriv {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (c b : Fin 3 → ℝ) (D G F : Fin 3 → ℍ[ℝ]) (ψ N : ℍ[ℝ]) :
    ∑ k, c k • rotQ A (D k) + (1 / 2 : ℝ) • ((∑ k, c k • rotQ A (G k)) * rotQ A ψ)
        - (1 / 2 : ℝ) • (rotQ A ψ * (∑ k, c k • rotQ A (F k)) * rotQ A N)
        - ((∑ k, c k * b k) / 2) • (rotQ A ψ * rotQ A N) =
      ∑ k, c k • rotQ A (D k + (1 / 2 : ℝ) • (G k * ψ) - (1 / 2 : ℝ) • (ψ * F k * N)
        - (b k / 2) • (ψ * N)) := by
  have hΦ := rotQ_mul hA hdet
  have e1 : (1 / 2 : ℝ) • ((∑ k, c k • rotQ A (G k)) * rotQ A ψ) =
      ∑ k, c k • rotQ A ((1 / 2 : ℝ) • (G k * ψ)) := by
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rotQ_smul, hΦ, smul_mul_assoc, smul_comm]
  have e2 : (1 / 2 : ℝ) • (rotQ A ψ * (∑ k, c k • rotQ A (F k)) * rotQ A N) =
      ∑ k, c k • rotQ A ((1 / 2 : ℝ) • (ψ * F k * N)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rotQ_smul, hΦ, hΦ, mul_smul_comm, smul_mul_assoc, smul_comm]
  have e3 : ((∑ k, c k * b k) / 2) • (rotQ A ψ * rotQ A N) =
      ∑ k, c k • rotQ A ((b k / 2) • (ψ * N)) := by
    rw [Finset.sum_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rotQ_smul, hΦ, mul_div_assoc, mul_smul]
  rw [e1, e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add, ← smul_sub, ← smul_sub, ← rotQ_add, ← rotQ_sub, ← rotQ_sub]

/-- The square of the imaginary quaternion of a unit vector is `-1`. -/
theorem imQ_mul_self_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) : imQ n * imQ n = -1 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-- A column of a matrix, as a combination of imaginary units, is a rotated imaginary unit. -/
theorem sum_smul_imQ_single (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    ∑ i, A i k • imQ (Pi.single i 1) = rotQ A (imQ (Pi.single k 1)) := by
  rw [rotQ_imQ, Matrix.mulVec_single_one, Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- **The derivative of the direction in a rotated frame.**  Let the matrix `A` of the smooth
frame `e'` in the smooth frame `e` be orthogonal at every point, with the angular velocities
`w k` of its rows along `e k`, and let `u` be a smooth vector field without zeros, with the
directions `n` in `e` and `n' = A n` in `e'`.  As imaginary quaternions,
`e' i n' = ∑ k, A i k • rotQ A (e k n + w k × n)`. -/
theorem frameDeriv_imQ_direction_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (i : Fin 3) (x : M) :
    frameDeriv e' i (fun y => imQ (direction he' u y)) x =
      ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
        (frameDeriv e k (fun y => imQ (direction he u y)) x
          + imQ (frameAngularVelocity he e' k x ⨯₃ direction he u x)) := by
  set R : Fin 3 → M → Fin 3 → ℝ := fun i z => frameMatrix he e' z i with hRdef
  have hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i) := fun i =>
    contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
  have hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0 := by
    intro x i j
    have h := congrFun (congrFun (hA x) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u) :=
    contMDiff_direction he' u hu hu0
  have hdir : direction he' u = fun y i => R i y ⬝ᵥ direction he u y :=
    funext fun y => direction_eq_mulVec he he' (hA y) u
  rw [frameDeriv_eq_sum_frameMatrix_smul he e' i]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h1 : frameDeriv e k (fun y => imQ (direction he' u y)) x =
      imQ (frameDeriv e k (direction he' u) x) :=
    frameDeriv_clm_apply e k imQCLM (hn'.mdifferentiableAt (by simp))
  have h2 : frameDeriv e k (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e k (direction he u) x) :=
    frameDeriv_clm_apply e k imQCLM (hn.mdifferentiableAt (by simp))
  rw [h1, h2, ← imQ_add, rotQ_imQ, hdir, frameDeriv_dotProduct_rows hR hRo hn k x]
  rfl

omit [BoundarylessManifold I M] in
/-- **The covariant derivative of a spinor in a rotated frame.**  The spinor `rotQ A ψ`, with
the one-form `A (a - β)` (`β` the one-form `SeibergWitten.frameRotationForm`) and the
derivatives given by the Leibniz rule, has the covariant derivatives
`∑ k, A i k • rotQ A (∇_k ψ)`. -/
theorem spinorDeriv_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he' u x
        (fun m => ∑ n, frameMatrix he e' x m n * (a n - frameRotationForm he e' u n x))
        (rotQ (frameMatrix he e' x) ψ)
        (fun i => ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
          (dψ k + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * ψ
            - ψ * imQ (frameAngularVelocity he e' k x)))) i =
      ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x) (spinorDeriv he u x a ψ dψ k) := by
  have hN : imQ (direction he' u x) =
      rotQ (frameMatrix he e' x) (imQ (direction he u x)) := by
    rw [direction_eq_mulVec he he' (hA x) u, rotQ_imQ]
  have hn1 : direction he u x ⬝ᵥ direction he u x = 1 := by
    have h := sum_direction_sq he u (hu0 x)
    simp only [dotProduct, ← pow_two]
    exact h
  unfold spinorDeriv
  beta_reduce
  rw [spinCoeff_of_rotation he he' hA hdet i x,
    frameDeriv_imQ_direction_of_rotation he he' hA hu hu0 i x, hN,
    sum_smul_rotQ_spinorDeriv (hA x) (hdet x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  rw [imQ_cross]
  refine spinorDeriv_rotation_algebra _ _ _ _ _ _ _ _ (imQ_mul_self_of_unit hn1) ?_
  rw [imQ_sub_mul_mul hn1, dotProduct_comm]
  rfl

omit [BoundarylessManifold I M] in
/-- **The Dirac operator in a rotated frame.**  Let the matrix `A` of the smooth frame `e'` in
the smooth frame `e` be a rotation at every point and let `u` be a smooth vector field without
zeros.  For the spinor `rotQ A ψ`, the one-form with the components `A (a - β)` in `e'` (`β`
the one-form `SeibergWitten.frameRotationForm`) and the derivatives of the rotated spinor given
by the Leibniz rule, the Dirac operator of `e'` is the rotation of the Dirac operator of `e`:
`D' (rotQ A ψ) = rotQ A (D ψ)`. -/
theorem dirac_of_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he' u x
        (fun m => ∑ n, frameMatrix he e' x m n * (a n - frameRotationForm he e' u n x))
        (rotQ (frameMatrix he e' x) ψ)
        (fun i => ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
          (dψ k + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * ψ
            - ψ * imQ (frameAngularVelocity he e' k x)))) =
      rotQ (frameMatrix he e' x) (dirac he u x a ψ dψ) := by
  unfold dirac clifford
  simp_rw [spinorDeriv_of_rotation he he' hA hdet hu hu0 x a ψ dψ]
  rw [rotQ_sum]
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rotQ_mul (hA x) (hdet x), ← sum_smul_imQ_single, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc]

end SeibergWitten
