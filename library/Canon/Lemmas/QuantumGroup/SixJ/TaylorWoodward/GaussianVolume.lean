import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.OrthantGaussian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The Gaussian volume of a cone and its derivative

`√(det G) / 2` times the mass of the orthant is differentiated along lines of positive definite
matrices: only the masses of the faces of codimension two enter.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {n : ℕ} {G Δ : Matrix (Fin n) (Fin n) ℝ}

/-- Half of `√(det G)` times the mass of the orthant. -/
def gaussVolume (G : Matrix (Fin n) (Fin n) ℝ) : ℝ := √G.det / 2 * orthantMass G

theorem differentiableAt_det {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun u => A u i j) s) :
    DifferentiableAt ℝ (fun u => (A u).det) s := by
  simp only [det_apply']
  fun_prop

/-- The derivative of the determinant along a line. -/
theorem hasDerivAt_det_line (hG : G.PosDef) (Δ : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun u : ℝ => (G + u • Δ).det) (G.det * (G⁻¹ * Δ).trace) 0 := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ u : ℝ,
      (1 + u • (G⁻¹ * Δ)).det = 1 + (G⁻¹ * Δ).trace * u + p.eval u * u ^ 2 :=
    ⟨_, fun u => det_one_add_smul u _⟩
  have e : ∀ u : ℝ,
      (G + u • Δ).det = G.det * (1 + (G⁻¹ * Δ).trace * u + p.eval u * u ^ 2) := fun u => by
    rw [← hp, ← det_mul, Matrix.mul_add, mul_one, mul_smul_comm, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, one_mul]
  simp only [e]
  have h1 : HasDerivAt (fun u => 1 + (G⁻¹ * Δ).trace * u + p.eval u * u ^ 2) (G⁻¹ * Δ).trace 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (G⁻¹ * Δ).trace).const_add 1).fun_add
      ((p.differentiableAt (x := (0 : ℝ))).hasDerivAt.fun_mul (hasDerivAt_pow 2 (0 : ℝ)))
  exact h1.const_mul _

/-- The entries of the inverse along a line are differentiable, with derivative `- H Δ H`. -/
theorem hasDerivAt_inv_line (hG : G.PosDef) (Δ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => (G + u • Δ)⁻¹ i j) (-(G⁻¹ * Δ * G⁻¹) i j) 0 := by
  have hent : ∀ (a b : Fin n), DifferentiableAt ℝ (fun u : ℝ => (G + u • Δ) a b) 0 := fun a b => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hdet : DifferentiableAt ℝ (fun u : ℝ => (G + u • Δ).det) 0 := differentiableAt_det hent
  have hne : (G + (0 : ℝ) • Δ).det ≠ 0 := by simpa using hG.det_pos.ne'
  have hd : ∀ a b, DifferentiableAt ℝ (fun u : ℝ => (G + u • Δ)⁻¹ a b) 0 := fun a b => by
    have hadj : DifferentiableAt ℝ (fun u : ℝ => (G + u • Δ).adjugate a b) 0 := by
      simp only [adjugate_apply]
      refine differentiableAt_det fun c d => ?_
      simp only [updateRow_apply]
      split_ifs with h
      · exact differentiableAt_const _
      · exact hent c d
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (hdet.inv hne).mul hadj
  set D : Matrix (Fin n) (Fin n) ℝ := fun a b => deriv (fun u : ℝ => (G + u • Δ)⁻¹ a b) 0
  have key : Δ * G⁻¹ + G * D = 0 := by
    ext a c
    have h1 : HasDerivAt (fun u : ℝ => ∑ b, (G a b + u * Δ a b) * (G + u • Δ)⁻¹ b c)
        (∑ b, (Δ a b * G⁻¹ b c + G a b * D b c)) 0 := by
      refine (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
        (((hasDerivAt_id (0 : ℝ)).mul_const (Δ a b)).const_add (G a b)).fun_mul
          (hd b c).hasDerivAt).congr_deriv ?_
      simp [D]
    have h2 : (fun u : ℝ => ∑ b, (G a b + u * Δ a b) * (G + u • Δ)⁻¹ b c) =ᶠ[𝓝 0]
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a c := by
      filter_upwards [hdet.continuousAt.eventually_ne hne] with u hu
      rw [← mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu), Matrix.mul_apply]
      simp
    have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h2)
    rw [Finset.sum_add_distrib] at h3
    simpa [Matrix.mul_apply] using h3
  have hD : D = -(G⁻¹ * Δ * G⁻¹) := by
    have := congrArg (G⁻¹ * ·) key
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 hG.det_pos.ne'), one_mul, Matrix.mul_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  exact (hd i j).hasDerivAt.congr_deriv (by rw [← Matrix.neg_apply, ← hD])

variable {H : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}

/-- The first moments of a face through the masses of its faces. -/
theorem faceMoment_eq {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hM : M.PosDef)
    (i b : Fin (n + 2)) :
    (i.insertNth 0 (orthantMoment (faceMatrix M i)) : Fin (n + 2) → ℝ) b =
      ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
        (M⁻¹ b (i.succAbove k) - M⁻¹ b i * M⁻¹ i (i.succAbove k) / M⁻¹ i i) := by
  set y : Fin (n + 2) → ℝ := i.insertNth 0 (orthantMoment (faceMatrix M i))
  set t := (M *ᵥ y) i
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  have hz : ∀ k, (M *ᵥ y) (i.succAbove k) = orthantMass (faceMatrix (faceMatrix M i) k) := fun k => by
    rw [← sum_mul_orthantMoment (faceMatrix_posDef hM i) k]
    simp [y, mulVec, dotProduct, faceMatrix, Fin.sum_univ_succAbove _ i]
  have hy : ∀ c, y c = M⁻¹ c i * t +
      ∑ k, M⁻¹ c (i.succAbove k) * orthantMass (faceMatrix (faceMatrix M i) k) := fun c => by
    have e : y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    conv_lhs => rw [e]
    rw [show (M⁻¹ *ᵥ (M *ᵥ y)) c = ∑ k, M⁻¹ c k * (M *ᵥ y) k from rfl,
      Fin.sum_univ_succAbove _ i]
    simp [hz, t]
  have hii : 0 < M⁻¹ i i := hM.inv.diag_pos
  have h0 := hy i
  simp only [y, Fin.insertNth_apply_same] at h0
  have ht : t = -(∑ k, M⁻¹ i (i.succAbove k) * orthantMass (faceMatrix (faceMatrix M i) k)) / M⁻¹ i i := by
    rw [eq_div_iff hii.ne']
    linarith
  rw [hy b, ht]
  simp only [mul_sub, Finset.sum_sub_distrib, neg_div, mul_neg, Finset.sum_div, Finset.mul_sum]
  rw [neg_add_eq_sub]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

/-- **The derivative of the Gaussian volume.** -/
theorem hasDerivAt_gaussVolume {M Δ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hM : M.PosDef)
    (hΔ : Δ.IsHermitian) :
    HasDerivAt (fun u : ℝ => gaussVolume (M + u • Δ))
      (√M.det / 4 * ∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
        (-(M⁻¹ * Δ * M⁻¹) i (i.succAbove k) -
          -(M⁻¹ * Δ * M⁻¹) i i * M⁻¹ i (i.succAbove k) / M⁻¹ i i)) 0 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  have hsymm : ∀ a b, M⁻¹ a b = M⁻¹ b a := fun a b => by simpa using hM.inv.isHermitian.apply b a
  have hΔs : ∀ a b, Δ a b = Δ b a := fun a b => by simpa using hΔ.apply b a
  set S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun a b => orthantMoment₂ M a b
  set B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun i j => (if i = j then orthantMass M else 0) +
    (i.insertNth 0 (orthantMoment (faceMatrix M i)) : Fin (n + 2) → ℝ) j
  have hMS : M * S = B := by
    ext i j
    rw [Matrix.mul_apply]
    exact sum_mul_orthantMoment₂ hM i j
  have hS : S = M⁻¹ * B := by rw [← hMS, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mul]
  have hC : ∀ i k, (M⁻¹ * Δ * M⁻¹) i k = ∑ a, ∑ b, Δ a b * M⁻¹ i a * M⁻¹ b k := fun i k => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hsum : ∑ a, ∑ b, Δ a b * orthantMoment₂ M a b = orthantMass M * (M⁻¹ * Δ).trace +
      ∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
        ((M⁻¹ * Δ * M⁻¹) i (i.succAbove k) -
          (M⁻¹ * Δ * M⁻¹) i i * M⁻¹ i (i.succAbove k) / M⁻¹ i i) := by
    calc ∑ a, ∑ b, Δ a b * orthantMoment₂ M a b
        = ∑ a, ∑ b, ∑ i, Δ a b * (M⁻¹ a i * B i b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [show orthantMoment₂ M a b = (M⁻¹ * B) a b by rw [← hS], Matrix.mul_apply,
            Finset.mul_sum]
      _ = ∑ i, ∑ a, ∑ b, Δ a b * (M⁻¹ a i * B i b) := by
          rw [Finset.sum_comm_cycle]
      _ = _ := by
          simp only [B, faceMoment_eq hM, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace,
              Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
              rw [hsymm i a]; ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hC, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, mul_sub,
              Finset.sum_sub_distrib]
            congr 1
            all_goals
              rw [Finset.sum_comm_cycle]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by rw [hsymm i a]; ring
  have hm : HasDerivAt (fun u : ℝ => orthantMass (M + u • Δ))
      (-(∑ a, ∑ b, Δ a b * orthantMoment₂ M a b) / 2) 0 := hasDerivAt_orthantMass hM
  rw [hsum] at hm
  unfold gaussVolume
  refine (((hasDerivAt_det_line hM Δ).sqrt (by simpa using hM.det_pos.ne')).div_const 2 |>.mul hm
    ).congr_deriv ?_
  have hr : √M.det ≠ 0 := (Real.sqrt_pos.2 hM.det_pos).ne'
  have hsq : √M.det ^ 2 = M.det := Real.sq_sqrt hM.det_pos.le
  rw [show (∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
      (-(M⁻¹ * Δ * M⁻¹) i (i.succAbove k) -
        -(M⁻¹ * Δ * M⁻¹) i i * M⁻¹ i (i.succAbove k) / M⁻¹ i i)) =
      -∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
        ((M⁻¹ * Δ * M⁻¹) i (i.succAbove k) -
          (M⁻¹ * Δ * M⁻¹) i i * M⁻¹ i (i.succAbove k) / M⁻¹ i i) by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring]
  generalize (∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
    ((M⁻¹ * Δ * M⁻¹) i (i.succAbove k) -
      (M⁻¹ * Δ * M⁻¹) i i * M⁻¹ i (i.succAbove k) / M⁻¹ i i)) = T
  simp only [zero_smul, add_zero]
  field_simp
  rw [hsq]
  ring

end QuantumGroup.SixJAsymptotic
