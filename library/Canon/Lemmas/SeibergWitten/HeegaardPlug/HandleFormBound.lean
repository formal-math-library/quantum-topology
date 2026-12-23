/-
One-forms in the handles that are small compared with the growth of a function.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierGrowth

/-!
# Small one-forms in the handles

In the handles of an aligned field the one-form differs from an exact form by a small one. We bound
this difference by the growth along the field of a function that decreases along the field of the
given handle.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_form_le_handle`
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {f : M → ℝ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A small one-form in the handles** is bounded by the growth of a function along the field. -/
theorem AlignedField.exists_form_le_handle (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {j : Fin g ⊕ Fin g} {k : ℝ} (hk : 0 < k)
    {G e : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G) {c C r : ℝ} (hc : 0 < c) (hr : r < B)
    (hGc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      c * p 2 ^ 2 ≤ -fderiv ℝ G p (H.vector (H.field p) p))
    (heC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      |H.form p (fun _ => H.vector (H.field p) p) - fderiv ℝ e p (H.vector (H.field p) p)| ≤
          C * p 2 ^ 2 ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
        |H.form p (fun _ => v) - fderiv ℝ e p v| ≤ C * |p 2| * ‖v‖)
    (hfG : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B,
      f (N.handle j p) = -zeroSign j * (k * G p))
    (hα : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ v : EuclideanSpace ℝ (Fin 3),
      α (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v) =
        zeroSign j * μ ^ 2 * (H.form p (fun _ => v) - fderiv ℝ e p v)) :
    ∃ C', ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, let x := N.handle j p
      |α x fun _ => N.vector (N.field x) x| ≤ C' * (N.gradient f x ⬝ᵥ N.field x) ∧
        ∀ i, (α x fun _ => N.frame i x) ^ 2 ≤ C' * (N.gradient f x ⬝ᵥ N.field x) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h0 (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
      (H.frame i p : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_vectorSpace_iff_contDiff.1
      (contMDiff_totalSpace_of_isLocalFrameOn H.isFrame i)).continuous
  choose Q hQ using fun i => (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    r).exists_bound_of_continuousOn (h0 i).continuousOn
  set Q' : ℝ := ∑ i, |Q i|
  refine ⟨μ / (k * c) * (μ * |C| + (μ * |C| * Q') ^ 2), fun p hp => ?_⟩
  intro x
  have hpB : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B := closedBall_subset_ball hr hp
  have h1 : N.gradient f x = (-zeroSign j * k / μ) • H.gradient G p :=
    (N.isScaled j).gradient_eq hμ.ne' (hf.mdifferentiable (by simp) _) hpB
      (hG.differentiable (by simp) p) (mem_of_superset (isOpen_ball.mem_nhds hpB) fun q hq =>
        (hfG q hq).trans (by ring))
  have h2 : N.field x = zeroSign j • H.field p := (N.isScaled j).field_apply p hpB
  have h3 : H.gradient G p ⬝ᵥ H.field p = fderiv ℝ G p (H.vector (H.field p) p) := by
    rw [← ExactField.dirDeriv_eq_dotProduct, ExactField.dirDeriv, mfderiv_eq_fderiv]
    rfl
  have h4 : N.gradient f x ⬝ᵥ N.field x = k / μ * -fderiv ℝ G p (H.vector (H.field p) p) := by
    rw [h1, h2, ← h3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -k / μ * (H.gradient G p ⬝ᵥ H.field p) * hσ
  have h5 : p 2 ^ 2 ≤ μ / (k * c) * (N.gradient f x ⬝ᵥ N.field x) := by
    rw [h4]
    calc p 2 ^ 2 = μ / (k * c) * (k / μ * (c * p 2 ^ 2)) := by field_simp
      _ ≤ _ := by
        have := hGc p hp
        gcongr
  have h6 (v : Fin 3 → ℝ) : (α x fun _ => N.vector v x) = zeroSign j * μ *
      (H.form p (fun _ => H.vector v p) - fderiv ℝ e p (H.vector v p)) := by
    have h7 : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p (H.vector v p) = μ • N.vector v x := by
      refine (map_sum _ _ _).trans ?_
      rw [ExactField.vector, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, ← (N.isScaled j).mfderiv_frame p hpB i]
      exact map_smul _ _ _
    have h8 := hα p hpB (H.vector v p)
    rw [h7] at h8
    have h9 : (α x fun _ => μ • N.vector v x) = μ * α x fun _ => N.vector v x :=
      map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (0 : Fin 1)).symm (α x)) _ _
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [← h9]
    refine h8.trans ?_
    ring
  have h7 : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  have h8 : 0 ≤ p 2 ^ 2 := sq_nonneg _
  obtain ⟨h9, h10⟩ := heC p hp
  constructor
  · have h11 : N.vector (N.field x) x = zeroSign j • N.vector (H.field p) x := by
      rw [h2, ExactField.vector, ExactField.vector, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    have h12 : (α x fun _ => zeroSign j • N.vector (H.field p) x) =
        zeroSign j * α x fun _ => N.vector (H.field p) x :=
      map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
        (0 : Fin 1)).symm (α x)) _ _
    rw [h11, h12, h6, abs_mul, abs_mul, abs_mul, h7, abs_of_pos hμ, one_mul, one_mul]
    calc _ ≤ μ * (|C| * p 2 ^ 2) := by
          gcongr
          exact h9.trans (by gcongr; exact le_abs_self C)
      _ ≤ (μ * |C| + (μ * |C| * Q') ^ 2) * p 2 ^ 2 := by nlinarith [sq_nonneg (μ * |C| * Q')]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq (by ring)
  · intro i
    have h11 : N.vector (Pi.single i 1) x = N.frame i x := by
      simp [ExactField.vector, Pi.single_apply]
    have h12 : H.vector (Pi.single i 1) p = H.frame i p := by
      simp [ExactField.vector, Pi.single_apply]
    have h13 : ‖(show EuclideanSpace ℝ (Fin 3) from H.frame i p)‖ ≤ Q' := (hQ i p hp).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Q i|)
        (fun i _ => abs_nonneg (Q i)) (Finset.mem_univ i)))
    have h14 : |α x fun _ => N.frame i x| ≤ μ * |C| * Q' * |p 2| := by
      rw [← h11, h6, abs_mul, abs_mul, h7, abs_of_pos hμ, one_mul, h12]
      calc _ ≤ μ * (|C| * |p 2| * Q') := by
            refine mul_le_mul_of_nonneg_left ((h10 (H.frame i p)).trans ?_) hμ.le
            exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)) h13
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ (μ * |C| * Q' * |p 2|) ^ 2 := sq_le_sq' (neg_le_of_abs_le h14) (le_of_abs_le h14)
      _ ≤ (μ * |C| + (μ * |C| * Q') ^ 2) * p 2 ^ 2 := by
        rw [mul_pow, sq_abs]
        gcongr
        exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq (by ring)

end SeibergWitten.HeegaardPlug
