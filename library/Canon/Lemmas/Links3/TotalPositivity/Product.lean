/-
Products with totally positive matrices.
-/
import Canon.Lemmas.Links3.TotalPositivity.Frame
import Canon.Lemmas.Links3.TotalPositivity.Gauss

/-!
# Products with totally positive matrices

* `Published3.TotalPositivity.isTotallyPositive_matrix_mul`: the product of two totally positive
  matrices is totally positive.
* `Published3.TotalPositivity.frameMinor_mul_pos`: a totally positive matrix makes the nonnegative
  minors of a frame positive.
* `Published3.TotalPositivity.gaussGL`: the Gaussian kernel in `GL_m(ℝ)`.
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller Filter Topology

namespace Published3.TotalPositivity

variable {m : ℕ}

/-- The product of two totally positive matrices is totally positive. -/
theorem isTotallyPositive_matrix_mul {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsTotallyPositive)
    (hB : B.IsTotallyPositive) : (A * B).IsTotallyPositive := fun k r c hr hc => by
  rw [GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding]
  exact Finset.sum_pos (fun s _ => mul_pos (hA k r s hr s.strictMono) (hB k s c s.strictMono hc))
    ⟨OrderEmbedding.ofStrictMono r hr, Finset.mem_univ _⟩

/-- Some minor of an invertible matrix on the first `k` columns does not vanish. -/
theorem exists_frameMinor_ne_zero (x : GL (Fin m) ℝ) {k : ℕ} (hk : k ≤ m) :
    ∃ s : Fin k ↪o Fin m, frameMinor (x : Matrix (Fin m) (Fin m) ℝ) hk s ≠ 0 := by
  by_contra! h
  have h1 := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding
    ((x⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin m) ℝ)
    (Fin.castLE hk) (Fin.castLE hk)
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, submatrix_one _ (Fin.castLE_injective hk),
    det_one] at h1
  exact one_ne_zero (h1.trans (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (h s)))

/-- A totally positive matrix carries a frame with nonnegative minors on the first columns to one
with positive minors there. -/
theorem frameMinor_mul_pos {A x : GL (Fin m) ℝ}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive) {k : ℕ} (hk : k ≤ m)
    (hx : ∀ r : Fin k → Fin m, StrictMono r →
      0 ≤ frameMinor (x : Matrix (Fin m) (Fin m) ℝ) hk r) {r : Fin k → Fin m} (hr : StrictMono r) :
    0 < frameMinor ((A * x : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk r := by
  rw [frameMinor, Units.val_mul, GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding]
  obtain ⟨s, hs⟩ := exists_frameMinor_ne_zero x hk
  exact Finset.sum_pos' (fun t _ => mul_nonneg (hA k r t hr t.strictMono).le (hx t t.strictMono))
    ⟨s, Finset.mem_univ _, mul_pos (hA k r s hr s.strictMono)
      (lt_of_le_of_ne (hx s s.strictMono) hs.symm)⟩

/-- A two by two matrix is totally positive when its entries and its determinant are positive. -/
theorem isTotallyPositive_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.IsTotallyPositive ↔ (∀ i j, 0 < A i j) ∧ 0 < A.det := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, ?_⟩
    · have h1 := h 1 (fun _ => i) (fun _ => j) (Subsingleton.strictMono _)
        (Subsingleton.strictMono _)
      rwa [det_fin_one] at h1
    · have h2 := h 2 id id strictMono_id strictMono_id
      rwa [submatrix_id_id] at h2
  · rintro ⟨h1, h2⟩ k r c hr hc
    have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective r hr.injective
    interval_cases k
    · simp
    · rw [det_fin_one]
      exact h1 _ _
    · have hid : ∀ {f : Fin 2 → Fin 2}, StrictMono f → f = id := fun {f} hf => by
        have h3 : f 0 < f 1 := hf (by decide)
        funext i
        fin_cases i
        · change f 0 = 0
          omega
        · change f 1 = 1
          omega
      rwa [hid hr, hid hc, submatrix_id_id]

/-- The minors of the identity with increasing rows and columns are not negative. -/
theorem minor_one_nonneg {k : ℕ} {r c : Fin k → Fin m} (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det := by
  have h : Continuous fun A : Matrix (Fin m) (Fin m) ℝ => (A.submatrix r c).det :=
    (continuous_id.matrix_submatrix _ _).matrix_det
  exact ge_of_tendsto ((h.tendsto 1).comp (tendsto_gauss m)) ((eventually_gt_atTop 0).mono
    fun s hs => (isTotallyPositive_gauss hs k r c hr hc).le)

/-- The Gaussian kernel as an element of `GL_m(ℝ)`. -/
noncomputable def gaussGL (m : ℕ) (s : ℝ) : GL (Fin m) ℝ :=
  if h : (gauss m s).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

/-- For `s > 0` the element is the Gaussian kernel. -/
theorem coe_gaussGL {s : ℝ} (hs : 0 < s) :
    (gaussGL m s : Matrix (Fin m) (Fin m) ℝ) = gauss m s := by
  have h : (gauss m s).det ≠ 0 := by
    have := isTotallyPositive_gauss (m := m) hs m id id strictMono_id strictMono_id
    rw [submatrix_id_id] at this
    exact this.ne'
  rw [gaussGL, dif_pos h]
  rfl

/-- The Gaussian kernel tends to the neutral element of `GL_m(ℝ)`. -/
theorem tendsto_gaussGL (m : ℕ) : Tendsto (gaussGL m) atTop (𝓝 1) := by
  rw [isInducing_coe.tendsto_nhds_iff]
  exact (tendsto_gauss m).congr' ((eventually_gt_atTop 0).mono fun s hs => (coe_gaussGL hs).symm)

end Published3.TotalPositivity
