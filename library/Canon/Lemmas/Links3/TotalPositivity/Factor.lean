/-
The factorisation of totally positive matrices.
-/
import Canon.Lemmas.Links3.TotalPositivity.Product

/-!
# The factorisation of totally positive matrices

A square matrix is totally positive exactly when it is the product of a lower unitriangular, a
diagonal and an upper unitriangular matrix that are totally positive.

* `Published3.TotalPositivity.isTotallyPositiveUpperTriangular_of_initial`: a triangular matrix is
  totally positive when its minors on the first rows are positive.
* `Published3.TotalPositivity.isTotallyPositive_iff_exists_factors`: the factorisation.
-/

open Matrix GarsideBaxter.HigherTeichmuller

namespace Published3.TotalPositivity

variable {m : ℕ}

/-- The `i`-th of finitely many increasing numbers is at least `i`. -/
theorem castLE_le_of_strictMono {k : ℕ} (hk : k ≤ m) {r : Fin k → Fin m} (hr : StrictMono r)
    (i : Fin k) : Fin.castLE hk i ≤ r i := by
  have h : ∀ n (hn : n < k), n ≤ (r ⟨n, hn⟩ : ℕ) := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r ⟨n, by omega⟩ < r ⟨n + 1, hn⟩ := hr (Fin.lt_def.2 (Nat.lt_succ_self n))
      have h2 := ih (by omega)
      rw [Fin.lt_def] at h1
      omega
  exact Fin.le_def.2 (h i i.isLt)

/-- An upper triangular matrix whose minors on the first rows are positive is totally positive. -/
theorem isTotallyPositiveUpperTriangular_of_initial {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsUpperTriangular) (h : ∀ (k : ℕ) (hk : k ≤ m) (c : Fin k → Fin m), StrictMono c →
      0 < (A.submatrix (Fin.castLE hk) c).det) : A.IsTotallyPositiveUpperTriangular := by
  have hrev : ∀ {k : ℕ} {f : Fin k → Fin m}, StrictMono f → StrictMono (Fin.rev ∘ f ∘ Fin.rev) :=
    fun hf i j hij => Fin.rev_lt_rev.2 (hf (Fin.rev_lt_rev.2 hij))
  have hB : ((A.submatrix Fin.rev Fin.rev)ᵀ).IsTotallyPositiveUpperTriangular := by
    refine isTotallyPositiveUpperTriangular_of_final
      (fun i j hij => hA (Fin.rev_lt_rev.2 hij)) fun k t ht r hr => ?_
    rw [windowMinor, det_submatrix_antiTranspose]
    have e : Fin.rev ∘ window k t ht.le ∘ Fin.rev = Fin.castLE (by omega : k ≤ m) := by
      funext i
      refine Fin.ext ?_
      simp only [Function.comp_apply, window, Fin.val_rev, Fin.val_castLE]
      omega
    rw [e]
    exact h k _ _ (hrev hr)
  refine isTotallyPositiveUpperTriangular_of_minor_pos hA fun k r c hr hc hrc => ?_
  have h1 := GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_pos hB (hrev hc) (hrev hr)
    fun i => Fin.rev_le_rev.2 (hrc _)
  rw [det_submatrix_antiTranspose] at h1
  have e : ∀ f : Fin k → Fin m, Fin.rev ∘ (Fin.rev ∘ f ∘ Fin.rev) ∘ Fin.rev = f := fun f => by
    funext i
    simp only [Function.comp_apply, Fin.rev_rev]
  rwa [e, e] at h1

/-- **The factorisation of totally positive matrices.** -/
theorem isTotallyPositive_iff_exists_factors {A : Matrix (Fin m) (Fin m) ℝ} :
    A.IsTotallyPositive ↔ ∃ (u v : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ),
      (∀ i, u i i = 1) ∧ u.IsTotallyPositiveUpperTriangular ∧ (∀ i, v i i = 1) ∧
      v.IsTotallyPositiveUpperTriangular ∧ (∀ i, 0 < d i) ∧ A = uᵀ * diagonal d * v := by
  constructor
  · intro hA
    have hcast : ∀ {k : ℕ} (hk : k ≤ m), StrictMono (Fin.castLE hk) := Fin.strictMono_castLE
    obtain ⟨L, U, hL, hL₁, hU, -, rfl⟩ := exists_lower_mul_upper (Q := A)
      fun n hn => (hA n _ _ (hcast hn) (hcast hn)).ne'
    have hLT : (Lᵀ).IsUpperTriangular := fun i j hij => hL hij
    -- the minors on the first columns and on the first rows
    have hcol : ∀ {k : ℕ} (hk : k ≤ m) (r : Fin k → Fin m),
        ((L * U).submatrix r (Fin.castLE hk)).det =
          (L.submatrix r (Fin.castLE hk)).det * ∏ i, U (Fin.castLE hk i) (Fin.castLE hk i) := by
      intro k hk r
      rw [submatrix_castLE_mul_upper _ hU, det_mul, det_of_isUpperTriangular
        (M := U.submatrix (Fin.castLE hk) (Fin.castLE hk)) fun a b hab => hU hab]
      rfl
    have hrow : ∀ {k : ℕ} (hk : k ≤ m) (c : Fin k → Fin m),
        ((L * U).submatrix (Fin.castLE hk) c).det = (U.submatrix (Fin.castLE hk) c).det := by
      intro k hk c
      rw [← det_transpose, transpose_submatrix, transpose_mul, submatrix_castLE_mul_upper _ hLT,
        det_mul, det_of_isUpperTriangular (M := (Lᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk))
          fun a b hab => hLT hab, ← transpose_submatrix, det_transpose]
      exact (congrArg _ (Finset.prod_eq_one fun i _ => hL₁ _)).trans (mul_one _)
    have hprod : ∀ {k : ℕ} (hk : k ≤ m), 0 < ∏ i, U (Fin.castLE hk i) (Fin.castLE hk i) := by
      intro k hk
      have h := hA k _ _ (hcast hk) (hcast hk)
      rwa [hrow, det_of_isUpperTriangular (M := U.submatrix (Fin.castLE hk) (Fin.castLE hk))
        fun a b hab => hU hab] at h
    have hd : ∀ i, 0 < U i i := fun i => by
      have h1 := hprod (k := i) i.isLt.le
      have h2 := hprod (k := i + 1) i.isLt
      rw [Fin.prod_univ_castSucc] at h2
      exact pos_of_mul_pos_right h2 h1.le
    refine ⟨Lᵀ, diagonal (fun i => (U i i)⁻¹) * U, fun i => U i i, hL₁,
      isTotallyPositiveUpperTriangular_of_initial hLT fun k hk c hc => ?_, fun i => ?_,
      isTotallyPositiveUpperTriangular_of_initial ((blockTriangular_diagonal _).mul hU)
        fun k hk c hc => ?_, hd, ?_⟩
    · have h := hA k c _ hc (hcast hk)
      rw [hcol] at h
      rw [← transpose_submatrix, det_transpose]
      exact pos_of_mul_pos_left h (hprod hk).le
    · rw [diagonal_mul, inv_mul_cancel₀ (hd i).ne']
    · have e : (diagonal (fun i => (U i i)⁻¹) * U).submatrix (Fin.castLE hk) c =
          diagonal (fun i => (U (Fin.castLE hk i) (Fin.castLE hk i))⁻¹) *
            U.submatrix (Fin.castLE hk) c := by
        ext i j
        simp
      rw [e, det_mul, det_diagonal, ← hrow]
      exact mul_pos (Finset.prod_pos fun i _ => inv_pos.2 (hd _)) (hA k _ c (hcast hk) hc)
    · have e : diagonal (fun i => U i i) * (diagonal (fun i => (U i i)⁻¹) * U) = U := by
        ext i j
        rw [diagonal_mul, diagonal_mul, mul_inv_cancel_left₀ (hd i).ne']
      rw [transpose_transpose, Matrix.mul_assoc, e]
  · rintro ⟨u, v, d, -, hu, -, hv, hd, rfl⟩ k r c hr hc
    have hk : k ≤ m := by simpa using Fintype.card_le_of_injective r hr.injective
    have hD : ∀ s : Fin k → Fin m, ((diagonal d * v).submatrix s c).det =
        (∏ i, d (s i)) * (v.submatrix s c).det := fun s => by
      have e : (diagonal d * v).submatrix s c = diagonal (fun i => d (s i)) * v.submatrix s c := by
        ext i j
        simp
      rw [e, det_mul, det_diagonal]
    have hT : ∀ s : Fin k → Fin m, ((uᵀ).submatrix r s).det = (u.submatrix s r).det := fun s => by
      rw [← det_transpose]
      rfl
    rw [Matrix.mul_assoc, GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding]
    simp only [hD, hT]
    have hdp : ∀ s : Fin k → Fin m, 0 < ∏ i, d (s i) := fun s => Finset.prod_pos fun i _ => hd _
    refine Finset.sum_pos' (fun s _ => mul_nonneg
      (GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_nonneg hu s.strictMono hr)
      (mul_nonneg (hdp _).le
        (GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_nonneg hv s.strictMono hc)))
      ⟨Fin.castLEOrderEmb hk, Finset.mem_univ _, mul_pos
        (GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_pos hu
          (Fin.castLEOrderEmb hk).strictMono hr fun i => castLE_le_of_strictMono hk hr i)
        (mul_pos (hdp _) (GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_pos hv
          (Fin.castLEOrderEmb hk).strictMono hc fun i => castLE_le_of_strictMono hk hc i))⟩

end Published3.TotalPositivity
