/-
Frames of a flag and the signs of their minors.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentMinors

/-!
# The minors of the frames of a flag

Two frames of a flag have the same minors on the first `k` columns up to a factor that depends on
`k` only, and all these factors can be given any sign.  A flag has a frame for which all these
minors are positive exactly when it is `u E⁻` for a totally positive unitriangular matrix `u`.

* `Published3.TotalPositivity.frameMinor`: a minor on the first columns.
* `Published3.TotalPositivity.exists_frameMinor_eq_mul`: the change of the frame.
* `Published3.TotalPositivity.exists_frame_sign`: the choice of the signs.
* `Published3.TotalPositivity.exists_frame_pos_iff`: the flags with positive minors.
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller

namespace Published3.TotalPositivity

variable {m : ℕ}

/-- The minor of a matrix with the rows of `r` and the first `k` columns. -/
noncomputable def frameMinor (A : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} (hk : k ≤ m)
    (r : Fin k → Fin m) :
    ℝ :=
  (A.submatrix r (Fin.castLE hk)).det

/-- The minors of the frames `x` and `y` of one flag differ by factors that depend only on the
number of columns. -/
theorem exists_frameMinor_eq_mul {x y : GL (Fin m) ℝ} (h : (x : RealFlag m) = y) {k : ℕ}
    (hk : k ≤ m) : ∃ t : ℝ, t ≠ 0 ∧ ∀ r : Fin k → Fin m,
      frameMinor (y : Matrix (Fin m) (Fin m) ℝ) hk r = frameMinor x hk r * t := by
  rw [QuotientGroup.eq] at h
  set c := x⁻¹ * y
  have hc : y = x * c := (mul_inv_cancel_left _ _).symm
  have hcu : (c : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular := h
  have hdet := ((isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero
  rw [det_of_isUpperTriangular hcu, Finset.prod_ne_zero_iff] at hdet
  refine ⟨((c : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det, ?_,
    fun r => ?_⟩
  · rw [det_of_isUpperTriangular (M := ((c : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk)
      (Fin.castLE hk))) fun a b hab => hcu hab, Finset.prod_ne_zero_iff]
    exact fun i _ => hdet _ (Finset.mem_univ _)
  · rw [hc, frameMinor, Units.val_mul, submatrix_castLE_mul_upper _ hcu, det_mul]
    rfl

/-- The minors on the first `k` columns can be multiplied by any numbers `s k ≠ 0`, `s 0 = 1`, by
changing the frame. -/
theorem exists_frame_sign (x : GL (Fin m) ℝ) (s : ℕ → ℝ) (hs : ∀ k, s k ≠ 0) (h0 : s 0 = 1) :
    ∃ y : GL (Fin m) ℝ, (y : RealFlag m) = x ∧ ∀ (k : ℕ) (hk : k ≤ m) (r : Fin k → Fin m),
      frameMinor (y : Matrix (Fin m) (Fin m) ℝ) hk r = frameMinor x hk r * s k := by
  let D : Matrix (Fin m) (Fin m) ℝ := diagonal fun j => s (j + 1) / s j
  have hD : D.det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun j _ => div_ne_zero (hs _) (hs _)
  have hDu : D.IsUpperTriangular := blockTriangular_diagonal _
  refine ⟨x * GeneralLinearGroup.mkOfDetNeZero D hD, ?_, fun k hk r => ?_⟩
  · rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
    exact hDu
  · rw [frameMinor, Units.val_mul, show ((GeneralLinearGroup.mkOfDetNeZero D hD : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) = D from rfl, submatrix_castLE_mul_upper _ hDu, det_mul,
      submatrix_diagonal _ _ (Fin.castLE_injective hk), det_diagonal]
    refine congrArg (frameMinor _ hk r * ·) ?_
    have h : ∏ j ∈ Finset.range k, s (j + 1) / s j = s k := by
      clear hk r
      induction k with
      | zero => rw [Finset.prod_range_zero, h0]
      | succ k ih => rw [Finset.prod_range_succ, ih, mul_div_cancel₀ _ (hs k)]
    exact (Fin.prod_univ_eq_prod_range (fun j => s (j + 1) / s j) k).trans h

/-- Reversing the columns of a minor multiplies it by a sign. -/
theorem det_submatrix_rev (A : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} (r c : Fin k → Fin m) :
    (A.submatrix r (c ∘ Fin.rev)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ) * (A.submatrix r c).det :=
  det_permute' Fin.revPerm (A.submatrix r c)

/-- The minors of `u` on the last columns are, up to a sign, those of the frame of `u E⁻` on the
first ones. -/
theorem windowMinor_eq_frameMinor (u : GL (Fin m) ℝ) {k t : ℕ} (ht : t + k = m)
    (r : Fin k → Fin m) : windowMinor (u : Matrix (Fin m) (Fin m) ℝ) r t ht.le =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ) *
        frameMinor ((u * revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) (by omega) r := by
  have h : (fun j : Fin k => Fin.rev (Fin.castLE (by omega : k ≤ m) (Fin.rev j))) =
      window k t ht.le := by
    funext j
    refine Fin.ext ?_
    simp only [window, Fin.val_rev, Fin.val_castLE]
    omega
  rw [frameMinor, ← det_submatrix_rev, windowMinor, ← h, Units.val_mul, mul_coe_revFrame]
  rfl

/-- A flag has a frame with positive minors on its first columns exactly when it is the translate of
the opposite flag by a totally positive unitriangular matrix. -/
theorem exists_frame_pos_iff (F : RealFlag m) :
    (∃ A : GL (Fin m) ℝ, (A : RealFlag m) = F ∧
      ∀ (k : ℕ) (hk : k ≤ m) (r : Fin k → Fin m), StrictMono r →
        0 < frameMinor (A : Matrix (Fin m) (Fin m) ℝ) hk r) ↔
      ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ F = u • minusFlag m := by
  have hsign : ∀ k, (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ)) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ) = 1 := fun k => by
    exact_mod_cast Int.units_coe_mul_self _
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨u, hu, hu₁, hxu⟩ := exists_eq_smul_minusFlag (x := x) fun n hn => by
      have h := (hx n hn (fun i => Fin.rev (Fin.castLE hn (Fin.rev i))) fun i j hij =>
        Fin.rev_lt_rev.2 (show Fin.castLE hn j.rev < Fin.castLE hn i.rev from
          Fin.rev_lt_rev.2 hij)).ne'
      have h1 : leadingMinor ((x : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) n hn =
          (((x : Matrix (Fin m) (Fin m) ℝ).submatrix (fun i => Fin.rev (Fin.castLE hn (Fin.rev i)))
            (Fin.castLE hn)).submatrix (Fin.revPerm : Equiv.Perm (Fin n)) id).det := by
        rw [leadingMinor, submatrix_submatrix, submatrix_submatrix]
        refine congrArg (fun f => ((x : Matrix (Fin m) (Fin m) ℝ).submatrix f _).det)
          (funext fun i => ?_)
        rw [Function.comp_apply, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev]
      rw [h1, det_permute]
      exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign _).ne_zero) h
    refine ⟨u, ⟨hu₁, isTotallyPositiveUpperTriangular_of_final hu fun k t ht r hr => ?_⟩, hxu⟩
    rw [minusFlag_eq, smul_mk] at hxu
    obtain ⟨c, -, hc⟩ := exists_frameMinor_eq_mul hxu (k := k) (by omega)
    have hw : windowMinor (u : Matrix (Fin m) (Fin m) ℝ) (window k t ht.le) t ht.le = 1 := by
      rw [windowMinor, det_of_isUpperTriangular (M := (u : Matrix (Fin m) (Fin m) ℝ).submatrix
        (window k t ht.le) (window k t ht.le)) fun a b hab => hu (strictMono_window _ hab)]
      exact Finset.prod_eq_one fun i _ => hu₁ _
    rw [windowMinor_eq_frameMinor u ht, hc] at hw ⊢
    have h1 := hx k (by omega) _ (strictMono_window ht.le)
    have h2 := hx k (by omega) r hr
    set σ := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ)
    have h3 : 0 < σ * c := by
      by_contra hneg
      have : σ * (frameMinor (x : Matrix (Fin m) (Fin m) ℝ) (by omega) (window k t ht.le) * c) ≤
          0 := by
        rw [mul_left_comm]
        exact mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 hneg)
      linarith
    rw [mul_left_comm]
    exact mul_pos h2 h3
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, hys⟩ := exists_frame_sign (u * revFrame)
      (fun k => ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ))
      (fun k => left_ne_zero_of_mul_eq_one (hsign k)) (by
        rw [Subsingleton.elim (Fin.revPerm : Equiv.Perm (Fin 0)) 1]
        simp)
    refine ⟨y, by rw [hy, minusFlag_eq, smul_mk], fun k hk r hr => ?_⟩
    obtain ⟨t, ht⟩ : ∃ t, t + k = m := ⟨m - k, by omega⟩
    rw [hys, mul_comm, ← windowMinor_eq_frameMinor u ht]
    refine GarsideBaxter.IsTotallyPositiveUpperTriangular.minor_pos hu.2 hr (strictMono_window _)
      fun i => ?_
    -- the `i`-th of `k` increasing rows is at most `m - k + i`
    have h : ∀ (d : ℕ) (hd : i + d < k), (r i : ℕ) + d ≤ r ⟨i + d, hd⟩ := by
      intro d
      induction d with
      | zero => exact fun _ => le_rfl
      | succ d ih =>
        intro hd
        have h1 : r ⟨i + d, by omega⟩ < r ⟨i + (d + 1), hd⟩ := hr (Fin.lt_def.2 (by simp))
        have h2 := ih (by omega)
        rw [Fin.lt_def] at h1
        omega
    have h3 := h (k - 1 - i) (by omega)
    have h4 := (r ⟨i + (k - 1 - i), by omega⟩).isLt
    rw [Fin.le_def]
    simp only [window]
    omega

end Published3.TotalPositivity
