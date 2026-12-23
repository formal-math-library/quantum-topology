/-
The invariant form of the classical series, and their R-matrix and exterior algebra at `t = 1`.
-/
import Canon.Hopf.FRT.Classical.Quotient
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The invariant form of the classical series, and the case `t = 1`

The matrix `C` of the invariant form of a classical series has the square `1`, or `-1` for the
symplectic series, so the metric relations can be written with or without its inverse.  At `t = 1`
the R-matrix is the identity, and the linear forms on the top exterior power are the multiples of
the determinant.

## Main results

* `Published3.formMatrix_mul_formMatrix`, `Published3.isUnit_det_formMatrix`: the square of `C`.
* `Published3.metric_iff`: the two forms of the metric relations.
* `Published3.rMatrix_one`: the R-matrix at `t = 1`.
* `Published3.forall_exteriorRelations_one_iff`: the relations of the exterior algebra at `t = 1`.
* `Published3.eq_mul_det`: a form on the top exterior power is a multiple of the determinant.
-/

namespace Published3

open Bialgebra.FRT Matrix

universe u v

section Form

variable {k : Type u} [Field k]

/-- Opposite indices have opposite entries of `ρ`. -/
theorem rhoExponent_rev (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) :
    S.rhoExponent n a.rev = -S.rhoExponent n a := by
  match S, a with
  | .A, a => simp [ClassicalSeries.rhoExponent]
  | .B, a =>
    have h : (a.rev : ℕ) = 2 * n + 1 - (a + 1) := Fin.val_rev a
    have := a.isLt
    change (a : ℕ) < 2 * n + 1 at this
    simp only [ClassicalSeries.rhoExponent, h]
    split_ifs <;> omega
  | .C, a =>
    have h : (a.rev : ℕ) = 2 * n - (a + 1) := Fin.val_rev a
    have := a.isLt
    change (a : ℕ) < 2 * n at this
    simp only [ClassicalSeries.rhoExponent, h]
    split_ifs <;> omega
  | .D, a =>
    have h : (a.rev : ℕ) = 2 * n - (a + 1) := Fin.val_rev a
    have := a.isLt
    change (a : ℕ) < 2 * n at this
    simp only [ClassicalSeries.rhoExponent, h]
    split_ifs <;> omega

/-- The signs of opposite indices multiply to `-1` in the symplectic series and to `1` in the
others. -/
theorem formSign_mul_rev (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) :
    (S.formSign n a * S.formSign n a.rev : k) = if S = .C then -1 else 1 := by
  match S, a with
  | .A, a => simp [ClassicalSeries.formSign]
  | .orthogonal _, a => simp [ClassicalSeries.formSign]
  | .C, a =>
    have h : (a.rev : ℕ) = 2 * n - (a + 1) := Fin.val_rev a
    have := a.isLt
    change (a : ℕ) < 2 * n at this
    simp only [ClassicalSeries.formSign, h, true_and, if_true]
    split_ifs <;> first | omega | simp

/-- The matrix of the invariant form has the square `-1` in the symplectic series and `1` in the
others. -/
theorem formMatrix_mul_formMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    S.formMatrix n t * S.formMatrix n t = (if S = .C then -1 else 1 : k) • (1 : Matrix _ _ k) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · by_cases hij : i = j
    · subst hij
      simp only [ClassicalSeries.formMatrix, Matrix.of_apply, Fin.rev_rev, if_true,
        rhoExponent_rev, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        ← formSign_mul_rev S n i]
      rw [mul_mul_mul_comm, ← Units.val_mul, ← zpow_add]
      simp
    · simp [ClassicalSeries.formMatrix, hij, Ne.symm hij]
  · intro l _ hl
    simp [ClassicalSeries.formMatrix, hl]
  · simp

/-- The transpose of the matrix of the invariant form is the matrix for the inverse parameter, with
the sign `-1` in the symplectic series. -/
theorem transpose_formMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    (S.formMatrix n t)ᵀ = (if S = .C then -1 else 1 : k) • S.formMatrix n t⁻¹ := by
  ext i j
  by_cases hij : j = i.rev
  · subst hij
    have h : (S.formSign n i.rev : k) = S.formSign n i * (S.formSign n i * S.formSign n i.rev) := by
      rw [← mul_assoc]
      have : (S.formSign n i * S.formSign n i : k) = 1 := by
        simp only [ClassicalSeries.formSign]
        split_ifs <;> simp
      rw [this, one_mul]
    simp only [ClassicalSeries.formMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.rev_rev,
      if_true, Matrix.smul_apply, smul_eq_mul, rhoExponent_rev, inv_zpow', neg_neg]
    rw [h, formSign_mul_rev]
    ring
  · have h : i ≠ j.rev := fun e => hij (by rw [e, Fin.rev_rev])
    simp [ClassicalSeries.formMatrix, hij, h]

/-- The matrix of the invariant form is invertible. -/
theorem isUnit_det_formMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    IsUnit (S.formMatrix n t).det := by
  have h : S.formMatrix n t * ((if S = .C then -1 else 1 : k) • S.formMatrix n t) = 1 := by
    rw [Matrix.mul_smul, formMatrix_mul_formMatrix, smul_smul]
    split_ifs <;> simp
  exact Matrix.isUnit_det_of_right_inverse h

/-- The two metric relations of Faddeev, Reshetikhin and Takhtajan, with the inverse of `C` on one
side. -/
theorem metric_iff {H : Type v} [Ring H] [Algebra k H] (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (T : Matrix (Fin (S.dim n)) (Fin (S.dim n)) H) :
    (T * (S.formMatrix n t).map (algebraMap k H) * Tᵀ = (S.formMatrix n t).map (algebraMap k H) ∧
      Tᵀ * (S.formMatrix n t)⁻¹.map (algebraMap k H) * T =
        (S.formMatrix n t)⁻¹.map (algebraMap k H)) ↔
    T * (S.formMatrix n t).map (algebraMap k H) * Tᵀ * (S.formMatrix n t)⁻¹.map (algebraMap k H) =
        1 ∧
      (S.formMatrix n t).map (algebraMap k H) * Tᵀ * (S.formMatrix n t)⁻¹.map (algebraMap k H) * T =
        1 := by
  set C := (S.formMatrix n t).map (algebraMap k H)
  set D := (S.formMatrix n t)⁻¹.map (algebraMap k H)
  have h1 : C * D = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_det_formMatrix S n t),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : D * C = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_formMatrix S n t),
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine and_congr ⟨fun h => by rw [h, h1], fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Matrix.mul_one (T * C * Tᵀ), ← h2, ← Matrix.mul_assoc, h, Matrix.one_mul]
  · rw [Matrix.mul_assoc C, Matrix.mul_assoc C, h, h1]
  · rw [← Matrix.one_mul (Tᵀ * D * T), ← h2, Matrix.mul_assoc D, ← Matrix.mul_assoc C,
      ← Matrix.mul_assoc C, h, Matrix.mul_one]

end Form

section One

/-- At `t = 1` the R-matrix is the identity. -/
theorem rMatrix_one {k : Type u} [Field k] (S : ClassicalSeries) (n : ℕ) :
    S.rMatrix n (1 : kˣ) = 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [ClassicalSeries.rMatrix, Matrix.of_apply, one_pow, one_zpow, inv_one, Units.val_one,
    sub_self, zero_mul, ite_self, add_zero, sub_zero, Matrix.one_apply, Prod.mk.injEq]
  simp [eq_comm]

/-- At `t = 1` the braiding of two neighbouring factors exchanges two neighbouring letters. -/
theorem toLin'_braidingAt_one {k : Type u} [Field k] (S : ClassicalSeries) (n m : ℕ) (p : Fin m)
    (hp : (p : ℕ) + 1 < m) (w : (Fin m → Fin (S.dim n)) → k) (I : Fin m → Fin (S.dim n)) :
    Matrix.toLin' (S.braidingAt n 1 m p hp) w I = w (I ∘ Equiv.swap p ⟨p + 1, hp⟩) := by
  have hne : p ≠ ⟨p + 1, hp⟩ := fun h => by simpa using congrArg Fin.val h
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (I ∘ Equiv.swap p ⟨p + 1, hp⟩)]
  · have h : ∀ r : Fin m, r = p ∨ (r : ℕ) = p + 1 ∨ I r = (I ∘ Equiv.swap p ⟨p + 1, hp⟩) r := by
      intro r
      by_cases h1 : r = p
      · exact Or.inl h1
      by_cases h2 : (r : ℕ) = p + 1
      · exact Or.inr (Or.inl h2)
      · have h3 : r ≠ ⟨p + 1, hp⟩ := fun h => h2 (congrArg Fin.val h)
        exact Or.inr (Or.inr (by simp [Equiv.swap_apply_of_ne_of_ne h1 h3]))
    rw [ClassicalSeries.braidingAt, Matrix.of_apply, if_pos h, rMatrix_one, Matrix.one_apply,
      if_pos (by simp), one_mul]
  · intro J _ hJ
    rw [ClassicalSeries.braidingAt, Matrix.of_apply, rMatrix_one]
    split_ifs with h
    · rw [Matrix.one_apply_ne, zero_mul]
      intro hI
      refine hJ (funext fun r => ?_)
      rw [Prod.mk.injEq] at hI
      rcases eq_or_ne r p with rfl | h1
      · simp [hI.1]
      rcases eq_or_ne r ⟨p + 1, hp⟩ with rfl | h2
      · simp [hI.2]
      · have h3 : (r : ℕ) ≠ p + 1 := fun h => h2 (Fin.ext h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, ((h r).resolve_left h1).resolve_left h3]
    · exact zero_mul _
  · simp

/-- The relations of the exterior algebra at `t = 1`: a linear form on `V^⊗m` over the rationals
kills them exactly when it changes its sign under every exchange of two neighbouring letters. -/
theorem forall_exteriorRelations_one_iff (S : ClassicalSeries) (n m : ℕ)
    (f : (Fin m → Fin (S.dim n)) → ℚ) :
    (∀ w ∈ S.exteriorRelations n (1 : ℚˣ) m, ∑ I, f I * w I = 0) ↔
      ∀ (p : Fin m) (hp : (p : ℕ) + 1 < m) (I), f (I ∘ Equiv.swap p ⟨p + 1, hp⟩) = -f I := by
  have inv : ∀ (s t : Fin m) (I : Fin m → Fin (S.dim n)),
      (I ∘ Equiv.swap s t) ∘ Equiv.swap s t = I := fun s t I => by
    funext r
    simp
  constructor
  · intro h p hp I
    set J := I ∘ Equiv.swap p ⟨p + 1, hp⟩ with hJ
    have h1 := h (Pi.single I 1 + Pi.single J 1)
      (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp (Submodule.mem_iSup_of_mem 1
        (Submodule.mem_iSup_of_mem (Or.inr (by simp)) (by
          rw [Module.End.mem_eigenspace_iff, one_smul]
          funext K
          rw [toLin'_braidingAt_one]
          have e1 : K ∘ Equiv.swap p ⟨p + 1, hp⟩ = I ↔ K = J :=
            ⟨fun e => by rw [hJ, ← e, inv], fun e => by rw [e, hJ, inv]⟩
          have e2 : K ∘ Equiv.swap p ⟨p + 1, hp⟩ = J ↔ K = I :=
            ⟨fun e => by rw [← inv p ⟨p + 1, hp⟩ K, e, hJ, inv], fun e => by rw [e]⟩
          simp only [Pi.add_apply, Pi.single_apply, e1, e2]
          exact add_comm _ _)))))
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    linarith
  · intro h w hw
    have hle : S.exteriorRelations n (1 : ℚˣ) m ≤
        LinearMap.ker (∑ I, f I • LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) I) := by
      refine iSup_le fun p => iSup_le fun hp => iSup_le fun μ => iSup_le fun hμ => fun w hw => ?_
      rw [Module.End.mem_eigenspace_iff] at hw
      have h1 : ∀ I, w (I ∘ Equiv.swap p ⟨p + 1, hp⟩) = μ * w I := fun I =>
        (toLin'_braidingAt_one _ _ _ p hp w I).symm.trans (congrFun hw I)
      have h2 : ∑ I, f I * w I = ∑ I, -μ * (f I * w I) :=
        (Fintype.sum_equiv ((Equiv.swap p ⟨p + 1, hp⟩).arrowCongr (Equiv.refl _)) _ _ fun I => by
          change -μ * (f I * w I) =
            f (I ∘ Equiv.swap p ⟨p + 1, hp⟩) * w (I ∘ Equiv.swap p ⟨p + 1, hp⟩)
          rw [h, h1]
          ring).symm
      rw [← Finset.mul_sum] at h2
      have h3 : 1 + μ ≠ 0 := fun e => by
        obtain rfl : μ = -1 := by linarith
        rcases hμ with hμ | hμ
        · exact hμ.2 (by simp)
        · norm_num at hμ
      simp only [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul]
      exact (mul_eq_zero.1 (show (1 + μ) * ∑ I, f I * w I = 0 by linarith)).resolve_left h3
    simpa using hle hw

/-- A function on words that changes its sign under every exchange of two neighbouring letters is
multiplied by the sign of every permutation of the letters. -/
theorem apply_comp_perm {N : ℕ} {α : Type*} {f : (Fin N → α) → ℚ}
    (hf : ∀ (p : Fin N) (hp : (p : ℕ) + 1 < N) (I), f (I ∘ Equiv.swap p ⟨p + 1, hp⟩) = -f I)
    (σ : Equiv.Perm (Fin N)) (I : Fin N → α) : f (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) * f I := by
  cases N with
  | zero => simp [Subsingleton.elim σ 1]
  | succ N =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin N => Equiv.swap i.castSucc i.succ) :=
      Equiv.Perm.mclosure_swap_castSucc_succ N ▸ Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction generalizing I with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      have h1 : f (I ∘ Equiv.swap i.castSucc i.succ) = -f I := hf i.castSucc (by simp) I
      rw [Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), h1]
      simp
    | one => simp
    | mul σ τ _ _ hσ hτ =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, Equiv.Perm.sign_mul]
      push_cast
      ring

/-- Such a function on the words of length `N` in `N` letters is a multiple of the determinant. -/
theorem eq_mul_det {N : ℕ} {f : (Fin N → Fin N) → ℚ}
    (hf : ∀ (p : Fin N) (hp : (p : ℕ) + 1 < N) (I), f (I ∘ Equiv.swap p ⟨p + 1, hp⟩) = -f I)
    (I : Fin N → Fin N) : f I = f id * ((1 : Matrix (Fin N) (Fin N) ℚ).submatrix I id).det := by
  by_cases hI : Function.Injective I
  · obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin N), ⇑σ = I :=
      ⟨Equiv.ofBijective I (Finite.injective_iff_bijective.1 hI), rfl⟩
    rw [Matrix.det_permute, Matrix.det_one, mul_one, mul_comm]
    exact apply_comp_perm hf σ id
  · simp only [Function.Injective, not_forall] at hI
    obtain ⟨i, j, hij, hne⟩ := hI
    have h1 := apply_comp_perm hf (Equiv.swap i j) I
    rw [Equiv.Perm.sign_swap hne, Equiv.comp_swap_eq_update, hij, Function.update_eq_self, ← hij,
      Function.update_eq_self] at h1
    rw [Matrix.det_zero_of_row_eq hne (funext fun x => by
      rw [submatrix_apply, submatrix_apply, hij]), mul_zero]
    simp at h1
    linarith

/-- The determinant, expanded in the rows. -/
theorem sum_prod_mul_det {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) :
    ∑ J : Fin N → Fin N, (∏ p, X p (J p)) * ((1 : Matrix (Fin N) (Fin N) ℚ).submatrix J id).det =
      X.det := by
  have h : X.det = Matrix.detRowAlternating (R := ℚ)
      fun p => ∑ j, X p j • (1 : Matrix (Fin N) (Fin N) ℚ) j := by
    congr 1
    ext p q
    simp [Matrix.one_apply]
  rw [h]
  refine (((Matrix.detRowAlternating (n := Fin N) (R := ℚ)).toMultilinearMap.map_sum
    fun p j => X p j • (1 : Matrix (Fin N) (Fin N) ℚ) j).trans
      (Finset.sum_congr rfl fun J _ => ?_)).symm
  exact (Matrix.detRowAlternating (n := Fin N) (R := ℚ)).toMultilinearMap.map_smul_univ
    (fun p => X p (J p)) fun p => (1 : Matrix (Fin N) (Fin N) ℚ) (J p)

/-- A vector of `V^⊗N` intertwines the scalars with the tensor power of a rational matrix when the
matrix fixes it. -/
theorem intertwines_iff_sum_prod_mul {N m : ℕ} (X : Matrix (Fin N) (Fin N) ℚ)
    (f : Matrix (Fin m → Fin N) (Fin 0 → Fin N) ℚ) :
    Intertwines X f ↔ ∀ I, ∑ J, (∏ p, X (I p) (J p)) * f J ![] = f I ![] := by
  have e : ∀ I, (wordMatrix X m * f.map (algebraMap ℚ ℚ)) I ![] =
      ∑ J, (∏ p, X (I p) (J p)) * f J ![] := fun I => by
    simp [Matrix.mul_apply, List.prod_ofFn]
  have e' : ∀ I, (f.map (algebraMap ℚ ℚ) * wordMatrix X 0) I ![] = f I ![] := fun I => by
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp [Subsingleton.elim (default : Fin 0 → Fin N) ![]]
  constructor
  · intro h I
    rw [← e, ← e']
    exact congrFun (congrFun h I) ![]
  · intro h
    ext I J
    obtain rfl : J = ![] := Subsingleton.elim _ _
    rw [e, e', h]

/-- A rational matrix multiplies the determinant, as a vector of `V^⊗N`, by its determinant. -/
theorem sum_prod_mul_submatrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (I : Fin N → Fin N) :
    ∑ J : Fin N → Fin N, (∏ p, X (I p) (J p)) *
        ((1 : Matrix (Fin N) (Fin N) ℚ).submatrix J id).det =
      ((1 : Matrix (Fin N) (Fin N) ℚ).submatrix I id).det * X.det := by
  rw [← Matrix.det_mul]
  refine (sum_prod_mul_det (X.submatrix I id)).trans (congrArg _ ?_)
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- For `R = 1` the entries of a matrix have to commute, as those of a rational matrix do. -/
theorem isRTT_one_rat {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) :
    IsRTT (1 : Matrix (Fin N × Fin N) _ ℚ) X := fun i j m l => by
  simp [Matrix.one_apply, Prod.ext_iff, ite_and, mul_comm]

end One

end Published3
