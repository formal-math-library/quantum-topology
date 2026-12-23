/-
Elementary properties of the regular operators of matrices over a group algebra.
-/
import Canon.TopologicalFour.LTwoSignature.Dimension
import Canon.TopManifold.RhoInvariant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The regular operators on the basis vectors

The values of the translations and of the operator of a matrix on the basis vectors of `ℓ²(Γ)ⁿ`,
the operators of a product and of a conjugate transpose, and the traces of the powers.
-/

open GroupVonNeumann

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- Reindexing sends basis vectors to basis vectors. -/
theorem lpReindex_delta {ι : Type*} (σ : ι ≃ ι) (i : ι) :
    lpReindex σ (delta i) = delta (σ i) := by
  ext k
  change delta i (σ.symm k) = delta (σ i) k
  by_cases h : k = σ i
  · subst h; rw [σ.symm_apply_apply, delta_apply_self, delta_apply_self]
  · rw [delta_apply_ne h, delta_apply_ne]
    exact fun e => h (by rw [← e, σ.apply_symm_apply])

/-- Translation moves the group coordinate from the left. -/
theorem translate_delta (g : Γ) (p : Γ × Fin n) :
    translate g (delta p) = delta (g * p.1, p.2) :=
  lpReindex_delta _ p

/-- A shift moves the group coordinate from the right. -/
theorem shift_delta (h g : Γ) (i j k : Fin n) :
    shift h i j (delta (g, k)) = if k = i then delta (g * h, j) else 0 := by
  simp only [shift, ContinuousLinearMap.comp_apply]
  have hr : restrictProj {p : Γ × Fin n | p.2 = i} (delta (g, k)) =
      if k = i then delta (g, k) else 0 := by
    ext q
    by_cases hq : q ∈ {p : Γ × Fin n | p.2 = i}
    · rw [restrictProj_apply_of_mem _ hq]
      split_ifs with hk
      · rfl
      · rw [delta_apply_ne, lp.coeFn_zero, Pi.zero_apply]
        rintro rfl
        exact hk hq
    · rw [restrictProj_apply_of_notMem _ hq]
      split_ifs with hk
      · rw [delta_apply_ne]
        rintro rfl
        exact hq hk
      · rfl
  rw [hr]
  split_ifs with hk
  · subst hk
    refine (lpReindex_delta _ (g, k)).trans ?_
    simp
  · exact map_zero _

/-- The operator of `A` sends the basis vector at `(g, i)` to the `i`-th row of `A` moved by `g`. -/
theorem regularOperator_delta (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g : Γ)
    (k : Fin n) : regularOperator A (delta (g, k)) =
      ∑ j, (A k j).coeff.sum fun h c => c • delta (g * h, j) := by
  simp only [regularOperator, sum_apply, Finsupp.sum,
    smul_apply, shift_delta, smul_ite, smul_zero]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  simp

/-- The matrix coefficients of the operator are the coefficients of the matrix. -/
theorem regularOperator_apply_delta (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g h : Γ)
    (i j : Fin n) : regularOperator A (delta (g, i)) (g * h, j) = (A i j).coeff h := by
  rw [regularOperator_delta, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single h]
    · rw [delta_apply_self, mul_one]
    · exact fun b _ hb => by rw [delta_apply_ne (by simp [Ne.symm hb]), mul_zero]
    · exact fun hh => by rw [Finsupp.notMem_support_iff.1 hh, zero_mul]
  · intro b _ hb
    simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_eq_zero fun c _ => by rw [delta_apply_ne (by simp [Ne.symm hb]), mul_zero]
  · simp

/-- The operator of a matrix commutes with the translations. -/
theorem regularOperator_translate (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g : Γ)
    (v : GroupL2 (Γ × Fin n)) :
    regularOperator A (translate g v) = translate g (regularOperator A v) := by
  let T : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) :=
    ((translate (n := n) g).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))
  refine DFunLike.congr_fun (ext_delta (x := (regularOperator A).comp T)
    (y := T.comp (regularOperator A)) ?_) v
  rintro ⟨h, i⟩
  simp [T, regularOperator_delta, translate_delta, Finsupp.sum, map_sum, mul_assoc]

/-- The operator of the identity matrix is the identity. -/
theorem regularOperator_one :
    regularOperator (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) = 1 := by
  classical
  refine ext_delta fun ⟨g, i⟩ => ?_
  rw [regularOperator_delta, Finset.sum_eq_single i]
  · simp [MonoidAlgebra.one_def]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- The operator of a product is that of the left factor followed by that of the right one. -/
theorem regularOperator_mul (A B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    regularOperator (A * B) = regularOperator B * regularOperator A := by
  classical
  refine ext_delta fun ⟨g, i⟩ => ?_
  ext ⟨k, j⟩
  obtain ⟨h, rfl⟩ : ∃ h, k = g * h := ⟨g⁻¹ * k, by simp⟩
  rw [regularOperator_apply_delta, mul_apply_eq_comp, regularOperator_delta,
    Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [Finsupp.sum, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show g * h = g * a * (a⁻¹ * h) by group, regularOperator_apply_delta]

/-- The adjoint of the operator of `A` is that of the conjugate transpose of `A`. -/
theorem star_regularOperator (A B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (hB : ∀ i j h, (B i j).coeff h = starRingEnd ℂ ((A j i).coeff h⁻¹)) :
    star (regularOperator A) = regularOperator B := by
  refine ext_delta fun ⟨g, i⟩ => ?_
  ext ⟨k, j⟩
  obtain ⟨h, rfl⟩ : ∃ h, k = g * h := ⟨g⁻¹ * k, by simp⟩
  rw [regularOperator_apply_delta, hB, ← inner_delta_left (g * h, j),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_delta_left, ← regularOperator_apply_delta A (g * h) h⁻¹ j i,
    mul_inv_cancel_right]

/-- The traces of the powers of the operator are the moments of the spectral measure that defines
the `L²`-signature. -/
theorem sum_pow_apply_eq_powerTrace {Γ : Type} [Group Γ]
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (m : ℕ) :
    ∑ i, (regularOperator A ^ m) (delta ((1 : Γ), i)) ((1 : Γ), i) =
      GroupRing.powerTrace A m := by
  have h : ∀ m : ℕ, regularOperator (A ^ m) = regularOperator A ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, regularOperator_one]
    | succ m ih => rw [pow_succ, pow_succ', regularOperator_mul, ih]
  rw [GroupRing.powerTrace, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h]
  simpa using regularOperator_apply_delta (A ^ m) (1 : Γ) 1 i i

end TopologicalFour.LTwo

end
