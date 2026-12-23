/-
The kink of the vector comodule of quantum `SL_n` and of its dual.
-/
import Canon.Lemmas.QuantumMatrix.RForm
import Canon.Lemmas.Comodule.RFormTwist
import Canon.Lemmas.VerlindeSL.PivotalStructure

/-!
# The kink of the vector comodule

For a scalar `c` with `c ^ n * q = 1`, the kink form of the r-form of `O_q(SL_n)` and of the
pivot `diag (q ^ (n - 1), …, q ^ (1 - n))` is the scalar `c * q ^ n` on the vector comodule and on
its dual (`VerlindeSL.kinkForm_x`, `VerlindeSL.kinkForm_antipode_x`).
-/

open QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The pivot implements the square of the antipode, on the translates of an element. -/
theorem antipode_antipode_hitL_pivot (a : (OqSL ℂ q n).1) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (hitL a (pivot q n).toLinearMap)) =
      hitR a (pivot q n).toLinearMap :=
  LinearMap.congr_fun (pivot_conj_antipode_sq (q := q) (n := n)) a

/-- The generators of `O_q(SL_n)` form a matrix of coefficients. -/
theorem isComatrix_x : IsComatrix (k := ℂ) (OqSL.x : Fin n → Fin n → (OqSL ℂ q n).1) :=
  ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩

/-- The pivot of the antipode of a generator. -/
theorem pivot_antipode_x (i j : Fin n) :
    pivot q n (HopfAlgebra.antipode ℂ (OqSL.x i j)) =
      if i = j then (pivotWeight q n i)⁻¹ else 0 := by
  have h := congrArg (pivot q n) ((isComatrix_x (q := q)).sum_mul_antipode i j)
  simp only [map_sum, map_mul, pivot_x, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  split_ifs at h ⊢ with hij
  · rw [map_one] at h
    exact eq_inv_of_mul_eq_one_right h
  · rw [map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (pivotWeight_ne_zero i)

/-- The weights below `i`: `w i q + (q - q⁻¹) ∑_{u < i} w u = q ^ n`. -/
theorem pivotWeight_mul_add_sum (i : Fin n) :
    pivotWeight q n i * q + ∑ u, (if u < i then pivotWeight q n u * (q - (↑q⁻¹ : ℂ)) else 0) =
      (q : ℂ) ^ n := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  let w : ℕ → ℂ := fun m => (q : ℂ) ^ ((n : ℤ) - 1 - 2 * m)
  have hw : ∀ u : Fin n, pivotWeight q n u = w u := by
    intro u
    have hu := u.isLt
    unfold pivotWeight
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq]
    congr 1
    omega
  have key : ∀ m : ℕ, w m * q + ∑ u ∈ Finset.range m, w u * (q - (↑q⁻¹ : ℂ)) = (q : ℂ) ^ n := by
    intro m
    induction m with
    | zero =>
      simp only [w, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [← zpow_add_one₀ hq, ← zpow_natCast]
      congr 1
      omega
    | succ m ih =>
      have e : w (m + 1) * q = w m * (↑q⁻¹ : ℂ) := by
        simp only [w, Units.val_inv_eq_inv_val]
        rw [← zpow_add_one₀ hq, ← zpow_sub_one₀ hq]
        congr 1
        omega
      rw [Finset.sum_range_succ, e]
      linear_combination ih
  rw [hw, ← key i]
  simp only [hw]
  congr 1
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun u => if u < (i : ℕ) then w u * (q - (↑q⁻¹ : ℂ)) else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  have := i.isLt
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The kink form of the vector comodule is `c * q ^ n`. -/
theorem kinkForm_x (i j : Fin n) :
    (OqSL.rForm hc).kinkForm (pivot q n) (OqSL.x i j) =
      if i = j then c * (q : ℂ) ^ n else 0 := by
  rw [RForm.kinkForm_comatrix _ _ (isComatrix_x (q := q))]
  simp only [OqSL.rForm_form_x, OqSL.rCoeff_apply, OqSL.rRep_x, pivot_x, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, rMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← pivotWeight_mul_add_sum i, mul_add, Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, if_true]
        ring
      · exact fun u _ hu => by simp [hu]
      · exact fun h => absurd (Finset.mem_univ i) h
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u < i
      · simp [hu]
        ring
      · simp [hu]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg (fun hh => hij (hh.2.trans hh.1)), if_neg (fun hh => hij hh.1.2), add_zero,
      mul_zero]

/-- The kink form of the dual of the vector comodule is `c * q ^ n`. -/
theorem kinkForm_antipode_x (i j : Fin n) :
    (OqSL.rForm hc).kinkForm (pivot q n) (HopfAlgebra.antipode ℂ (OqSL.x j i)) =
      if i = j then c * (q : ℂ) ^ n else 0 := by
  rw [RForm.kinkForm_comatrix _ _ (isComatrix_x (q := q)).transpose_antipode]
  simp only [(OqSL.rForm hc).form_antipode_antipode (isComatrix_x (q := q))
    (isComatrix_x (q := q)), OqSL.rForm_form_x, OqSL.rCoeff_apply, OqSL.rRep_x, pivot_antipode_x,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, rMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← pivotWeight_mul_add_sum i.rev, mul_add, Finset.mul_sum,
      ← Equiv.sum_comp Fin.revPerm
        (fun u => c * if u < i.rev then pivotWeight q n u * (q - (↑q⁻¹ : ℂ)) else 0)]
    have hw : ∀ u : Fin n, pivotWeight q n u.rev = (pivotWeight q n u)⁻¹ := by
      intro u
      have hu := u.isLt
      rw [pivotWeight, pivotWeight, inv_div, Fin.val_rev]
      congr 2 <;> omega
    simp only [mul_add, Finset.sum_add_distrib, Fin.revPerm_apply, Fin.rev_lt_rev, hw]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, if_true]
        ring
      · intro u _ hu
        simp [Ne.symm hu]
      · exact fun h => absurd (Finset.mem_univ i) h
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : i < u
      · simp [hu]
        ring
      · simp [hu]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg (fun hh => hij (hh.1.trans hh.2).symm), if_neg (fun hh => hij hh.1.1.symm),
      add_zero, mul_zero]

end VerlindeSL
