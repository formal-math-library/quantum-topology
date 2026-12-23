/-
Polynomials in the coordinates of a truncated algebra of a Weierstrass polynomial.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series

/-!
# The truncated algebra of a Weierstrass polynomial

The coordinates `x ^ j y ^ i`, `j < L`, `i < n`, receive the polynomials over `ℂ[[x]]` by
division by a monic `f` of degree `n`; the kernel is the ideal `(f, x ^ L)`, and the products with
`x` and `y` become the operators of the series.  So the subspaces invariant under both are
ideals.

## Main definitions

* `SkeinStructure.PlaneCurve.toCoord`: the coordinates of a polynomial.
* `SkeinStructure.PlaneCurve.truncIdeal`: the ideal `(f, x ^ L)`.
* `SkeinStructure.PlaneCurve.ofCoord`: the reduced polynomial with given coordinates.

## Main results

* `SkeinStructure.PlaneCurve.toCoord_eq_zero_iff`: the kernel.
* `SkeinStructure.PlaneCurve.toCoord_X_mul`, `SkeinStructure.PlaneCurve.toCoord_C_X_mul`.
* `SkeinStructure.PlaneCurve.toCoord_mul_mem`: invariant subspaces are ideals.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable (f : Polynomial (PowerSeries ℂ)) (L : ℕ)

/-- The coordinates at `x ^ j y ^ i`, `j < L`, of a polynomial reduced modulo `f`. -/
def toCoord : Polynomial (PowerSeries ℂ) →ₗ[ℂ] (Fin L × Fin f.natDegree → ℂ) :=
  LinearMap.pi fun p => (PowerSeries.coeff (p.1 : ℕ)).comp
    (((Polynomial.lcoeff (PowerSeries ℂ) (p.2 : ℕ)).comp
      (Polynomial.modByMonicHom f)).restrictScalars ℂ)

/-- The ideal `(f, x ^ L)`. -/
def truncIdeal : Ideal (Polynomial (PowerSeries ℂ)) :=
  Ideal.span {f, Polynomial.C (PowerSeries.X ^ L)}

/-- The reduced polynomial with given coordinates. -/
def ofCoord : (Fin L × Fin f.natDegree → ℂ) →ₗ[ℂ] Polynomial (PowerSeries ℂ) :=
  Fintype.linearCombination ℂ fun p : Fin L × Fin f.natDegree =>
    Polynomial.monomial (p.2 : ℕ) (PowerSeries.X ^ (p.1 : ℕ))

variable {f} {L}

/-- The coordinate at `x ^ j y ^ i` is that coefficient of the remainder. -/
theorem toCoord_apply (h : Polynomial (PowerSeries ℂ)) (p : Fin L × Fin f.natDegree) :
    toCoord f L h p = PowerSeries.coeff (p.1 : ℕ) ((h %ₘ f).coeff p.2) :=
  rfl

/-- The coefficients of the reduced polynomial with given coordinates. -/
theorem coeff_ofCoord (v : Fin L × Fin f.natDegree → ℂ) (i j : ℕ) :
    PowerSeries.coeff j ((ofCoord f L v).coeff i) =
      if h : j < L ∧ i < f.natDegree then v (⟨j, h.1⟩, ⟨i, h.2⟩) else 0 := by
  rw [ofCoord, Fintype.linearCombination_apply, Polynomial.finsetSum_coeff, map_sum]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨⟨j, h.1⟩, ⟨i, h.2⟩⟩ : Fin L × Fin f.natDegree) (fun p _ hp => ?_)
      (by simp)]
    · simp [PowerSeries.coeff_X_pow]
    · rw [map_smul]
      split_ifs with hi
      · rw [PowerSeries.coeff_X_pow, if_neg fun hj => hp (Prod.ext (Fin.ext hj.symm) (Fin.ext hi)),
          smul_zero]
      · simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_smul]
    split_ifs with hi
    · rw [PowerSeries.coeff_X_pow,
        if_neg fun hj : j = p.1 => h ⟨hj ▸ p.1.isLt, hi ▸ p.2.isLt⟩, smul_zero]
    · simp

/-- The reduced polynomial has the given coordinates. -/
theorem toCoord_ofCoord (hf : f.Monic) (v : Fin L × Fin f.natDegree → ℂ) :
    toCoord f L (ofCoord f L v) = v := by
  funext p
  have hdeg : (ofCoord f L v).degree < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    ext j
    rw [coeff_ofCoord, dif_neg fun h => absurd h.2 (not_lt.2 hi), map_zero]
  rw [toCoord_apply, (Polynomial.modByMonic_eq_self_iff hf).2 hdeg, coeff_ofCoord,
    dif_pos ⟨p.1.isLt, p.2.isLt⟩]

/-- Every vector is the coordinate vector of a polynomial. -/
theorem toCoord_surjective (hf : f.Monic) : Function.Surjective (toCoord f L) :=
  fun v => ⟨_, toCoord_ofCoord hf v⟩

/-- The polynomial lies in `(f, x ^ L)`. -/
theorem self_mem_truncIdeal : f ∈ truncIdeal f L :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- The power `x ^ L` lies in `(f, x ^ L)`. -/
theorem C_X_pow_mem_truncIdeal : Polynomial.C (PowerSeries.X ^ L) ∈ truncIdeal f L :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- The kernel of the coordinates is `(f, x ^ L)`. -/
theorem toCoord_eq_zero_iff (hf : f.Monic) (h : Polynomial (PowerSeries ℂ)) :
    toCoord f L h = 0 ↔ h ∈ truncIdeal f L := by
  constructor
  · intro h0
    obtain ⟨r, hr⟩ : Polynomial.C (PowerSeries.X ^ L) ∣ h %ₘ f := by
      refine Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun i => ?_
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      by_cases hi : i < f.natDegree
      · exact congrFun h0 (⟨j, hj⟩, ⟨i, hi⟩)
      · rw [Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_modByMonic_lt h hf).trans_le
          ((Polynomial.degree_le_natDegree).trans (by exact_mod_cast not_lt.1 hi))), map_zero]
    rw [← Polynomial.modByMonic_add_div h f, hr]
    exact add_mem (Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)
      (Ideal.mul_mem_right _ _ self_mem_truncIdeal)
  · intro hh
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hh
    funext p
    rw [toCoord_apply, Pi.zero_apply, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hf).2 (dvd_mul_left f a), zero_add, mul_comm b,
      ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]
    exact PowerSeries.X_pow_dvd_iff.1 (dvd_mul_right _ _) _ p.1.isLt

/-- Congruent polynomials have the same coordinates. -/
theorem toCoord_eq_iff (hf : f.Monic) (h h' : Polynomial (PowerSeries ℂ)) :
    toCoord f L h = toCoord f L h' ↔ h - h' ∈ truncIdeal f L := by
  rw [← toCoord_eq_zero_iff hf, map_sub, sub_eq_zero]

/-- Multiplication by `x`. -/
theorem toCoord_C_X_mul (h : Polynomial (PowerSeries ℂ)) :
    toCoord f L (Polynomial.C PowerSeries.X * h) = mulX L f.natDegree (toCoord f L h) := by
  funext ⟨j, i⟩
  rw [toCoord_apply, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul,
    smul_eq_mul, mulX, LinearMap.pi_apply]
  rcases j with ⟨_ | j, hj⟩
  · simp
  · simp [toCoord_apply, PowerSeries.coeff_succ_X_mul]

/-- Multiplication by `y`. -/
theorem toCoord_X_mul (hf : f.Monic) (h : Polynomial (PowerSeries ℂ)) :
    toCoord f L (Polynomial.X * h) = mulY f L f.natDegree (toCoord f L h) := by
  funext ⟨j, i⟩
  have hn : 0 < f.natDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  set r := h %ₘ f with hr
  have hdeg : r.degree < f.degree := Polynomial.degree_modByMonic_lt h hf
  have key : (Polynomial.X * h) %ₘ f =
      Polynomial.X * r - Polynomial.C (r.coeff (f.natDegree - 1)) * f := by
    refine (Polynomial.div_modByMonic_unique
      (Polynomial.X * (h /ₘ f) + Polynomial.C (r.coeff (f.natDegree - 1))) _ hf ⟨?_, ?_⟩).2
    · rw [hr]
      linear_combination Polynomial.X * Polynomial.modByMonic_add_div h f
    · rw [Polynomial.degree_eq_natDegree hf.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.degree_eq_natDegree hf.ne_zero, Polynomial.degree_lt_iff_coeff_zero] at hdeg
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with hk' | hk'
      · rw [← hk', hf.coeff_natDegree, mul_one, hk', Nat.add_sub_cancel, sub_self]
      · rw [hdeg k (Nat.lt_succ_iff.1 hk'),
          Polynomial.coeff_eq_zero_of_natDegree_lt hk', mul_zero, sub_zero]
  rw [toCoord_apply, key, Polynomial.coeff_sub, map_sub, mulY, LinearMap.pi_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, Polynomial.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (r.coeff (f.natDegree - 1)) *
        PowerSeries.coeff b (f.coeff (i : ℕ))) (j : ℕ)]
  congr 1
  · rcases i with ⟨_ | i, hi⟩
    · simp
    · simp [toCoord_apply, hr]
  · have e : ∀ k : Fin L, (if k ≤ j then PowerSeries.coeff ((j : ℕ) - k) (f.coeff i) •
        LinearMap.proj (R := ℂ) (φ := fun _ => ℂ)
          (k, (⟨f.natDegree - 1, by omega⟩ : Fin f.natDegree)) else 0) (toCoord f L h) =
        if (k : ℕ) < j + 1 then PowerSeries.coeff (k : ℕ) (r.coeff (f.natDegree - 1)) *
          PowerSeries.coeff ((j : ℕ) - k) (f.coeff i) else 0 := fun k => by
      by_cases hk : k ≤ j
      · rw [if_pos hk, if_pos (Nat.lt_succ_of_le hk)]
        simp [toCoord_apply, hr, mul_comm]
      · rw [if_neg hk, if_neg (by simpa [Nat.lt_succ_iff] using hk)]
        simp
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < (j : ℕ) + 1 then
      PowerSeries.coeff k (r.coeff (f.natDegree - 1)) *
        PowerSeries.coeff ((j : ℕ) - k) (f.coeff i) else 0) L, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    have := j.isLt
    simp
    omega

/-- Multiplication by a scalar. -/
theorem toCoord_C_C_mul (c : ℂ) (h : Polynomial (PowerSeries ℂ)) :
    toCoord f L (Polynomial.C (PowerSeries.C c) * h) = c • toCoord f L h := by
  rw [← map_smul, Algebra.smul_def]
  rfl

/-- A subspace stable under `x` is stable under every power series in `x`. -/
theorem toCoord_C_mul_mem (hf : f.Monic) {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hW : W ≤ W.comap (mulX L f.natDegree)) (c : PowerSeries ℂ)
    {h : Polynomial (PowerSeries ℂ)} (hh : toCoord f L h ∈ W) :
    toCoord f L (Polynomial.C c * h) ∈ W := by
  have hpow : ∀ k : ℕ, toCoord f L (Polynomial.C (PowerSeries.X ^ k) * h) ∈ W := fun k => by
    induction k with
    | zero => simpa using hh
    | succ k ih =>
      rw [pow_succ', Polynomial.C_mul, mul_assoc, toCoord_C_X_mul]
      exact hW ih
  obtain ⟨r, hr⟩ : PowerSeries.X ^ L ∣
      c - ∑ k ∈ Finset.range L, PowerSeries.C (PowerSeries.coeff k c) * PowerSeries.X ^ k := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    simp [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hj]
  rw [sub_eq_iff_eq_add] at hr
  rw [hr, map_add, add_mul, map_add, map_sum, Finset.sum_mul, map_sum,
    (toCoord_eq_zero_iff hf _).2 (Ideal.mul_mem_right _ _ (by
      rw [map_mul]; exact Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)), zero_add]
  refine sum_mem fun k _ => ?_
  rw [Polynomial.C_mul, mul_assoc, toCoord_C_C_mul]
  exact W.smul_mem _ (hpow k)

/-- A subspace invariant under `x` and `y` is closed under products with polynomials. -/
theorem toCoord_mul_mem (hf : f.Monic) {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hX : W ≤ W.comap (mulX L f.natDegree)) (hY : W ≤ W.comap (mulY f L f.natDegree))
    {h : Polynomial (PowerSeries ℂ)} (hh : toCoord f L h ∈ W) (q : Polynomial (PowerSeries ℂ)) :
    toCoord f L (q * h) ∈ W := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, map_add]
    exact add_mem ha hb
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
    refine toCoord_C_mul_mem hf hX c ?_
    induction i with
    | zero => simpa using hh
    | succ i ih =>
      rw [pow_succ', mul_assoc, toCoord_X_mul hf]
      exact hY ih

end SkeinStructure.PlaneCurve

end
