/-
The quantum dilogarithm as an infinite product.
-/
import Canon.QuantumGroup.ClusterRealisation.RMatrix

/-!
# The quantum dilogarithm as an infinite product

The series `Ψ(u)` of an element `u` of positive degree is given by Euler's formula.  It is the
inverse of the infinite product of the factors `1 + q u`, `1 + q³ u`, `1 + q⁵ u` and so on:
multiplied by the first `m` of them it becomes `Ψ(q ^ (2 m) u)`, and `Ψ(0) = 1`.

## Main results

* `QuantumGroup.ClusterRealisation.prod_mul_dilogSeries`
-/

open HahnSeries

namespace QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ} {u : Completion k v n}

/-- Low coefficients of a product vanish. -/
theorem coeff_mul_eq_zero {x y : Completion k v n} {a b d : ℤ} (hx : ∀ i < a, x.coeff i = 0)
    (hy : ∀ i < b, y.coeff i = 0) (hd : d < a + b) : (x * y).coeff d = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have a1 : a ≤ p.1 := le_of_not_gt fun h => h1 (hx _ h)
  have a2 : b ≤ p.2 := le_of_not_gt fun h => h2 (hy _ h)
  omega

/-- Low coefficients of a power vanish. -/
theorem coeff_pow_eq_zero (hu : ∀ d < 1, u.coeff d = 0) (j : ℕ) {d : ℤ} (hd : d < j) :
    (u ^ j).coeff d = 0 := by
  induction j generalizing d with
  | zero => rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ j ih =>
    rw [pow_succ]
    exact coeff_mul_eq_zero (fun i hi => ih hi) hu (by omega)

/-- The dilogarithm agrees up to the degree `m` with a partial sum of Euler's series. -/
theorem coeff_dilogSeries (q : kˣ) (hu : ∀ d < 1, u.coeff d = 0) {d : ℤ} {m : ℕ} (hd : d < m) :
    (dilogSeries v q u).coeff d =
      (∑ j ∈ Finset.range m, dilogCoeff (q : k) j • u ^ j).coeff d := by
  rw [HahnSeries.coeff_sum]
  show (if 0 ≤ d then ∑ j ∈ Finset.range (d.toNat + 1),
    dilogCoeff (q : k) j • (u ^ j).coeff d else 0) = _
  split_ifs with h
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_pow_eq_zero hu j (by omega), smul_zero]
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    show dilogCoeff (q : k) j • (u ^ j).coeff d = 0
    rw [coeff_pow_eq_zero hu j (by omega), smul_zero]

/-- **The functional equation**: `Ψ(q² u) = (1 + q u) Ψ(u)`. -/
theorem dilogSeries_smul {q : kˣ} (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1)
    (hu : ∀ d < 1, u.coeff d = 0) :
    dilogSeries v q ((q : k) ^ 2 • u) = (1 + (q : k) • u) * dilogSeries v q u := by
  have hs (c : k) (d : ℤ) (hd : d < 1) : (c • u).coeff d = 0 := by
    rw [HahnSeries.coeff_smul, hu d hd, smul_zero]
  have key (m : ℕ) : ∑ j ∈ Finset.range (m + 1), dilogCoeff (q : k) j • ((q : k) ^ 2 • u) ^ j =
      ∑ j ∈ Finset.range (m + 1), dilogCoeff (q : k) j • u ^ j +
        (q : k) • u * ∑ j ∈ Finset.range m, dilogCoeff (q : k) j • u ^ j := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hc : dilogCoeff (q : k) (m + 1) * ((q : k) ^ 2) ^ (m + 1) =
          dilogCoeff (q : k) (m + 1) + q * dilogCoeff (q : k) m := by
        have h : 1 - (q : k) ^ (2 * (m + 1)) ≠ 0 := sub_ne_zero.2 (hq _ m.succ_pos).symm
        have h' : ∏ l ∈ Finset.range m, (1 - (q : k) ^ (2 * (l + 1))) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun l _ => sub_ne_zero.2 (hq _ l.succ_pos).symm
        simp only [dilogCoeff, Finset.prod_range_succ, pow_succ]
        field_simp
        ring
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m,
        smul_pow, smul_smul, hc, add_smul, mul_add, smul_mul_smul_comm, ← pow_succ']
      abel
  refine HahnSeries.ext (funext fun d => ?_)
  have hd : d < (d.toNat + 1 : ℕ) := by omega
  rw [coeff_dilogSeries q (hs _) (m := d.toNat + 1 + 1) (by omega), key, add_mul, one_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_add, ← coeff_dilogSeries q hu (by omega)]
  refine congrArg _ (sub_eq_zero.1 ?_)
  rw [← HahnSeries.coeff_sub, ← mul_sub]
  refine coeff_mul_eq_zero (b := (d.toNat + 1 : ℕ)) (hs _) (fun i hi => ?_) (by omega)
  rw [HahnSeries.coeff_sub, ← coeff_dilogSeries q hu hi, sub_self]

/-- **The quantum dilogarithm is the inverse of the infinite product** of the factors
`1 + q ^ (2 i + 1) u`: multiplied by the first `m` of them, `Ψ(u)` becomes `Ψ(q ^ (2 m) u)`. -/
theorem prod_mul_dilogSeries {q : kˣ} (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1)
    (hu : ∀ d < 1, u.coeff d = 0) (m : ℕ) :
    ((List.range m).map fun i => 1 + (q : k) ^ (2 * i + 1) • u).prod * dilogSeries v q u =
      dilogSeries v q ((q : k) ^ (2 * m) • u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs (d : ℤ) (hd : d < 1) : ((q : k) ^ (2 * m) • u).coeff d = 0 := by
      rw [HahnSeries.coeff_smul, hu d hd, smul_zero]
    have hc : Commute ((List.range m).map fun i => 1 + (q : k) ^ (2 * i + 1) • u).prod
        (1 + (q : k) ^ (2 * m + 1) • u) := by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _)
        (((Commute.refl u).smul_right _).smul_left _))
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      hc.eq, mul_assoc, ih, pow_succ', mul_smul, ← dilogSeries_smul hq hs, smul_smul, ← pow_add,
      mul_add, add_comm 2]

end QuantumGroup.ClusterRealisation
