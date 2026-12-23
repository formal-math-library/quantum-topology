/-
The symmetrisation of a function of a distinguished variable by the inverse Hecke operators.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal

/-!
# The symmetrisation of a distinguished variable

For `g` symmetric in all the variables but the first, the sum `∑_(k ≤ m) v^(-k) T_k⁻¹ ⋯ T_1⁻¹ g`
is `∑_(i ≤ m) ∏_(j ≤ m, j ≠ i) (u x_i - x_j) / (x_i - x_j) g_i` in the rational functions, where
`u = v⁻²` and `g_i` is `g` with the first variable moved to the place `i`.

## Main definitions

* `SkeinStructure.Deformation.ratVar K n i`: a variable as a rational function.
* `SkeinStructure.Deformation.mixFactor u m i`: the product `∏ (u x_i - x_j) / (x_i - x_j)`.
* `SkeinStructure.Deformation.movedFirst g i`: the function `g_i`.

## Main results

* `SkeinStructure.Deformation.incl_sum_upInv`: the formula.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The variable `x_i` as a rational function. -/
def ratVar (i : ℕ) : Rational K n :=
  incl K n (laurentVar K n i)

/-- The product `∏ (u x_i - x_j) / (x_i - x_j)` over the `j ≤ m` other than `i`. -/
def mixFactor (u : K) (m i : ℕ) : Rational K n :=
  ∏ j ∈ (Finset.range (m + 1)).erase i,
    (const u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)

/-- The function `g` with its first variable moved to the place `i`, as `s_i ⋯ s_1 g`. -/
def movedFirst (g : Laurent K n) : ℕ → Laurent K n
  | 0 => g
  | i + 1 => if h : i < n then simpleSwap ⟨i, h⟩ (movedFirst g i) else movedFirst g i

/-- Variables of different places differ. -/
theorem ratVar_sub_ne_zero {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : a ≠ b) :
    ratVar K n a - ratVar K n b ≠ 0 := by
  rw [sub_ne_zero]
  intro e
  have e' := IsFractionRing.injective (Laurent K n) (Rational K n) e
  have h2 := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero e')
    (Fin.ofNat (n + 1) a)
  rw [eps, eps, Pi.single_eq_same, Pi.single_apply] at h2
  split_ifs at h2 with h3
  · have := congrArg Fin.val h3
    simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] at this
    exact h this
  · exact one_ne_zero h2

/-- The exchange of the variables as rational functions. -/
theorem rationalSwap_ratVar {m k : ℕ} (hm : m < n) (hk : k ≤ n) :
    rationalSwap ⟨m, hm⟩ (ratVar K n k) = ratVar K n (Equiv.swap m (m + 1) k) :=
  (rationalSwap_incl _ _).trans (congrArg _ (simpleSwap_laurentVar _ hk))

/-- The monomial of a root as a quotient of variables. -/
theorem incl_mon_root {m : ℕ} (hm : m < n) :
    incl K n (mon (root ⟨m, hm⟩)) = ratVar K n m / ratVar K n (m + 1) := by
  have h1 : Fin.ofNat (n + 1) m = (⟨m, hm⟩ : Fin n).castSucc :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h2 : Fin.ofNat (n + 1) (m + 1) = (⟨m, hm⟩ : Fin n).succ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [root, sub_eq_add_neg, ← mon_mul, map_mul, incl_mon_neg, div_eq_mul_inv, ratVar, ratVar,
    laurentVar, laurentVar, h1, h2]

/-- A variable is not zero as a rational function. -/
theorem ratVar_ne_zero (i : ℕ) : ratVar K n i ≠ 0 := by
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
  simp [laurentVar, mon]

/-- The operator `v⁻¹ T⁻¹` on rational functions. -/
theorem incl_smul_heckeUnit_inv (v : Kˣ) {m : ℕ} (hm : m < n) (f : Laurent K n) :
    incl K n ((↑v⁻¹ : K) • ((heckeUnit (n := n) v m)⁻¹).val f) =
      ((ratVar K n m - const ((↑v⁻¹ : K) ^ 2) * ratVar K n (m + 1)) *
          rationalSwap ⟨m, hm⟩ (incl K n f) -
        (1 - const ((↑v⁻¹ : K) ^ 2)) * ratVar K n m * incl K n f) /
          (ratVar K n m - ratVar K n (m + 1)) := by
  have hne := ratVar_sub_ne_zero (K := K) (show m ≤ n by omega) (show m + 1 ≤ n by omega)
    (by omega)
  have hy := ratVar_ne_zero (K := K) (n := n) (m + 1)
  have hsq : (const (↑v⁻¹ : K) : Rational K n) ^ 2 = const ((↑v⁻¹ : K) ^ 2) := by
    simp only [const, map_pow]
  have hv : (const (v : K) : Rational K n) * const (↑v⁻¹ : K) = 1 := by
    simp only [const, ← map_mul, Units.mul_inv, map_one]
  rw [heckeUnit_inv_apply v hm]
  simp only [Algebra.smul_def, map_mul, map_sub, incl_demazureLusztig, rationalT,
    incl_mon_root hm]
  simp only [show ∀ a : K, incl K n (algebraMap K (Laurent K n) a) = const a from fun _ => rfl,
    ← hsq]
  rw [show ratVar K n m / ratVar K n (m + 1) - 1 =
    (ratVar K n m - ratVar K n (m + 1)) / ratVar K n (m + 1) by field_simp]
  field_simp
  linear_combination (rationalSwap ⟨m, hm⟩ (incl K n f) *
    (ratVar K n m) - ratVar K n m * incl K n f) * hv

/-- Moving a variable commutes with the exchanges beyond it. -/
theorem simpleSwap_movedFirst {g : Laurent K n}
    (hg : ∀ j : Fin n, 1 ≤ (j : ℕ) → simpleSwap j g = g) {m i : ℕ} (hm : m < n) (hi : i < m) :
    simpleSwap ⟨m, hm⟩ (movedFirst g i) = movedFirst g i := by
  induction i with
  | zero => exact hg _ (show 1 ≤ m by omega)
  | succ i ih =>
    rw [movedFirst, dif_pos (show i < n by omega)]
    have hc : (simpleSwap ⟨m, hm⟩).toAlgHom.comp
          (simpleSwap (K := K) (⟨i, by omega⟩ : Fin n)).toAlgHom =
        (simpleSwap ⟨i, by omega⟩).toAlgHom.comp (simpleSwap ⟨m, hm⟩).toAlgHom := by
      refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
      show simpleSwap _ (simpleSwap _ (mon a)) = simpleSwap _ (simpleSwap _ (mon a))
      simp only [simpleSwap_mon]
      refine congrArg mon (funext fun k => congrArg a ?_)
      apply Fin.ext
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs <;> omega
    exact (AlgHom.congr_fun hc (movedFirst g i)).trans
      (congrArg (simpleSwap (⟨i, by omega⟩ : Fin n)) (ih (by omega)))

/-- One term of the symmetrisation. -/
theorem incl_upInv_apply {v : Kˣ} {g : Laurent K n}
    (hg : ∀ j : Fin n, 1 ≤ (j : ℕ) → simpleSwap j g = g) {m : ℕ} (hm : m ≤ n) :
    incl K n ((↑(v ^ m)⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) m)⁻¹).val g) =
      (∏ j ∈ Finset.range m, (const ((↑v⁻¹ : K) ^ 2) * ratVar K n m - ratVar K n j) /
          (ratVar K n m - ratVar K n j)) * incl K n (movedFirst g m) +
        ∑ i ∈ Finset.range m, (∏ j ∈ (Finset.range m).erase i,
            (const ((↑v⁻¹ : K) ^ 2) * ratVar K n i - ratVar K n j) /
              (ratVar K n i - ratVar K n j)) *
          ((const ((↑v⁻¹ : K) ^ 2) - 1) * ratVar K n i / (ratVar K n i - ratVar K n m)) *
            incl K n (movedFirst g i) := by
  induction m with
  | zero => simp [Words.up, movedFirst]
  | succ m ih =>
    have hlt : m < n := by omega
    have hrec : (↑(v ^ (m + 1))⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) (m + 1))⁻¹).val g =
        (↑v⁻¹ : K) • ((heckeUnit (n := n) v m)⁻¹).val
          ((↑(v ^ m)⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) m)⁻¹).val g) := by
      rw [map_smul, smul_smul, Words.up, mul_inv_rev, pow_succ, mul_inv_rev, Units.val_mul,
        Units.val_mul, Module.End.mul_apply]
    rw [hrec, incl_smul_heckeUnit_inv v hlt, ih (by omega)]
    set u : Rational K n := const ((↑v⁻¹ : K) ^ 2)
    set x := ratVar K n m with hxdef
    set y := ratVar K n (m + 1) with hydef
    have hu : rationalSwap ⟨m, hlt⟩ u = u := rationalSwap_const _ _
    have hx : rationalSwap ⟨m, hlt⟩ x = y :=
      (rationalSwap_ratVar hlt (by omega)).trans (by rw [Equiv.swap_apply_left])
    have hfix : ∀ j < m, rationalSwap ⟨m, hlt⟩ (ratVar K n j) = ratVar K n j := fun j hj =>
      (rationalSwap_ratVar hlt (by omega)).trans
        (by rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
    have hstep : incl K n (movedFirst g (m + 1)) =
        rationalSwap ⟨m, hlt⟩ (incl K n (movedFirst g m)) := by
      rw [movedFirst, dif_pos hlt, rationalSwap_incl]
    set G := incl K n (movedFirst g m) with hGdef
    have hxy : x - y ≠ 0 := ratVar_sub_ne_zero (by omega) (by omega) (by omega)
    have hsum : rationalSwap ⟨m, hlt⟩ (∑ i ∈ Finset.range m, (∏ j ∈ (Finset.range m).erase i,
          (u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)) *
        ((u - 1) * ratVar K n i / (ratVar K n i - x)) * incl K n (movedFirst g i)) =
        ∑ i ∈ Finset.range m, (∏ j ∈ (Finset.range m).erase i,
          (u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)) *
        ((u - 1) * ratVar K n i / (ratVar K n i - y)) * incl K n (movedFirst g i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_mul, map_prod, map_div₀, map_mul, map_sub, map_sub, hu, map_one, hfix i hi,
        hx, rationalSwap_incl, simpleSwap_movedFirst hg hlt hi]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hj
      rw [map_div₀, map_sub, map_sub, map_mul, hu, hfix i hi, hfix j hj.2]
    have hprod : rationalSwap ⟨m, hlt⟩ (∏ j ∈ Finset.range m,
          (u * x - ratVar K n j) / (x - ratVar K n j)) =
        ∏ j ∈ Finset.range m, (u * y - ratVar K n j) / (y - ratVar K n j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [map_div₀, map_sub, map_sub, map_mul, hu, hx, hfix j (Finset.mem_range.1 hj)]
    rw [map_add, map_mul, hprod, hsum, ← hstep, Finset.prod_range_succ, Finset.sum_range_succ,
      show (Finset.range (m + 1)).erase m = Finset.range m by
        ext; simp only [Finset.mem_erase, Finset.mem_range]; omega]
    rw [div_eq_iff hxy, mul_add (x - u * y), mul_add ((1 - u) * x), Finset.mul_sum,
      Finset.mul_sum, add_mul, add_mul, Finset.sum_mul]
    have hyx : y - x ≠ 0 := ratVar_sub_ne_zero (by omega) (by omega) (by omega)
    have hterm : ∀ i ∈ Finset.range m,
        (x - u * y) * ((∏ j ∈ (Finset.range m).erase i,
            (u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)) *
          ((u - 1) * ratVar K n i / (ratVar K n i - y)) * incl K n (movedFirst g i)) -
        (1 - u) * x * ((∏ j ∈ (Finset.range m).erase i,
            (u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)) *
          ((u - 1) * ratVar K n i / (ratVar K n i - x)) * incl K n (movedFirst g i)) =
        (∏ j ∈ (Finset.range (m + 1)).erase i,
            (u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j)) *
          ((u - 1) * ratVar K n i / (ratVar K n i - y)) * incl K n (movedFirst g i) *
            (x - y) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show (Finset.range (m + 1)).erase i = insert m ((Finset.range m).erase i) by
          ext; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ← hxdef]
      have h1 : ratVar K n i - x ≠ 0 := ratVar_sub_ne_zero (by omega) (by omega) (by omega)
      have h2 : ratVar K n i - y ≠ 0 := ratVar_sub_ne_zero (by omega) (by omega) (by omega)
      field_simp
      ring
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hxdef, ← hGdef]
    rw [show (u * y - x) / (y - x) = (x - u * y) / (x - y) by
      rw [div_eq_div_iff hyx hxy]; ring]
    linear_combination
      -((∏ j ∈ Finset.range m, (u * y - ratVar K n j) / (y - ratVar K n j)) *
          incl K n (movedFirst g (m + 1))) * div_mul_cancel₀ (x - u * y) hxy -
        (∏ j ∈ Finset.range m, (u * x - ratVar K n j) / (x - ratVar K n j)) * G *
          div_mul_cancel₀ ((u - 1) * x) hxy

/-- **The symmetrisation of a distinguished variable.** -/
theorem incl_sum_upInv {v : Kˣ} {g : Laurent K n}
    (hg : ∀ j : Fin n, 1 ≤ (j : ℕ) → simpleSwap j g = g) {m : ℕ} (hm : m ≤ n) :
    incl K n (∑ k ∈ Finset.range (m + 1),
        (↑(v ^ k)⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) k)⁻¹).val g) =
      ∑ i ∈ Finset.range (m + 1),
        mixFactor ((↑v⁻¹ : K) ^ 2) m i * incl K n (movedFirst g i) := by
  induction m with
  | zero => simp [Words.up, movedFirst, mixFactor]
  | succ m ih =>
    rw [Finset.sum_range_succ, map_add, ih (by omega), incl_upInv_apply hg hm,
      Finset.sum_range_succ _ (m + 1), add_comm _ (Finset.sum _ _), ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [mixFactor, mixFactor,
        show (Finset.range (m + 1 + 1)).erase i = insert (m + 1) ((Finset.range (m + 1)).erase i) by
          ext; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp)]
      have h2 : ratVar K n i - ratVar K n (m + 1) ≠ 0 :=
        ratVar_sub_ne_zero (by omega) hm (by omega)
      field_simp
      ring
    · rw [mixFactor, show (Finset.range (m + 1 + 1)).erase (m + 1) = Finset.range (m + 1) by
        ext; simp only [Finset.mem_erase, Finset.mem_range]; omega]

end SkeinStructure.Deformation

end
