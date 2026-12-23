/-
The Verlinde numbers as sums over the points of a box.
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Orthogonality
import Canon.Lemmas.Verlinde.KacPeterson

/-!
# Verlinde numbers as sums over a box

The number of level `k` and genus `s + 1` is a sum over the weights of level `k` of powers of the
inverse of the square norm of Weyl's product at `exp (πi/l)`, `l = m (k + h^∨)`.  Each factor
`1 / (z - 1)` is a finite Fourier series at the roots of unity, so that the sum over the weights,
unfolded to one over the weights modulo translations, leaves the integral points of a box that
satisfy congruences modulo `l`.

## Main statements

* `Verlinde.number_eq_sum_box`
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Verlinde

/-- The discrete Fourier expansion of `1 / (z - 1)` at the roots of unity, where the inverse of `0`
is `0`. -/
theorem sum_range_mul_pow_eq_inv {z : ℂ} {l : ℕ} (hz : z ^ l = 1) :
    ∑ a ∈ Finset.range l, (2 * (a : ℂ) + 1 - l) * z ^ a = 2 * l * (z - 1)⁻¹ := by
  rcases eq_or_ne z 1 with rfl | h
  · have : ∀ n : ℕ, ∑ a ∈ Finset.range n, (2 * (a : ℂ) + 1 - l) * 1 ^ a = n * (n - l) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [this, sub_self, sub_self, inv_zero, mul_zero, mul_zero]
  · have : ∀ n : ℕ, (z - 1) ^ 2 * ∑ a ∈ Finset.range n, (2 * (a : ℂ) + 1 - l) * z ^ a =
        2 * (n * z ^ n * (z - 1) - z * (z ^ n - 1)) + (1 - l) * (z ^ n - 1) * (z - 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    have h1 := this l
    rw [hz] at h1
    have h2 := sub_ne_zero.2 h
    rw [eq_mul_inv_iff_mul_eq₀ h2]
    refine mul_left_cancel₀ h2 ?_
    linear_combination h1

variable {I : Type*} [Fintype I] {C : CartanDatum I} {ζ : ℂˣ} {l : ℕ}

/-- The powers of the inverse of the square norm of Weyl's product are exponential sums. -/
theorem mul_inv_qWeylProduct_pow_eq_sum (hC : C.IsFiniteType)
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / l)) (h0 : 0 < l) (s : ℕ) (y : I → ℤ) :
    (2 * l : ℂ) ^ Fintype.card (hC.finite_positiveRoots.toFinset × Bool × Fin s) *
        (C.qWeylProduct ζ y * (starRingEnd ℂ) (C.qWeylProduct ζ y))⁻¹ ^ s =
      ∑ a ∈ Fintype.piFinset fun _ : hC.finite_positiveRoots.toFinset × Bool × Fin s =>
          Finset.range l,
        (∏ j, (2 * (a j : ℂ) + 1 - l)) *
          ((ζ ^ (2 * C.form (fun i => ∑ j : hC.finite_positiveRoots.toFinset × Bool × Fin s,
            (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ)) y) : ℂˣ) : ℂ) := by
  let z : hC.finite_positiveRoots.toFinset × Bool × Fin s → ℂˣ := fun j =>
    ζ ^ (2 * if j.2.1 then C.form j.1 y else -C.form j.1 y)
  have hz : ∀ j, (z j : ℂ) ^ l = 1 := fun j => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Units.val_eq_one,
      zpow_eq_one_iff_dvd hζ h0]
    exact ⟨_, by ring⟩
  have hconj : ∀ n : ℤ, (starRingEnd ℂ) ((ζ ^ n : ℂˣ) : ℂ) = ((ζ ^ (-n) : ℂˣ) : ℂ) := by
    intro n
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_neg, ← inv_zpow,
      hζ, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 2
    simp [neg_div]
  have h1 : (C.qWeylProduct ζ y * (starRingEnd ℂ) (C.qWeylProduct ζ y))⁻¹ ^ s =
      ∏ j, ((z j : ℂ) - 1)⁻¹ := by
    rw [C.qWeylProduct_eq_prod ζ hC, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib,
      ← Finset.prod_pow, ← Finset.prod_coe_sort, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun β _ => ?_
    have huv : ((ζ ^ C.form β y : ℂˣ) : ℂ) * ((ζ ^ (-C.form β y) : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, z, if_true, Bool.false_eq_true, if_false,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul, zpow_add, Units.val_mul]
    rw [← mul_pow, ← mul_inv, map_sub, hconj, hconj, neg_neg]
    congr 2
    linear_combination (1 - ((ζ ^ C.form β y : ℂˣ) : ℂ) * ((ζ ^ (-C.form β y) : ℂˣ) : ℂ)) * huv
  rw [h1, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun j _ => (sum_range_mul_pow_eq_inv (hz j)).symm, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_congr rfl fun j _ => Units.val_pow_eq_pow_val (z j) (a j), ← Units.coe_prod,
    Finset.prod_congr rfl fun j _ => (zpow_natCast (z j) (a j)).symm]
  have hδ : 2 * C.form (fun i => ∑ j : hC.finite_positiveRoots.toFinset × Bool × Fin s,
      (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ)) y =
      ∑ j : hC.finite_positiveRoots.toFinset × Bool × Fin s,
        (2 * if j.2.1 then C.form j.1 y else -C.form j.1 y) * (a j : ℤ) := by
    simp only [form, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [hδ]
  simp only [z, ← zpow_mul]
  exact congrArg Units.val (map_prod (zpowersHom _ ζ) (fun j => Multiplicative.ofAdd
    ((2 * if j.2.1 then C.form j.1 y else -C.form j.1 y) * (a j : ℤ))) _).symm

/-- **The Verlinde numbers as sums over a box**, for genus at least `2`. -/
theorem number_eq_sum_box [DecidableEq I] (hC : C.IsSimple) (k : ℕ) {s : ℕ} (hs : 0 < s) :
    number C k (s + 1) =
      (((C.cartan.det *
          ∏ i, ((C.lacingNumber * (k + C.dualCoxeterNumber) / C.d i : ℕ) : ℚ)) ^ (s + 1) /
        (Nat.card C.weylGroup * (2 * (C.lacingNumber * (k + C.dualCoxeterNumber) : ℕ)) ^
          Fintype.card (hC.1.finite_positiveRoots.toFinset × Bool × Fin s)) *
        ∑ a ∈ Fintype.piFinset fun _ : hC.1.finite_positiveRoots.toFinset × Bool × Fin s =>
            Finset.range (C.lacingNumber * (k + C.dualCoxeterNumber)),
          (if ∀ i, ((C.lacingNumber * (k + C.dualCoxeterNumber) : ℕ) : ℤ) ∣
              ∑ j : hC.1.finite_positiveRoots.toFinset × Bool × Fin s,
                C.d i * (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ) then
            ∏ j, (2 * (a j : ℚ) + 1 - (C.lacingNumber * (k + C.dualCoxeterNumber) : ℕ))
          else 0) : ℚ) : ℂ) := by
  classical
  have hfin := hC.1
  have := hfin.finite_weylGroup
  have hk : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ k
  have hd := AlcoveComplex.d_dvd_lacingNumber_mul (ℓ := k + C.dualCoxeterNumber) hC
  have h0 : 0 < C.lacingNumber * (k + C.dualCoxeterNumber) :=
    Nat.mul_pos hC.2.1.lacingNumber_pos ((Nat.succ_pos _).trans_le hk)
  have hcard := hfin.natCard_quotient_linkageShifts hd h0
  have : Finite ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * (k + C.dualCoxeterNumber))) := by
    refine Nat.finite_of_card_ne_zero fun h => ?_
    rw [h, Nat.cast_zero] at hcard
    refine (mul_pos hfin.det_cartan_pos (Finset.prod_pos fun i _ => ?_)).ne hcard
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd h0 (hd i)) (C.d_pos i)
  let _ : Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * (k + C.dualCoxeterNumber))) :=
    Fintype.ofFinite _
  have hA : ∀ x, x ∈ levelWeights C k ↔ x ∈ C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)) :=
    fun x => by rw [← Finset.mem_coe, coe_levelWeights_eq_alcove hC k]
  set l := C.lacingNumber * (k + C.dualCoxeterNumber)
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  let ζ : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / l)) (Complex.exp_ne_zero _)
  have hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / l) := rfl
  -- the inverse of the square norm of Weyl's product
  let F : (I → ℤ) → ℂ := fun y =>
    (C.qWeylProduct ζ y * (starRingEnd ℂ) (C.qWeylProduct ζ y))⁻¹ ^ s
  have hsum := AlcoveComplex.sum_classes_eq hC hk hA (F := F)
    (fun y t ht => by
      obtain ⟨c, hc, rfl⟩ := (mem_linkageShifts_iff hd).1 ht
      show (C.qWeylProduct ζ _ * _)⁻¹ ^ s = _
      rw [C.qWeylProduct_add_toWeight ζ hfin (by rwa [orderOf_sq_eq hζ h0]) y])
    (fun w hw y => by
      show (C.qWeylProduct ζ _ * _)⁻¹ ^ s = _
      rw [C.qWeylProduct_apply ζ hfin hw, map_mul, map_intCast, mul_mul_mul_comm, ← Int.cast_mul,
        Int.units_coe_mul_self, Int.cast_one, one_mul])
    fun y hy => hfin.isRegularAt_of_qWeylProduct_ne_zero hζ h0 fun h => hy <| by
      simp only [F, h, zero_mul, inv_zero, zero_pow hs.ne']
  have hD : (Nat.card ((I → ℤ) ⧸ C.linkageShifts l) : ℂ) =
      C.cartan.det * ∏ i, ((l / C.d i : ℕ) : ℂ) := by
    rw [← Int.cast_natCast (R := ℂ), hcard]
    push_cast
    rfl
  have hW0 : (Nat.card C.weylGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have htrace : ∀ σ, (projectorTrace C k σ : ℂ) =
      C.qWeylProduct ζ (σ + C.rho) * (starRingEnd ℂ) (C.qWeylProduct ζ (σ + C.rho)) /
        Nat.card ((I → ℤ) ⧸ C.linkageShifts l) := fun σ => by
    rw [projectorTrace_eq_sinWeylProduct hC, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      C.qWeylProduct_eq_sinWeylProduct hfin hζ, hD]
    simp [mul_pow, sq_abs, l]
  have hnum : number C k (s + 1) = (Nat.card ((I → ℤ) ⧸ C.linkageShifts l) : ℂ) ^ s *
      ∑ σ ∈ levelWeights C k, F (σ + C.rho) := by
    rw [LevelWeights.number_eq_sum, Finset.mul_sum, ← Finset.sum_coe_sort (levelWeights C k)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hσ := Complex.ofReal_ne_zero.2 (LevelWeights.projectorTrace_pos C k σ.2).ne'
    rw [pow_succ', mul_inv_cancel_left₀ hσ, htrace, inv_div, div_pow, div_eq_mul_inv, ← inv_pow]
  have hbox : (2 * l : ℂ) ^ Fintype.card (hC.1.finite_positiveRoots.toFinset × Bool × Fin s) *
      ∑ g : (I → ℤ) ⧸ C.linkageShifts l, F g.out =
      Nat.card ((I → ℤ) ⧸ C.linkageShifts l) *
        ∑ a ∈ Fintype.piFinset fun _ : hC.1.finite_positiveRoots.toFinset × Bool × Fin s =>
            Finset.range l,
          if ∀ i, (l : ℤ) ∣ ∑ j : hC.1.finite_positiveRoots.toFinset × Bool × Fin s,
              C.d i * (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ) then
            ∏ j, (2 * (a j : ℂ) + 1 - l) else 0 := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun g _ => mul_inv_qWeylProduct_pow_eq_sum hfin hζ h0 s _,
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : C.toWeight (fun i => ∑ j : hC.1.finite_positiveRoots.toFinset × Bool × Fin s,
        (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ)) ∈ C.linkageShifts l ↔
        ∀ i, (l : ℤ) ∣ ∑ j : hC.1.finite_positiveRoots.toFinset × Bool × Fin s,
          C.d i * (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i) * (a j : ℤ) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [mem_linkageShifts_iff hd]
      refine ⟨fun ⟨c, hc, he⟩ i => ?_, fun h => ⟨_, fun i => (h i).trans (mul_comm _ _).dvd, rfl⟩⟩
      rw [mul_comm, congrFun (hfin.toWeight_injective he) i]
      exact hc i
    rw [← Finset.mul_sum, hfin.sum_zpow_form_eq_ite hζ h0 hd, if_congr hiff rfl rfl, mul_ite,
      mul_zero, mul_ite, mul_zero, mul_comm]
  have hDq : ((C.cartan.det * ∏ i, ((l / C.d i : ℕ) : ℚ) : ℚ) : ℂ) =
      Nat.card ((I → ℤ) ⧸ C.linkageShifts l) := by
    rw [hD, Rat.cast_mul, Rat.cast_intCast, Rat.cast_prod]
    simp only [Rat.cast_natCast]
  rw [hnum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, hDq, Rat.cast_sum]
  simp only [apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_zero]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hW0 (pow_ne_zero _ (mul_ne_zero two_ne_zero hl)))]
  linear_combination (Nat.card ((I → ℤ) ⧸ C.linkageShifts l) : ℂ) ^ s * hbox -
    (Nat.card ((I → ℤ) ⧸ C.linkageShifts l) : ℂ) ^ s * (2 * l : ℂ) ^
      Fintype.card (hC.1.finite_positiveRoots.toFinset × Bool × Fin s) * hsum

end Verlinde
