/-
The disc and the annulus of one framed leg.
-/
import Canon.Lemmas.TopologicalVertex.FramedLeg
import Canon.Lemmas.TopologicalVertex.OneLeg.PoleBasis

/-!
# The unstable amplitudes of one framed leg

The disc is the coefficient of `(1 - s)^(F m)`, the annulus the sum
`∑_(j=1)^k j a_(k-j) b_(m+j)` of the coefficients `a` of `(1 - s)^(F k)` and `b` of
`(1 - s)^(F m)`.  The sum telescopes, as the exponents are proportional to `k` and `m`.

## Main results

* `TopologicalVertex.OneLeg.coeff_connectedCorrelator_framedLeg_disc`: the disc.
* `TopologicalVertex.OneLeg.coeff_connectedCorrelator_framedLeg_annulus`: the annulus.
-/

noncomputable section

open Filter TopologicalRecursion Homfly.TorusKnot
open scoped Topology Nat

namespace TopologicalVertex.OneLeg

/-- The coefficient of `s^n` of `(1 - s)^a`. -/
def powerCoeff (a : ℂ) (n : ℕ) : ℂ :=
  (∏ t ∈ Finset.range n, ((t : ℂ) - a)) / (n ! : ℂ)

/-- The recursion of the coefficients. -/
theorem succ_mul_powerCoeff (a : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * powerCoeff a (n + 1) = ((n : ℂ) - a) * powerCoeff a n := by
  rw [powerCoeff, powerCoeff, Finset.prod_range_succ, Nat.factorial_succ]
  have : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast
  field_simp

/-- The coefficients of `(1 - s)^a`. -/
theorem coeff_taylorSeries_vPow_zero (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries (vPow 0 a)) = powerCoeff a n := by
  have h : vPow 0 a =ᶠ[𝓝 0] fun s => vPow 0 (a + 1) s / (1 - s) := by
    filter_upwards [eventually_ne_nhds (zero_ne_one' ℂ)] with s hs
    have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 hs.symm
    simp only [vPow, vLog, zero_mul, sub_zero, Complex.log_one]
    rw [add_mul, one_mul, Complex.exp_add, Complex.exp_log h1]
    field_simp
  rw [taylorSeries_congr h, coeff_taylorSeries_vPow_div, powerCoeff, Finset.prod_Ico_eq_prod_range]
  refine congrArg (· / _) (Finset.prod_congr (by simp) fun t _ => ?_)
  push_cast
  ring

/-- The residue that reads off a coefficient of `(1 - s)^a`. -/
theorem residue_vPow_zero_mul_inv_zpow (a : ℂ) (n : ℕ) :
    residue (fun s => vPow 0 a s * (s ^ ((n : ℤ) + 1))⁻¹) 0 = powerCoeff a n := by
  rw [residue_mul_inv_zpow (analyticAt_vPow 0 a), if_pos (by omega), Int.toNat_natCast,
    coeff_taylorSeries_vPow_zero]

/-- At a multiple of the index the coefficient is the disc factor. -/
theorem powerCoeff_mul_self (F : ℂ) {m : ℕ} (hm : 0 < m) :
    powerCoeff (F * m) m = -F * discCoeff F m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [powerCoeff, discCoeff, Finset.prod_range_succ', Nat.add_sub_cancel,
    Finset.prod_Ico_eq_prod_range, Nat.factorial_succ, Nat.add_sub_cancel]
  have : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [Finset.prod_congr rfl (fun t _ => show ((t + 1 : ℕ) : ℂ) - F * (n + 1 : ℕ) =
    ((1 + t : ℕ) : ℂ) - F * (n + 1 : ℕ) by rw [Nat.add_comm])]
  push_cast
  field_simp
  ring

/-- **The telescoping sum of the annulus.** -/
theorem sum_mul_powerCoeff_mul_powerCoeff (F : ℂ) (k m : ℕ) :
    F * ((m : ℂ) + k) *
        ∑ i ∈ Finset.range k,
          ((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1)) * powerCoeff (F * m) (m + (i + 1)) =
      -((k : ℂ) * powerCoeff (F * k) k *
        (((m : ℂ) + 1) * powerCoeff (F * m) (m + 1))) := by
  set G : ℕ → ℂ := fun j => ((k : ℂ) - j) * powerCoeff (F * k) (k - j) *
    (((m : ℂ) + j + 1) * powerCoeff (F * m) (m + j + 1)) with hG
  have hstep : ∀ i < k, F * ((m : ℂ) + k) *
      (((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1)) * powerCoeff (F * m) (m + (i + 1))) =
      G (i + 1) - G i := fun i hi => by
    obtain ⟨p, rfl⟩ : ∃ p, k = p + i + 1 := ⟨k - (i + 1), by omega⟩
    have e1 := succ_mul_powerCoeff (F * (p + i + 1 : ℕ)) p
    have e2 := succ_mul_powerCoeff (F * m) (m + i + 1)
    simp only [hG, show p + i + 1 - (i + 1) = p by omega, show p + i + 1 - i = p + 1 by omega,
      show m + (i + 1) = m + i + 1 by omega]
    push_cast at e1 e2 ⊢
    linear_combination ((m : ℂ) + i + 1) * powerCoeff (F * m) (m + i + 1) * e1 -
      (p : ℂ) * powerCoeff (F * (p + i + 1)) p * e2
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.1 hi),
    Finset.sum_range_sub]
  simp [hG]

/-- The coefficient of an amplitude is an expansion coefficient. -/
theorem coeff_connectedCorrelator_framedLeg_eq {f : ℂ} (hf : f ≠ 0) (g : ℕ) {h : ℕ}
    (w : Fin (h + 1) → ℕ+) :
    (connectedCorrelator (framedLeg f) w).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) =
      expansionCoeff f 1 0 g (w 0 : ℕ) (List.ofFn (Fin.tail w)) := by
  obtain ⟨w₀, w, rfl⟩ : ∃ (w₀ : ℕ+) (v : Fin h → ℕ+), w = Fin.cons w₀ v :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [coeff_connectedCorrelator_eq_mul, coeff_orderedCorrelator_framedLeg hf, ← mul_assoc,
    ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 (PNat.ne_zero _)), one_mul,
    Fin.cons_zero, Fin.tail_cons]

variable {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) {σ : ℂ → ℂ → ℂ}
  (hσ : IsDeckInvolution (framedDx F) (framedBranchPoint F) (σ (framedBranchPoint F)))

include hF in
/-- **The disc.** -/
theorem coeff_connectedCorrelator_framedLeg_disc (w : Fin 1 → ℕ+) :
    (connectedCorrelator (framedLeg F) w).coeff (-1) = -discCoeff F (w 0) / ((w 0 : ℕ) : ℂ) := by
  have h := coeff_connectedCorrelator_framedLeg_eq hF 0 w
  rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (0 + 1 : ℕ) = -1 by norm_num] at h
  rw [h, List.ofFn_zero,
    expansionCoeff_one_point hF 1 0 (m := ((w 0 : ℕ) : ℤ)) (by exact_mod_cast (w 0).pos),
    Int.cast_natCast, residue_vPow_zero_mul_inv_zpow, powerCoeff_mul_self F (w 0).pos]
  field_simp

include hF hF1 hσ in
/-- **The annulus.** -/
theorem coeff_connectedCorrelator_framedLeg_annulus (w : Fin 2 → ℕ+) :
    (connectedCorrelator (framedLeg F) w).coeff 0 =
      F * (F - 1) * ((w 0 : ℕ) : ℂ) * ((w 1 : ℕ) : ℂ) * discCoeff F (w 0) * discCoeff F (w 1) /
        (((w 0 : ℕ) : ℂ) + ((w 1 : ℕ) : ℂ)) := by
  set m := (w 0 : ℕ) with hm
  set k := (w 1 : ℕ) with hk
  have hm0 : 0 < m := (w 0).pos
  have hk0 : 0 < k := (w 1).pos
  set ρ := zetaCoord F 0 with hρ
  have hρa : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord F 0
  have hinv : ∀ i : ℕ, (fun z => (ρ z ^ k)⁻¹ * (z - 0) ^ i) =ᶠ[𝓝[≠] 0]
      fun z => vPow 0 (F * k) z * (z ^ ((k : ℤ) - i))⁻¹ := fun i => by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [hρ, zetaCoord, mul_pow, mul_inv, sub_zero, zpow_sub₀ hz, zpow_natCast, zpow_natCast,
      inv_div, vPow, vPow, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show -((k : ℕ) * (-F * vLog 0 z)) = F * k * vLog 0 z by ring]
    field_simp
  have hzero : ∀ i, k ≤ i → residue (fun z => (ρ z ^ k)⁻¹ * (z - 0) ^ i) 0 = 0 := fun i hi => by
    rw [residue_congr (hinv i), show (k : ℤ) - i = ((k : ℤ) - i - 1) + 1 by ring,
      residue_mul_inv_zpow (analyticAt_vPow 0 _), if_neg (by omega)]
  have hr : ∀ i < k, residue (fun z => (ρ z ^ k)⁻¹ * (z - 0) ^ i) 0 =
      powerCoeff (F * k) (k - (i + 1)) := fun i hi => by
    rw [residue_congr (hinv i), show (k : ℤ) - i = ((k - (i + 1) : ℕ) : ℤ) + 1 by omega,
      residue_vPow_zero_mul_inv_zpow]
  have he : coordTest ρ k = fun z =>
      -∑ i ∈ Finset.range k, powerCoeff (F * k) (k - (i + 1)) * z⁻¹ ^ (i + 1) := by
    funext z
    rw [coordTest, principalPart_eq_sum (N := k) hzero, neg_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hr i (Finset.mem_range.1 hi)]
    simp [div_eq_mul_inv, inv_pow]
  have hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      deriv (coordTest ρ k) s * (s ^ ((m : ℤ)))⁻¹ * vPow 0 (F * m) s =
        ∑ i ∈ Finset.range k, (((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1))) *
          (vPow 0 (F * m) s * (s ^ (((m + (i + 1) : ℕ) : ℤ) + 1))⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have h1 := (HasDerivAt.fun_sum (u := Finset.range k) fun i _ =>
      (((hasDerivAt_inv hs).fun_pow (i + 1)).const_mul (powerCoeff (F * k) (k - (i + 1))))).fun_neg
    rw [he, h1.deriv, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel, zpow_add₀ hs, zpow_one, zpow_natCast, zpow_natCast, pow_add s m,
      pow_succ s i, inv_pow]
    field_simp
    push_cast
    ring
  have hS := framedCurveSetting hF hF1 hσ
  have hc := (hS.exists_annulusFunction (w 1)).2.2.2 (m : ℤ)
  have h := coeff_connectedCorrelator_framedLeg_eq hF 0 w
  rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (1 + 1 : ℕ) = 0 by norm_num] at h
  have hmer : ∀ (c : ℂ) (a : ℤ),
      MeromorphicAt (fun s : ℂ => c * (vPow 0 (F * m) s * (s ^ a)⁻¹)) 0 := fun c a =>
    (MeromorphicAt.const c 0).fun_mul
      ((analyticAt_vPow 0 _).meromorphicAt.fun_mul ((MeromorphicAt.id 0).fun_zpow a).fun_inv)
  rw [h, show List.ofFn (Fin.tail w) = [w 1] from rfl, ← hm, ← hc, zetaCoeff, ← hρ, ← hk,
    Int.cast_natCast, residue_congr hd,
    residue_sum _ (F := fun (i : ℕ) s => (((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1))) *
      (vPow 0 (F * m) s * (s ^ (((m + (i + 1) : ℕ) : ℤ) + 1))⁻¹)) fun i _ => hmer _ _]
  have hterm : ∀ i ∈ Finset.range k,
      residue (fun s => (((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1))) *
        (vPow 0 (F * m) s * (s ^ (((m + (i + 1) : ℕ) : ℤ) + 1))⁻¹)) 0 =
      ((i : ℂ) + 1) * powerCoeff (F * k) (k - (i + 1)) * powerCoeff (F * m) (m + (i + 1)) :=
    fun i _ => by
      have hmer' : MeromorphicAt
          (fun s : ℂ => vPow 0 (F * m) s * (s ^ (((m + (i + 1) : ℕ) : ℤ) + 1))⁻¹) 0 :=
        (analyticAt_vPow 0 _).meromorphicAt.fun_mul ((MeromorphicAt.id 0).fun_zpow _).fun_inv
      rw [residue_const_mul hmer', residue_vPow_zero_mul_inv_zpow]
  rw [Finset.sum_congr rfl hterm]
  have hsum := sum_mul_powerCoeff_mul_powerCoeff F k m
  have e1 := succ_mul_powerCoeff (F * m) m
  rw [e1, powerCoeff_mul_self F hk0, powerCoeff_mul_self F hm0] at hsum
  have hne : ((m : ℂ) + k) ≠ 0 := by exact_mod_cast (by omega : m + k ≠ 0)
  rw [eq_div_iff hne]
  refine mul_left_cancel₀ hF ?_
  linear_combination hsum

end TopologicalVertex.OneLeg
