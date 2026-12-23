/-
The potential of a polynomial with one root near a point and a radial vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileBounds

/-!
# The potential near a simple root

Near a point let a polynomial have at most one root, in comparison with lengths `ρ⁻¹`. Then its
potential is that of a radial vortex, up to a bounded function.

## Main result

* `SeibergWitten.VortexEnd.exists_abs_sub_potential_le`.
-/

open Complex Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The product of the distances in lengths `ρ⁻¹`, if all points but one are far away. -/
theorem exists_prod_one_add_le (m : ℕ) (K : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ h : ℝ) (r : Fin m → ℝ) (i : Fin m), 1 ≤ ρ → d ≤ h → h ≤ K →
      (∀ j, 0 ≤ r j ∧ r j ≤ K) → c ≤ ∏ j ∈ Finset.univ.erase i, r j →
      ρ * h * ∏ j, (1 + ρ * r j) ≤ M * (ρ ^ m * (1 + ρ * (h * ∏ j, r j))) ∧
        ρ ^ m * (1 + ρ * (h * ∏ j, r j)) ≤ M * (ρ * h * ∏ j, (1 + ρ * r j)) := by
  set L := 1 + |K| with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg K)
  have hL0 : 0 < L := by positivity
  refine ⟨L ^ m * (L + 1 / c) + L ^ (m + 1) / (d * c), by positivity,
    fun ρ h r i hρ hh hhK hr hcr => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hh0 : 0 < h := hd.trans_le hh
  have hKL : K ≤ L := (le_abs_self K).trans (by linarith)
  have hm : (Finset.univ.erase i).card + 1 = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.sub_add_cancel i.pos]
  set A := ∏ j ∈ Finset.univ.erase i, r j with hA
  set B := ∏ j ∈ Finset.univ.erase i, (1 + ρ * r j) with hB
  have hA1 : A ≤ L ^ m := by
    refine (Finset.prod_le_prod (fun j _ => (hr j).1) fun j _ => (hr j).2.trans hKL).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hL1 (by omega)
  have hB1 : ρ * B ≤ ρ ^ m * L ^ m := by
    have h1 : B ≤ (ρ * L) ^ (Finset.univ.erase i).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun j _ => ?_) fun j _ => ?_
      · have := mul_nonneg hρ0.le (hr j).1
        linarith
      · have := mul_le_mul_of_nonneg_left ((hr j).2.trans (le_abs_self K)) hρ0.le
        rw [hL, mul_add]
        linarith
    calc ρ * B ≤ ρ * (ρ * L) ^ (Finset.univ.erase i).card := mul_le_mul_of_nonneg_left h1 hρ0.le
      _ = ρ ^ ((Finset.univ.erase i).card + 1) * L ^ (Finset.univ.erase i).card := by
        rw [mul_pow, ← mul_assoc, ← pow_succ']
      _ ≤ ρ ^ m * L ^ m := by
        rw [hm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  have hB2 : ρ ^ m * c ≤ ρ * B := by
    have h1 : ρ ^ (Finset.univ.erase i).card * A ≤ B := by
      rw [hA, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => mul_nonneg hρ0.le (hr j).1) fun j _ => by linarith
    calc ρ ^ m * c ≤ ρ ^ m * A := by gcongr
      _ = ρ * (ρ ^ (Finset.univ.erase i).card * A) := by
        rw [← mul_assoc, ← pow_succ', hm]
      _ ≤ ρ * B := by gcongr
  have h1 : ∏ j, r j = r i * A := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ∏ j, (1 + ρ * r j) = (1 + ρ * r i) * B :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hri := (hr i).1
  have hA0 : 0 < A := hc.trans_le hcr
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun j _ => by
    have := mul_nonneg hρ0.le (hr j).1
    linarith
  rw [h1, h2]
  constructor
  · calc ρ * h * ((1 + ρ * r i) * B) = h * (1 + ρ * r i) * (ρ * B) := by ring
      _ ≤ (L + 1 / c) * (1 + ρ * (h * (r i * A))) * (ρ ^ m * L ^ m) := by
        refine mul_le_mul ?_ hB1 (mul_nonneg hρ0.le hB0) (by positivity)
        have h3 : ρ * (h * r i) ≤ 1 / c * (ρ * (h * (r i * A))) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
          calc ρ * (h * r i) * c ≤ ρ * (h * r i) * A := by gcongr
            _ = _ := by ring
        have h4 : 0 ≤ L * (ρ * (h * (r i * A))) := by positivity
        have h5 : 0 ≤ 1 / c := by positivity
        linarith
      _ = L ^ m * (L + 1 / c) * (ρ ^ m * (1 + ρ * (h * (r i * A)))) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · calc ρ ^ m * (1 + ρ * (h * (r i * A))) ≤ ρ ^ m * (L ^ (m + 1) * (1 + ρ * r i)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : ρ * (h * (r i * A)) ≤ ρ * (L * (r i * L ^ m)) := by
            gcongr
            exact hhK.trans hKL
          have h4 : 1 ≤ L ^ (m + 1) := one_le_pow₀ hL1
          calc 1 + ρ * (h * (r i * A)) ≤ L ^ (m + 1) + ρ * (L * (r i * L ^ m)) := add_le_add h4 h3
            _ = L ^ (m + 1) * (1 + ρ * r i) := by ring
      _ = L ^ (m + 1) / (d * c) * (d * (1 + ρ * r i) * (ρ ^ m * c)) := by
        field_simp
      _ ≤ L ^ (m + 1) / (d * c) * (h * (1 + ρ * r i) * (ρ * B)) := by gcongr
      _ = L ^ (m + 1) / (d * c) * (ρ * h * ((1 + ρ * r i) * B)) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- **The potential of a section** which has a simple zero near a point and no others. -/
theorem exists_abs_sub_potential_le {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f) (hκ : 0 < κ) (m : ℕ)
    (K : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ M : ℝ, ∀ (ρ h : ℝ) (a : Fin m → ℂ) (z : ℂ) (i : Fin m), 1 ≤ ρ → d ≤ h → h ≤ K →
      (∀ j, ‖z - a j‖ ≤ K) → c ≤ ∏ j ∈ Finset.univ.erase i, ‖z - a j‖ →
      |(1 - m) * Real.log ρ + Real.log h + f (ρ * (h * ∏ j, ‖z - a j‖) : ℝ) -
        potential κ (∏ j, (X - C (ρ * a j))) (ρ * z)| ≤ M := by
  obtain ⟨M, hM, h1⟩ := exists_prod_one_add_le m K hc hd
  obtain ⟨L, δ, hL⟩ := hf.exists_radialBounds hκ
  obtain ⟨N, hN⟩ := exists_exp_potential_le hκ m
  refine ⟨Real.log (M * L * N), fun ρ h a z i hρ hh hhK hr hcr => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hh0 : 0 < h := hd.trans_le hh
  obtain ⟨h3, h4⟩ := h1 ρ h (fun j => ‖z - a j‖) i hρ hh hhK (fun j => ⟨norm_nonneg _, hr j⟩) hcr
  set x := ρ * (h * ∏ j, ‖z - a j‖) with hx
  have hx0 : 0 ≤ x := by positivity
  have h5 := hL.mul_exp_le x hx0
  have h6 : 1 ≤ L * (Real.exp (f x) * (1 + x)) := by
    have h6 := mul_le_mul_of_nonneg_left (hL.exp_neg_le x hx0) (Real.exp_pos (f x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
    linarith
  have hL0 : 0 < L := one_pos.trans_le hL.one_le
  rw [mul_comm] at h5
  obtain ⟨h7, h8⟩ := hN (fun j => ρ * a j) (ρ * z)
  have h9 (j : Fin m) : ‖ρ * z - ρ * a j‖ = ρ * ‖z - a j‖ := by
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
  simp only [h9] at h7 h8
  set p := potential κ (∏ j, (X - C (ρ * a j))) (ρ * z)
  set q := ∏ j, (1 + ρ * ‖z - a j‖)
  have hq : 0 < q := Finset.prod_pos fun j _ => by positivity
  have h10 : Real.exp ((1 - m) * Real.log ρ + Real.log h + f x) =
      ρ * h / ρ ^ m * Real.exp (f x) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hh0, sub_mul, one_mul, Real.exp_sub,
      Real.exp_log hρ0, ← Real.log_pow, Real.exp_log (by positivity)]
    ring
  have hρm : 0 < ρ ^ m := by positivity
  have hp := Real.exp_pos p
  have hf0 := Real.exp_pos (f x)
  have hN0 : 0 < N := pos_of_mul_pos_left (one_pos.trans_le h7) (by positivity)
  have h11 : Real.exp ((1 - m) * Real.log ρ + Real.log h + f x - p) ≤ M * L * N := by
    rw [Real.exp_sub, div_le_iff₀ hp, h10, div_mul_eq_mul_div, div_le_iff₀ hρm]
    calc ρ * h * Real.exp (f x) ≤ ρ * h * Real.exp (f x) * (N * (Real.exp p * q)) :=
          le_mul_of_one_le_right (by positivity) h7
      _ = N * Real.exp p * Real.exp (f x) * (ρ * h * q) := by ring
      _ ≤ N * Real.exp p * Real.exp (f x) * (M * (ρ ^ m * (1 + x))) := by gcongr
      _ = N * Real.exp p * M * ρ ^ m * (Real.exp (f x) * (1 + x)) := by ring
      _ ≤ N * Real.exp p * M * ρ ^ m * L := by gcongr
      _ = _ := by ring
  have h12 : Real.exp (-((1 - m) * Real.log ρ + Real.log h + f x - p)) ≤ M * L * N := by
    rw [neg_sub, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), h10]
    refine le_of_mul_le_mul_right ?_ hρm
    calc Real.exp p * ρ ^ m ≤ Real.exp p * ρ ^ m * (L * (Real.exp (f x) * (1 + x))) :=
          le_mul_of_one_le_right (by positivity) h6
      _ = Real.exp p * L * Real.exp (f x) * (ρ ^ m * (1 + x)) := by ring
      _ ≤ Real.exp p * L * Real.exp (f x) * (M * (ρ * h * q)) := by gcongr
      _ = L * M * ρ * h * Real.exp (f x) * (Real.exp p * q) := by ring
      _ ≤ L * M * ρ * h * Real.exp (f x) * N := by gcongr
      _ = _ := by field_simp
  have h13 : 0 < M * L * N := (Real.exp_pos _).trans_le h11
  exact abs_le'.2 ⟨(Real.le_log_iff_exp_le h13).2 h11, (Real.le_log_iff_exp_le h13).2 h12⟩

end SeibergWitten.VortexEnd
