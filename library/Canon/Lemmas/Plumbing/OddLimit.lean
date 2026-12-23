import Canon.Lemmas.Plumbing.AntiperiodicSum
import Canon.Lemmas.Plumbing.RadialTerm

/-!
# Radial limits of the series of a plumbing with odd determinant

If the determinant of a negative definite plumbing graph is odd, then at every level `k = 2 mod 4`
the series `Ẑ` of every label has a radial limit.  At the root of unity of such a level the terms of
the series change their signs under certain even translations along every axis.

## Main results

* `Plumbing.Graph.exists_tendsto_zhatFunction_of_odd_det`
-/

open Complex Filter Matrix Topology

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s}

/-- **Radial limits of the series of a plumbing with odd determinant**, at the levels that are
`2` modulo `4`. -/
theorem exists_tendsto_zhatFunction_of_odd_det (hneg : Γ.IsNegativeDefinite)
    (hdet : Odd Γ.linkingMatrix.det) {b : Fin s → ℤ} (hb : Γ.IsSpinCLabel b) {k : ℕ}
    (hk : k % 4 = 2) :
    ∃ r : ℂ, Tendsto (fun t : ℝ => Γ.zhatFunction b (1 / (k : ℂ) + t * I)) (𝓝[>] 0) (𝓝 r) := by
  classical
  obtain ⟨m, hkm, hm⟩ : ∃ m : ℤ, (k : ℤ) = 2 * m ∧ Odd m :=
    ⟨k / 2, by omega, by rw [Int.odd_iff]; omega⟩
  have h0 {d : ℤ} (h : Odd d) : d ≠ 0 := fun h0 => by simp [h0] at h
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 (h0 hm)
  have hkC : (k : ℂ) = 2 * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hkm
  -- the terms at the root of unity
  set w : (Fin s → ℤ) → ℂ := fun n =>
    if Γ.SameSpinCLabel b n then cexp (2 * Real.pi * I * (Γ.zhatExponent n : ℂ) / k) else 0
  have hw (v : Fin s) :
      Function.Antiperiodic w (Pi.single v (2 * (Γ.linkingMatrix.det * m))) := fun n => by
    set y := Γ.linkingMatrix.adjugate *ᵥ Pi.single v 1
    have hy : Γ.linkingMatrix *ᵥ y = Pi.single v Γ.linkingMatrix.det := by
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ← Pi.single_smul, smul_eq_mul,
        mul_one]
    have hy2 : Pi.single v (2 * (Γ.linkingMatrix.det * m)) = 2 • Γ.linkingMatrix *ᵥ (m • y) := by
      rw [mulVec_smul, hy, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, mul_comm m]
    have hsame : Γ.SameSpinCLabel b (n + 2 • Γ.linkingMatrix *ᵥ (m • y)) ↔ Γ.SameSpinCLabel b n :=
      ⟨fun ⟨x, hx⟩ => ⟨x - m • y, by rw [mulVec_sub, smul_sub, ← hx]; abel⟩,
        fun ⟨x, hx⟩ => ⟨x + m • y, by rw [mulVec_add, smul_add, ← hx]; abel⟩⟩
    rw [hy2]
    simp only [w, hsame]
    split_ifs with h
    · obtain ⟨x, hx⟩ := h
      have hn : Γ.IsSpinCLabel n := fun i => by
        have h1 := congrFun hx i
        simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
        exact (Int.modEq_iff_dvd.2 ⟨-(Γ.linkingMatrix *ᵥ x) i, by linarith⟩).trans (hb i)
      -- the exponent changes by `m` times an odd number
      obtain ⟨c, hc⟩ : Odd (n ⬝ᵥ y + m * (y ⬝ᵥ Γ.linkingMatrix *ᵥ y)) := by
        obtain ⟨a, ha⟩ := odd_dotProduct_add hn hdet hy
        obtain ⟨m', rfl⟩ := hm
        exact ⟨a + m' * (y ⬝ᵥ Γ.linkingMatrix *ᵥ y), by linear_combination ha⟩
      have hE : Γ.zhatExponent (n + 2 • Γ.linkingMatrix *ᵥ (m • y)) =
          Γ.zhatExponent n - ((m * (2 * c + 1) : ℤ) : ℚ) := by
        rw [zhatExponent_add hneg, ← hc, mulVec_smul, dotProduct_smul, dotProduct_smul,
          smul_dotProduct]
        simp only [smul_eq_mul, mul_add]
      rw [hE, hkC, show 2 * (Real.pi : ℂ) * I * ((Γ.zhatExponent n - ((m * (2 * c + 1) : ℤ) : ℚ) :
        ℚ) : ℂ) / (2 * m) = 2 * Real.pi * I * (Γ.zhatExponent n : ℂ) / (2 * m) -
          (Real.pi * I + c * (2 * Real.pi * I)) by push_cast; field_simp; ring, Complex.exp_sub,
        Complex.exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I]
      ring
    · rw [neg_zero]
  obtain ⟨B, hB⟩ := exists_tendsto_gaussianSum_of_antiperiodic hneg.posDef_real
    (fun v => 2 - (Γ.degree v : ℤ)) (mul_ne_zero (h0 hdet) (h0 hm)) hw
  refine ⟨B, ?_⟩
  have hlim : Tendsto (fun y : ℝ => ((Real.exp (-(2 * Real.pi * y *
      ((-3 * (s : ℝ) - ∑ v, (Γ.weight v : ℝ)) / 4))) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun y : ℝ => Real.sqrt (y / (2 * Real.pi))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact Real.sqrt_pos.2 (by positivity)
  have h1 := hlim.mul (hB.comp hsqrt)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hτ : 0 < (1 / (k : ℂ) + y * I).im := by simp [hy]
  rw [Function.comp_apply, ← tsum_mul_left]
  refine HasSum.tsum_eq (((injective_add_mulVec hneg b).hasSum_iff fun n hn => ?_).1
    ((hasSum_zhatFunction hneg b hτ).1.congr_fun fun x => ?_))
  · have h2 : ¬Γ.SameSpinCLabel b n := fun ⟨x, hx⟩ => hn ⟨x, (sub_eq_iff_eq_add'.1 hx).symm⟩
    simp [w, h2]
  · have h2 : Γ.SameSpinCLabel b (b + 2 • Γ.linkingMatrix *ᵥ x) := ⟨x, by abel⟩
    rw [latticeTerm_eq_mul_gaussian hneg k hy]
    simp only [w, Function.comp_apply, if_pos h2]

end Plumbing.Graph
