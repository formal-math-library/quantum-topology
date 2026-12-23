/-
Multiplicative signs of gauge transformations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeGroupValued

/-!
# Multiplicative signs of gauge transformations

A sign of gauge transformations which is multiplicative is constant along smooth families, as a
gauge transformation which avoids `-1` is a square.  On a connected manifold it is therefore a
power of one sign with the degree as exponent.

## Main results

* `FarTopology.InstantonClosed.exists_sq_eq`: square roots.
* `FarTopology.InstantonClosed.exists_eq_zpow_gaugeDegree`: multiplicative signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A gauge transformation which avoids `-1` is a square. -/
theorem exists_sq_eq {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) (h : ∀ x, 1 + k x ≠ 0) :
    ∃ l ∈ gaugeGroup M, l * l = k := by
  have hn : ∀ x, ‖1 + k x‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (h x)
  refine ⟨fun x => ‖1 + k x‖⁻¹ • (1 + k x), ⟨?_, fun x => ?_⟩, funext fun x => ?_⟩
  · have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + k x := contMDiff_const.add hk.1
    have hi : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => ‖1 + k x‖⁻¹ := fun x =>
      ((contDiffAt_norm ℝ (h x)).inv (hn x)).comp_contMDiffAt (f := fun x => 1 + k x) (hv x)
    exact hi.smul hv
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn x)]
  · show ‖1 + k x‖⁻¹ • (1 + k x) * ‖1 + k x‖⁻¹ • (1 + k x) = k x
    have hsq : (1 + k x) * (1 + k x) = (‖1 + k x‖ * ‖1 + k x‖) • k x := by
      have h1 : 1 + k x = k x * star (1 + k x) := by
        rw [star_add, star_one, mul_add, mul_one, mul_star_of_mem_gaugeGroup hk x, add_comm]
      conv_lhs => arg 1; rw [h1]
      rw [mul_assoc, Quaternion.star_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.mul_coe_eq_smul]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul]
    field_simp [hn x]
    simp

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A multiplicative sign is constant along smooth families. -/
theorem sign_eq_of_homotopy {χ : (M → ℍ[ℝ]) → ℤˣ}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ k ∈ gaugeGroup M, χ (g * k) = χ g * χ k) {G : ℝ → M → ℍ[ℝ]}
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × M => G q.1 q.2)
    (hm : ∀ s, G s ∈ gaugeGroup M) (a b : ℝ) : χ (G a) = χ (G b) := by
  refine (IsLocallyConstant.iff_eventually_eq fun s => χ (G s)).2 (fun s₀ => ?_)
    |>.apply_eq_of_preconnectedSpace a b
  have hc : Continuous fun q : ℝ × M => G q.1 q.2 + G s₀ q.2 :=
    hG.continuous.add ((hm s₀).1.continuous.comp continuous_snd)
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ (univ : Set M), G s x + G s₀ x ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    refine hc.continuousAt.eventually_ne ?_
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero fun h0 => by simpa [h0] using (hm s₀).2 x
  filter_upwards [hev] with s hs
  have hk := mul_mem_gaugeGroup (star_mem_gaugeGroup (hm s₀)) (hm s)
  have hne : ∀ x, 1 + star (G s₀ x) * G s x ≠ 0 := fun x h0 => hs x (mem_univ x) <| by
    have h1 := congrArg (G s₀ x * ·) h0
    simp only [mul_add, mul_one, ← mul_assoc, mul_star_of_mem_gaugeGroup (hm s₀) x, one_mul,
      mul_zero] at h1
    rwa [add_comm]
  obtain ⟨l, hl, hll⟩ := exists_sq_eq hk hne
  have he : G s = G s₀ * (l * l) := funext fun x => by
    rw [hll]
    simp [← mul_assoc, mul_star_of_mem_gaugeGroup (hm s₀) x]
  rw [he, hmul _ (hm s₀) _ (mul_mem hl hl), hmul _ hl _ hl, Int.units_mul_self, mul_one]

variable [MeasurableSpace M] [BorelSpace M]

/-- **A multiplicative sign is a power of one sign with the degree as exponent.** -/
theorem exists_eq_zpow_gaugeDegree [ConnectedSpace M] {χ : (M → ℍ[ℝ]) → ℤˣ}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ k ∈ gaugeGroup M, χ (g * k) = χ g * χ k) :
    ∃ μ : ℤˣ, ∀ g ∈ gaugeGroup M, ∀ n : ℤ, gaugeDegree e g = n → χ g = μ ^ n := by
  obtain ⟨c, hc⟩ := exists_eq_zsmul_gaugeDegree e (Φ := fun g => Additive.ofMul (χ g))
    (fun g hg k hk => congrArg Additive.ofMul (hmul g hg k hk))
    fun G hG hm => congrArg Additive.ofMul (sign_eq_of_homotopy hmul hG hm 0 1)
  refine ⟨c.toMul, fun g hg n hn => ?_⟩
  obtain ⟨m, hm, hmc⟩ := hc g hg
  obtain rfl : m = n := by exact_mod_cast hm.symm.trans hn
  exact congrArg Additive.toMul hmc

end FarTopology.InstantonClosed

end
