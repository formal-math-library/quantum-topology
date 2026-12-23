/-
The flow of a conic Hamiltonian on the non-zero covectors of a Euclidean space.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConicHamiltonian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution

/-!
# Flows of conic Hamiltonians

Hamilton's equations of a conic Hamiltonian have a flow for all times on the non-zero covectors.
It comes from a flow on the unit covectors, where the equations have compact support, and a
positive factor.

## Main results

* `MicrolocalSheaf.IsConicHamiltonian.exists_flow`: the flow.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : ℝ × E × E → ℝ}

/-- The flow on the unit covectors: the point `Θ s t y` is where the projected equations carry the
point `y` of the time `s` at the time `t`, and `L s t y` is the logarithm of the factor by which
the covector grows. -/
theorem IsConicHamiltonian.exists_unitFlow (h : IsConicHamiltonian H) :
    ∃ (Θ : ℝ → ℝ → E × E → E × E) (L : ℝ → ℝ → E × E → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × E × E => Θ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × E × E => L p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s s y = y) ∧ (∀ s y, L s s y = 0) ∧
      (∀ r s t y, Θ s t (Θ r s y) = Θ r t y) ∧
      (∀ r s t y, L r s y + L s t (Θ r s y) = L r t y) ∧
      (∀ s t y, ‖(Θ s t y).2‖ = ‖y.2‖) ∧
      ∀ s t y, ‖y.2‖ = 1 →
        HasDerivAt (fun r => Θ s r y) (gradFib H (t, Θ s t y), -gradBase H (t, Θ s t y) -
          ⟪(Θ s t y).2, -gradBase H (t, Θ s t y)⟫ • (Θ s t y).2) t ∧
        HasDerivAt (fun r => L s r y) ⟪(Θ s t y).2, -gradBase H (t, Θ s t y)⟫ t := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := SeidelSmith.exists_cutoff (V := E) (U := {n | n ≠ 0})
    (K := sphere 0 1) isOpen_ne (isCompact_sphere 0 1)
    fun n hn => ne_zero_of_mem_unit_sphere (⟨n, hn⟩ : sphere (0 : E) 1)
  obtain ⟨R, hR⟩ := h.exists_radius_grad
  have hu : ∀ n : E, ‖n‖ = 1 → χ n = 1 := fun n hn =>
    hχ1.self_of_nhdsSet n (mem_sphere_zero_iff_norm.2 hn)
  -- the function that cuts off the zero covectors
  let ψ : ℝ × E × E → ℝ := fun q => χ q.2.2
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_snd.comp contDiff_snd)
  have hψs : tsupport ψ ⊆ {q | q.2.2 ≠ 0} :=
    (tsupport_comp_subset_preimage χ (continuous_snd.comp continuous_snd)).trans
      fun q hq => hχs hq
  let A : ℝ × E × E → E := gradFib H
  let B : ℝ × E × E → E := fun q => -gradBase H q
  have hB : ContDiffOn ℝ ∞ B {q | q.2.2 ≠ 0} := h.contDiffOn_gradBase.neg
  have hn : ContDiffOn ℝ ∞ (fun q : ℝ × E × E => q.2.2) {q | q.2.2 ≠ 0} :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  let W : ℝ × E × E → E × E := fun q =>
    (A q, B q - (⟪q.2.2, B q⟫ / ‖q.2.2‖ ^ 2) • q.2.2)
  have hW : ContDiffOn ℝ ∞ W {q | q.2.2 ≠ 0} :=
    h.contDiffOn_gradFib.prodMk (hB.sub (((hn.inner ℝ hB).div (hn.norm_sq ℝ)
      fun q hq => pow_ne_zero 2 (norm_ne_zero_iff.2 hq)).smul hn))
  let Y : ℝ × E × E → E × E := fun q => ψ q • W q
  have hY : ContDiff ℝ ∞ Y :=
    SeidelSmith.contDiff_smul_of_tsupport_subset isOpen_covector_ne_zero hψ hψs hW
  let μ : ℝ × E × E → ℝ := fun q => ψ q • ⟪q.2.2, B q⟫
  have hμ : ContDiff ℝ ∞ μ :=
    SeidelSmith.contDiff_smul_of_tsupport_subset isOpen_covector_ne_zero hψ hψs (hn.inner ℝ hB)
  obtain ⟨Θ, hΘ, h1, h2, h3⟩ := SeidelSmith.exists_evolution hY
    ((isCompact_closedBall (0 : E) R).prod hχc) fun s y hy => by
      by_cases hy1 : ‖y.1‖ ≤ R
      · have h4 : y.2 ∉ tsupport χ := fun h5 => hy ⟨mem_closedBall_zero_iff.2 hy1, h5⟩
        simp only [Y, ψ, image_eq_zero_of_notMem_tsupport h4, zero_smul]
      · obtain ⟨h4, h5⟩ := hR s y.1 y.2 (not_le.1 hy1)
        simp [Y, W, A, B, h4, h5]
  -- the norm of the covector is constant
  have hnorm : ∀ s t y, ‖(Θ s t y).2‖ = ‖y.2‖ := fun s t y => by
    have h4 : ∀ r, HasDerivAt (fun r => ‖(Θ s r y).2‖ ^ 2) 0 r := fun r => by
      have h5 := ((h2 s r y).hasFDerivAt.snd).hasDerivAt.norm_sq
      refine h5.congr_deriv ?_
      set n := (Θ s r y).2 with hn
      have h6 : ⟪n, (Y (r, Θ s r y)).2⟫ = 0 := by
        simp only [Y, W, Prod.smul_snd, real_inner_smul_right, inner_sub_right, ← hn,
          real_inner_self_eq_norm_sq]
        by_cases h7 : n = 0
        · simp [h7]
        · rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h7)), sub_self, mul_zero]
      simpa using h6
    have h8 := is_const_of_deriv_eq_zero (fun r => (h4 r).differentiableAt)
      (fun r => (h4 r).deriv) t s
    rw [h1] at h8
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h8
  let L : ℝ → ℝ → E × E → ℝ := fun s t y => ∫ r in s..t, μ (r, Θ s r y)
  have hc : ∀ s y, Continuous fun r => μ (r, Θ s r y) := fun s y =>
    hμ.continuous.comp (continuous_id.prodMk (hΘ.continuous.comp
      (f := fun r : ℝ => (s, r, y)) (by fun_prop)))
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ × E × E => L p.1 p.2.1 p.2.2 :=
    SeidelSmith.Transport.contDiff_integral_ends
      (f := fun p : (ℝ × ℝ × E × E) × ℝ => μ (p.2, Θ p.1.1 p.2 p.1.2.2)) (r := fun p => p.1)
      (s := fun p => p.2.1)
      (hμ.comp (contDiff_snd.prodMk (hΘ.comp
        (f := fun p : (ℝ × ℝ × E × E) × ℝ => (p.1.1, p.2, p.1.2.2)) (by fun_prop))))
      (by fun_prop) (by fun_prop)
  refine ⟨Θ, L, hΘ, hL, h1, fun s y => intervalIntegral.integral_same, h3, fun r s t y => ?_,
    hnorm, fun s t y hy => ?_⟩
  · simp only [L, h3]
    exact intervalIntegral.integral_add_adjacent_intervals ((hc r y).intervalIntegrable _ _)
      ((hc r y).intervalIntegrable _ _)
  · have h4 : ‖(Θ s t y).2‖ = 1 := (hnorm s t y).trans hy
    constructor
    · refine (h2 s t y).congr_deriv ?_
      simp only [Y, ψ, W, hu _ h4, one_smul, h4, one_pow, div_one, A, B]
    · refine ((hc s y).integral_hasStrictDerivAt s t).hasDerivAt.congr_deriv ?_
      simp only [μ, ψ, hu _ h4, one_smul, B]

/-- **The flow of a conic Hamiltonian.**  The covector `F s t z` is where Hamilton's equations carry
the non-zero covector `z` of the time `s` at the time `t`. -/
theorem IsConicHamiltonian.exists_flow (h : IsConicHamiltonian H) :
    ∃ F : ℝ → ℝ → E × E → E × E,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × E => F q.1 q.2.1 q.2.2) {q | q.2.2.2 ≠ 0} ∧
      (∀ s z, z.2 ≠ 0 → F s s z = z) ∧ (∀ s t z, z.2 ≠ 0 → (F s t z).2 ≠ 0) ∧
      (∀ r s t z, z.2 ≠ 0 → F s t (F r s z) = F r t z) ∧
      (∀ s t z, z.2 ≠ 0 → ∀ c : ℝ, 0 < c →
        F s t (z.1, c • z.2) = ((F s t z).1, c • (F s t z).2)) ∧
      ∀ s t z, z.2 ≠ 0 → HasDerivAt (fun r => F s r z)
        (gradFib H (t, F s t z), -gradBase H (t, F s t z)) t := by
  obtain ⟨Θ, L, hΘ, hL, hΘ0, hL0, hΘa, hLa, hn, hd⟩ := h.exists_unitFlow
  let u : E × E → E × E := fun z => (z.1, direction z.2)
  have hu : ∀ z : E × E, z.2 ≠ 0 → ‖(u z).2‖ = 1 := fun z hz => norm_direction hz
  let c : ℝ → ℝ → E × E → ℝ := fun s t z => ‖z.2‖ * Real.exp (L s t (u z))
  have hc : ∀ s t (z : E × E), z.2 ≠ 0 → 0 < c s t z := fun s t z hz =>
    mul_pos (norm_pos_iff.2 hz) (Real.exp_pos _)
  let F : ℝ → ℝ → E × E → E × E := fun s t z =>
    ((Θ s t (u z)).1, c s t z • (Θ s t (u z)).2)
  have hnF : ∀ s t (z : E × E), z.2 ≠ 0 → ‖(Θ s t (u z)).2‖ = 1 := fun s t z hz =>
    (hn s t (u z)).trans (hu z hz)
  have hFn : ∀ s t (z : E × E), z.2 ≠ 0 → (Θ s t (u z)).2 ≠ 0 := fun s t z hz =>
    norm_ne_zero_iff.1 (by rw [hnF s t z hz]; exact one_ne_zero)
  have huF : ∀ s t (z : E × E), z.2 ≠ 0 → u (F s t z) = Θ s t (u z) := fun s t z hz => by
    refine Prod.ext rfl ?_
    change direction (c s t z • (Θ s t (u z)).2) = (Θ s t (u z)).2
    rw [direction_smul (hc s t z hz), direction, hnF s t z hz, inv_one, one_smul]
  have hns : ∀ s t (z : E × E), z.2 ≠ 0 → ‖(F s t z).2‖ = c s t z := fun s t z hz => by
    change ‖c s t z • (Θ s t (u z)).2‖ = _
    rw [norm_smul, hnF s t z hz, mul_one, Real.norm_of_nonneg (hc s t z hz).le]
  refine ⟨F, ?_, fun s z hz => ?_, fun s t z hz => smul_ne_zero (hc s t z hz).ne' (hFn s t z hz),
    fun r s t z hz => ?_, fun s t z hz a ha => ?_, fun s t z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × E => (q.1, q.2.1, u q.2.2))
        {q | q.2.2.2 ≠ 0} := fun q hq =>
      (contDiffAt_fst.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
        ((contDiffAt_fst.comp q (contDiffAt_snd.comp q contDiffAt_snd)).prodMk
          ((contDiffAt_direction hq).comp q (contDiffAt_snd.comp q
            (contDiffAt_snd.comp q contDiffAt_snd)))))).contDiffWithinAt
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × E => ‖q.2.2.2‖) {q | q.2.2.2 ≠ 0} := fun q hq =>
      (ContDiffAt.norm ℝ (contDiffAt_snd.comp q (contDiffAt_snd.comp q contDiffAt_snd))
        hq).contDiffWithinAt
    exact (hΘ.comp_contDiffOn h1).fst.prodMk
      ((h2.mul (hL.comp_contDiffOn h1).exp).smul (hΘ.comp_contDiffOn h1).snd)
  · refine Prod.ext (by simp [F, hΘ0, u]) ?_
    simp only [F, c, hΘ0, hL0, Real.exp_zero, mul_one, u]
    exact norm_smul_direction z.2
  · have h1 : c s t (F r s z) = c r t z := by
      change ‖(F r s z).2‖ * Real.exp (L s t (u (F r s z))) = _
      rw [hns r s z hz, huF r s z hz]
      change ‖z.2‖ * Real.exp (L r s (u z)) * _ = ‖z.2‖ * Real.exp (L r t (u z))
      rw [mul_assoc, ← Real.exp_add, hLa]
    change ((Θ s t (u (F r s z))).1, c s t (F r s z) • (Θ s t (u (F r s z))).2) = _
    rw [h1, huF r s z hz, hΘa]
  · have h1 : u (z.1, a • z.2) = u z := Prod.ext rfl (direction_smul ha z.2)
    change ((Θ s t (u (z.1, a • z.2))).1,
      (‖a • z.2‖ * Real.exp (L s t (u (z.1, a • z.2)))) • (Θ s t (u (z.1, a • z.2))).2) = _
    rw [h1, norm_smul, Real.norm_of_nonneg ha.le, mul_assoc, mul_smul]
  · obtain ⟨h1, h2⟩ := hd s t (u z) (hu z hz)
    have h3 := HasDerivAt.prodMk h1.hasFDerivAt.fst.hasDerivAt
      ((h2.exp.const_mul ‖z.2‖).smul h1.hasFDerivAt.snd.hasDerivAt)
    refine h3.congr_deriv ?_
    have h4 : (t, F s t z) = (t, (Θ s t (u z)).1, c s t z • (Θ s t (u z)).2) := rfl
    rw [h4, h.gradFib_smul (hFn s t z hz) (hc s t z hz),
      h.gradBase_smul (hFn s t z hz) (hc s t z hz)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.eta, Prod.mk.injEq,
      true_and, c]
    module

end MicrolocalSheaf
