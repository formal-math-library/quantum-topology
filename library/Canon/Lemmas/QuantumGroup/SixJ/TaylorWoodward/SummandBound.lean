import Canon.Lemmas.SixJ.Integrand
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.GammaAsymptotic
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.RacahFormula

/-!
# The integrand of Racah's sum at a level

The summand is analytic where all its arguments lie in the strip of the level.  On compact sets of
the domain of the limiting marks the integrand is at most `exp (r (rate + ε))`, away from the zeros
of the sine.
-/

noncomputable section

open Complex Filter Topology Set SixJ
open scoped ComplexConjugate

namespace QuantumGroup.SixJAsymptotic

variable {r : ℕ} {b : Fin 6 → ℝ} {w : ℂ}

/-- The integrand of Racah's sum. -/
def integrand (r : ℕ) (b : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  Real.pi * summand r b w / sin (Real.pi * (r * w))

/-- Where the arguments of the summand lie in the strip of the level. -/
def levelDomain (r : ℕ) (b : Fin 6 → ℝ) : Set ℂ :=
  {w | ∀ i, (r : ℂ) * (w - markTau b i) + 1 / 2 ∈ levelStrip r ∧
    (r : ℂ) * ((markKappa b i : ℂ) - w) + 1 ∈ levelStrip r}

theorem isOpen_levelDomain (r : ℕ) (b : Fin 6 → ℝ) : IsOpen (levelDomain r b) := by
  simp only [levelDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => ((isOpen_levelStrip r).preimage (by fun_prop)).inter
    ((isOpen_levelStrip r).preimage (by fun_prop))

/-- Membership depends on the real part alone. -/
theorem mem_levelDomain_of_re_eq {w' : ℂ} (h : w.re = w'.re) (hw : w ∈ levelDomain r b) :
    w' ∈ levelDomain r b := fun i => by
  obtain ⟨h1, h2⟩ := hw i
  constructor
  · show |((r : ℂ) * (w' - markTau b i) + 1 / 2).re| < r
    simpa [levelStrip, h] using h1
  · show |((r : ℂ) * ((markKappa b i : ℂ) - w') + 1).re| < r
    simpa [levelStrip, h] using h2

theorem differentiableAt_summand (hw : w ∈ levelDomain r b) :
    DifferentiableAt ℂ (summand r b) w :=
  (DifferentiableAt.fun_finsetProd fun i _ => (differentiableAt_invGamma (hw i).1).comp w
    (f := fun w : ℂ => (r : ℂ) * (w - markTau b i) + 1 / 2) (by fun_prop)).mul
  (DifferentiableAt.fun_finsetProd fun i _ => (differentiableAt_invGamma (hw i).2).comp w
    (f := fun w : ℂ => (r : ℂ) * ((markKappa b i : ℂ) - w) + 1) (by fun_prop))

theorem summand_conj (hw : w ∈ levelDomain r b) :
    summand r b (conj w) = conj (summand r b w) := by
  simp only [summand, map_mul, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
  · rw [← invGamma_conj (hw i).1]
    simp [map_ofNat]
  · rw [← invGamma_conj (hw i).2]
    simp

theorem integrand_conj (hw : w ∈ levelDomain r b) :
    integrand r b (conj w) = conj (integrand r b w) := by
  simp [integrand, summand_conj hw, ← sin_conj, map_div₀]

theorem differentiableAt_integrand (hw : w ∈ levelDomain r b)
    (hs : sin (Real.pi * (r * w)) ≠ 0) : DifferentiableAt ℂ (integrand r b) w :=
  ((differentiableAt_summand hw).const_mul _).fun_div (by fun_prop) hs

/-- **The uniform bound of the integrand.** -/
theorem eventually_norm_integrand_le {a : Fin 6 → ℝ} (ha : IsShape a) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ ha.marks.domain) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ × (Fin 6 → ℝ) in atTop ×ˢ 𝓝 a, ∀ w ∈ K, w ∈ levelDomain p.1 p.2 ∧
      (0 ≤ w.im → (1 ≤ (p.1 : ℝ) * w.im ∨ Real.cos (Real.pi * (p.1 * w.re)) = 0) →
        ‖integrand p.1 p.2 w‖ ≤ Real.exp (p.1 * (ε + ha.marks.rate w.re w.im))) := by
  let oτ : Fin 4 → ((Fin 6 → ℝ) × ℂ) → ℂ := fun i q => q.2 - markTau q.1 i
  let oκ : Fin 4 → ((Fin 6 → ℝ) × ℂ) → ℂ := fun i q => (markKappa q.1 i : ℂ) - q.2
  have hcτ : ∀ i, Continuous (oτ i) := fun i => by
    fin_cases i <;> simp only [oτ, markTau] <;> fun_prop
  have hcκ : ∀ i, Continuous (oκ i) := fun i => by
    fin_cases i <;> simp only [oκ, markKappa] <;> fun_prop
  have hmem : ∀ w ∈ K, ∀ i, oτ i (a, w) ∈ unitStrip ∧ oκ i (a, w) ∈ unitStrip := fun w hw i =>
    ⟨show |(w - markTau a i).re| < 1 by simpa [IsShape.marks] using (hKd hw i).1,
      show |((markKappa a i : ℂ) - w).re| < 1 by simpa [IsShape.marks] using (hKd hw i).2⟩
  let R : ((Fin 6 → ℝ) × ℂ) → ℝ := fun q => ∑ i, sinRate (oτ i q) + ∑ i, sinRate (oκ i q)
  have hRc : ∀ q : ((Fin 6 → ℝ) × ℂ), (∀ i, oτ i q ∈ unitStrip ∧ oκ i q ∈ unitStrip) → ContinuousAt R q :=
    fun q hq => (tendsto_finsetSum _ fun i _ => (continuousOn_sinRate.continuousAt
      (isOpen_unitStrip.mem_nhds (hq i).1)).comp (hcτ i).continuousAt).add
      (tendsto_finsetSum _ fun i _ => (continuousOn_sinRate.continuousAt
      (isOpen_unitStrip.mem_nhds (hq i).2)).comp (hcκ i).continuousAt)
  have hloc : ∀ᶠ b in 𝓝 a, ∀ w ∈ K,
      (∀ i, oτ i (b, w) ∈ unitStrip ∧ oκ i (b, w) ∈ unitStrip) ∧ R (a, w) - ε / 4 ≤ R (b, w) := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hc : Tendsto (fun q : ((Fin 6 → ℝ) × ℂ) => R q - R (a, q.2)) (𝓝 (a, w)) (𝓝 0) := by
      have := (hRc _ (hmem w hw)).tendsto.sub
        ((hRc _ (hmem w hw)).comp_of_eq (f := fun q : ((Fin 6 → ℝ) × ℂ) => ((a, q.2) : ((Fin 6 → ℝ) × ℂ))) (x := (a, w))
          (continuousAt_const.prodMk continuousAt_snd) rfl).tendsto
      simpa [Function.comp_def] using this
    filter_upwards [eventually_all.2 fun i => ((hcτ i).continuousAt.eventually_mem
      (isOpen_unitStrip.mem_nhds (hmem w hw i).1)).and ((hcκ i).continuousAt.eventually_mem
      (isOpen_unitStrip.mem_nhds (hmem w hw i).2)),
      hc.eventually_const_le (show -(ε / 4) < 0 by linarith)] with q h1 h2
    exact ⟨h1, by linarith⟩
  obtain ⟨B, hB, hBb, hBc⟩ : ∃ B ∈ 𝓝 a, (∀ b ∈ B, ∀ w ∈ K,
      (∀ i, oτ i (b, w) ∈ unitStrip ∧ oκ i (b, w) ∈ unitStrip) ∧ R (a, w) - ε / 4 ≤ R (b, w)) ∧
      IsCompact B := by
    obtain ⟨B, hB, hBs, hBc⟩ := local_compact_nhds hloc
    exact ⟨B, hB, fun b hb => hBs hb, hBc⟩
  set K' := (⋃ i, oτ i '' (B ×ˢ K)) ∪ ⋃ i, oκ i '' (B ×ˢ K)
  have hK' : IsCompact K' := (isCompact_iUnion fun i => (hBc.prod hK).image (hcτ i)).union
    (isCompact_iUnion fun i => (hBc.prod hK).image (hcκ i))
  have hK's : K' ⊆ unitStrip := by
    refine union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_) <;>
      rintro _ ⟨⟨b, w⟩, ⟨hb, hw⟩, rfl⟩
    exacts [((hBb b hb w hw).1 i).1, ((hBb b hb w hw).1 i).2]
  have hconst : ∀ᶠ r : ℕ in atTop, 4 * Real.pi ≤ Real.exp (r * (ε / 4)) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by linarith : (0 : ℝ) < ε / 4))).eventually_ge_atTop _
  refine (((eventually_norm_invGamma_le hK' hK's (show 0 < ε / 16 by linarith)).and
    (hconst.and (eventually_gt_atTop 0))).prod_mk hB).mono ?_
  rintro ⟨r, b⟩ ⟨⟨hΓ, h4, hr⟩, hb⟩ w hw
  have hτ : ∀ i, (r : ℂ) * (w - markTau b i) + 1 / 2 ∈ levelStrip r ∧
      ‖invGamma r (r * (w - markTau b i) + 1 / 2)‖ ≤
        Real.exp (r * (ε / 16 - sinRate (oτ i (b, w)))) := fun i => by
    simpa [oτ] using hΓ (oτ i (b, w)) (Or.inl (mem_iUnion.2 ⟨i, (b, w), ⟨hb, hw⟩, rfl⟩)) (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hκ : ∀ i, (r : ℂ) * ((markKappa b i : ℂ) - w) + 1 ∈ levelStrip r ∧
      ‖invGamma r (r * ((markKappa b i : ℂ) - w) + 1)‖ ≤
        Real.exp (r * (ε / 16 - sinRate (oκ i (b, w)))) := fun i => by
    simpa [oκ] using hΓ (oκ i (b, w)) (Or.inr (mem_iUnion.2 ⟨i, (b, w), ⟨hb, hw⟩, rfl⟩)) 1
      ⟨by norm_num, le_rfl⟩
  refine ⟨fun i => ⟨(hτ i).1, (hκ i).1⟩, fun hy hor => ?_⟩
  have hsum : ‖summand r b w‖ ≤ Real.exp (r * (ε / 2 - R (b, w))) := by
    rw [summand, norm_mul, norm_prod, norm_prod]
    calc (∏ i, ‖invGamma r (r * (w - markTau b i) + 1 / 2)‖) *
          ∏ i, ‖invGamma r (r * ((markKappa b i : ℂ) - w) + 1)‖
        ≤ (∏ i, Real.exp (r * (ε / 16 - sinRate (oτ i (b, w))))) *
          ∏ i, Real.exp (r * (ε / 16 - sinRate (oκ i (b, w)))) := by
          gcongr with i _ i _
          exacts [(hτ i).2, (hκ i).2]
      _ = _ := by
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
          congr 1
          simp only [R, Fin.sum_univ_four]
          ring
  have hrate : ha.marks.rate w.re w.im = -(Real.pi * w.im) - R (a, w) := by
    rw [MarkConfig.rate_eq]
    simp only [R, oτ, oκ, re_add_im, IsShape.marks]
    ring
  have hRb := (hBb b hb w hw).2
  rw [integrand, div_eq_mul_inv, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi * ‖summand r b w‖ * ‖(sin (Real.pi * (r * w)))⁻¹‖
      ≤ Real.pi * Real.exp (r * (ε / 2 - R (b, w))) *
          (4 * Real.exp (-(Real.pi * (r * w.im)))) := by
        gcongr
        exact norm_inv_sin_le hy hor
    _ = 4 * Real.pi * Real.exp (r * (ε / 2 - R (b, w) - Real.pi * w.im)) := by
        rw [show r * (ε / 2 - R (b, w) - Real.pi * w.im) =
          r * (ε / 2 - R (b, w)) + -(Real.pi * (r * w.im)) by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (r * (ε / 4)) * Real.exp (r * (ε / 2 - R (b, w) - Real.pi * w.im)) := by gcongr
    _ ≤ Real.exp (r * (ε + ha.marks.rate w.re w.im)) := by
        rw [← Real.exp_add, hrate]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hRb (Nat.cast_nonneg (α := ℝ) r)
        linarith

end QuantumGroup.SixJAsymptotic
