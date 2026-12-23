/-
Fourth powers of velocities away from concentration points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeightedEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bounds away from the concentration points

Let families `u n` with the inequalities of the squared norm of a velocity have bounded integrals,
as their errors `W n`, and small integrals near every point of a compact set of times and points.
The local estimate, with finitely many cut-offs covering the compact set, bounds the integrals of
`u n ^ 2` over it for large `n`.

## Main results

* `FarTopology.InstantonClosed.IsFrameBochnerFamily.exists_eventually_integral_sq_le`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **A bound for the fourth powers away from the concentration points**: the threshold depends
only on the constant of the inequalities. -/
theorem IsFrameBochnerFamily.exists_eventually_integral_sq_le {R C : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) : ∃ ε₀ > 0, ∀ {F : ℕ → ℝ → OrientedFrame o} {S : Set ℝ}
      {u p N W : ℕ → ℝ → M → ℝ}
      {q : ℕ → Fin 3 → ℝ → M → ℝ} {a₀ a b b₀ E : ℝ}
      {K : Set M}, (∀ n, IsFrameBochnerFamily e (F n) R C S (u n) (p n) (N n) (W n) (q n)) →
      a₀ < a → b < b₀ →
      Icc a₀ b₀ ⊆ S → IsCompact K →
      (∀ᶠ n in atTop, ∫ t in Icc a₀ b₀, ∫ x, u n t x ∂frameVolume e.toFun ≤ E) →
      (∀ᶠ n in atTop, ∫ t in Icc a₀ b₀, ∫ x, W n t x ∂frameVolume e.toFun ≤ E) →
      (∀ z ∈ Icc a b ×ˢ K, ∃ r > 0, ∃ U ∈ 𝓝 (z : ℝ × M).2, IsOpen U ∧ ∀ᶠ n in atTop,
        ∫ s in (z.1 - r)..(z.1 + r), ∫ y in U, u n s y ∂frameVolume e.toFun ≤ ε₀) →
      ∃ Q : ℝ, ∀ᶠ n in atTop,
        ∫ t in Icc a b, ∫ x in K, u n t x ^ 2 ∂frameVolume e.toFun ≤ Q := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := frameVolume e.toFun
  have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨ε₀, hε₀, CL, hCL0, hL⟩ := exists_local_estimate (e := e)
    (show (0 : ℝ) ≤ 96 * R ^ 5 * (C + 1) * ((0 : ℕ) + 1) ^ 2 by
      have : 0 ≤ R := zero_le_one.trans hR
      positivity)
  refine ⟨ε₀, hε₀, fun {F S u p N W q a₀ a b b₀ E K} hd ha hb hS hK hEu hEW hsmall => ?_⟩
  have hdc : ∀ {f : M → ℝ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu0 : ∀ n t x, 0 ≤ u n t x := fun n t x => ((hd n).nonneg t x).1
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n => (hd n).regular.1.continuous
  have hWc : ∀ n, Continuous fun z : ℝ × M => W n z.1 z.2 := fun n => (hd n).regular.2.2.2.2
  have hslice : ∀ {F : ℝ → M → ℝ}, (Continuous fun z : ℝ × M => F z.1 z.2) →
      ∀ {s : Set M}, IsCompact s → Continuous fun t => ∫ x in s, F t x ∂ν :=
    fun hF _ hs => continuous_parametric_integral_of_continuous hF hs
  have hfull : ∀ {F : ℝ → M → ℝ}, (Continuous fun z : ℝ × M => F z.1 z.2) →
      Continuous fun t => ∫ x, F t x ∂ν := fun hF => by simpa using hslice hF isCompact_univ
  -- the estimate about one point
  have hloc : ∀ z ∈ Icc a b ×ˢ K, ∃ χ : ℝ → M → ℝ,
      (∀ᶠ y in 𝓝 (z : ℝ × M), χ y.1 y.2 = 1) ∧ IsSmoothFamily χ ∧
      (∀ t ∉ Icc a₀ b₀, ∀ x, χ t x = 0) ∧
      ∃ B, ∀ᶠ n in atTop, ∫ t, ∫ x, χ t x ^ 4 * u n t x ^ 2 ∂ν ≤ B := by
    intro z hz
    obtain ⟨r₀, hr₀, U, hU, hUo, hev⟩ := hsmall z hz
    obtain ⟨r, hr, hrr, hr'⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ min (a - a₀) (b₀ - b) :=
      ⟨min r₀ (min (a - a₀) (b₀ - b)), lt_min hr₀ (lt_min (sub_pos.2 ha) (sub_pos.2 hb)),
        min_le_left _ _, min_le_right _ _⟩
    have hra : r ≤ z.1 - a₀ := by linarith [hr'.trans (min_le_left _ _), hz.1.1]
    have hrb : r ≤ b₀ - z.1 := by linarith [hr'.trans (min_le_right _ _), hz.1.2]
    set ρ₂ : ContDiffBump z.1 := ⟨r / 2, r, by linarith, by linarith⟩ with hρ₂
    set ρ₁ : ContDiffBump z.1 := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hρ₁
    obtain ⟨σ₂, hσ₂1, hσ₂0, hσ₂I⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
      (n := (⊤ : ℕ∞)) (isClosed_singleton (x := z.2)) (t := U)
      (by rw [hUo.interior_eq]; exact singleton_subset_iff.2 (mem_of_mem_nhds hU))
    obtain ⟨W₂, hW₂o, hzW₂, hW₂⟩ := eventually_nhdsSet_iff_exists.1 hσ₂1
    obtain ⟨σ₁, hσ₁1, hσ₁0, hσ₁I⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
      (n := (⊤ : ℕ∞)) (isClosed_singleton (x := z.2)) (t := W₂) (by rwa [hW₂o.interior_eq])
    set χ : ℝ → M → ℝ := fun t x => ρ₁ t * σ₁ x with hχ
    set θ : ℝ → M → ℝ := fun t x => ρ₂ t * σ₂ x with hθ
    have hχs : IsSmoothFamily χ :=
      (ρ₁.contDiff.contMDiff.comp contMDiff_fst).mul (σ₁.contMDiff.comp contMDiff_snd)
    have hχc : Continuous fun y : ℝ × M => χ y.1 y.2 := hχs.continuous
    have hθc : Continuous fun y : ℝ × M => θ y.1 y.2 :=
      (ρ₂.continuous.comp continuous_fst).mul (σ₂.contMDiff.continuous.comp continuous_snd)
    have hout : ∀ t ∉ Icc (z.1 - r) (z.1 + r), ρ₂ t = 0 ∧ ρ₁ t = 0 := fun t ht => by
      have h : r ≤ dist t z.1 := by
        rw [Real.dist_eq]
        rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      exact ⟨ρ₂.zero_of_le_dist h, ρ₁.zero_of_le_dist (by simp only [hρ₁]; linarith)⟩
    have hsub : Icc (z.1 - r) (z.1 + r) ⊆ Icc a₀ b₀ := Icc_subset_Icc (by linarith) (by linarith)
    have hχ0 : ∀ t ∉ Icc a₀ b₀, ∀ x, χ t x = 0 := fun t ht x => by
      simp [hχ, (hout t fun h => ht (hsub h)).2]
    refine ⟨χ, ?_, hχs, hχ0, ?_⟩
    · have h1 : ∀ᶠ t in 𝓝 z.1, ρ₁ t = 1 := ρ₁.eventuallyEq_one
      rw [nhdsSet_singleton] at hσ₁1
      filter_upwards [(continuous_fst.tendsto z).eventually h1,
        (continuous_snd.tendsto z).eventually hσ₁1] with y hy hy'
      simp [hχ, hy, hy']
    -- the weight of the cut-off
    set Γ : ℝ → M → ℝ := fun t x => χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2 with hΓ
    have hΓc : Continuous fun y : ℝ × M => Γ y.1 y.2 :=
      ((hχc.pow 2).add ((contMDiff_timeDeriv hχs).continuous.pow 2)).add
        (continuous_finsetSum _ fun i _ => (contMDiff_deriv_family e hχs i).continuous.pow 2)
    obtain ⟨G, hG⟩ := ((isCompact_Icc (a := a₀) (b := b₀)).prod
      isCompact_univ).exists_bound_of_continuousOn hΓc.continuousOn
    have hΓ0 : ∀ t ∉ Icc a₀ b₀, ∀ x, Γ t x = 0 := fun t ht x => by
      have hev : ∀ᶠ s in 𝓝 t, ∀ y, χ s y = 0 :=
        (isClosed_Icc.isOpen_compl.mem_nhds ht |> fun h => eventually_of_mem h hχ0)
      have ht0 : χ t = fun _ => 0 := funext (hχ0 t ht)
      have hd0 : deriv (fun s => χ s x) t = 0 :=
        (Filter.EventuallyEq.deriv_eq (hev.mono fun s hs => hs x)).trans (deriv_const t (0 : ℝ))
      simp only [hΓ, hχ0 t ht x, ht0, frameDeriv_fun_const, hd0]
      simp
    refine ⟨(CL * ((|G| + 1) * (|E| + |E|))) ^ 2, ?_⟩
    filter_upwards [hev, hEu, hEW] with n hn hnu hnW
    have hsubn := (hd n).isCutoffSubsolution_power hC one_pos 0 hχs (θ := θ) (a := z.1 - r)
      (b := z.1 + r) hθc (fun t x => mul_nonneg ρ₂.nonneg (hσ₂I x).1)
      (fun t ht x => ⟨by simp [hχ, (hout t ht).2], by simp [hθ, (hout t ht).1]⟩)
      (fun t x hne => ?_) (fun t x hne => hS (not_not.1 fun ht => hne (hχ0 t ht x)))
    swap
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      have hx : x ∈ W₂ := not_not.1 fun hx => h2 (hσ₁0 x hx)
      have ht : dist t z.1 ≤ r / 2 := not_lt.1 fun ht => h1 (ρ₁.zero_of_le_dist ht.le)
      simp [hθ, hW₂ x hx, ρ₂.one_of_mem_closedBall (Metric.mem_closedBall.2 ht)]
    have hE0 : 0 ≤ |E| := abs_nonneg E
    have hθε : ∫ t, ∫ x, θ t x * u n t x ∂ν ≤ ε₀ := by
      refine le_trans ?_ hn
      have hUm : MeasurableSet U := hUo.measurableSet
      have hi : Integrable (fun y : ℝ × M => U.indicator (u n y.1) y.2)
          ((volume.restrict (Ioc (z.1 - r₀) (z.1 + r₀))).prod ν) := by
        have h0 : IntegrableOn (fun y : ℝ × M => u n y.1 y.2)
            (Ioc (z.1 - r₀) (z.1 + r₀) ×ˢ univ) (volume.prod ν) :=
          ((huc n).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
            (prod_mono Ioc_subset_Icc_self Subset.rfl)
        rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h0
        refine (h0.indicator (MeasurableSet.univ.prod hUm)).congr (ae_of_all _ fun y => ?_)
        classical
        by_cases hy : y.2 ∈ U <;> simp [indicator, hy]
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      have hcθ : Continuous fun t => ∫ x, θ t x * u n t x ∂ν :=
        hfull (F := fun t x => θ t x * u n t x) (hθc.mul (huc n))
      have hiU : IntegrableOn (fun t => ∫ y in U, u n t y ∂ν) (Ioc (z.1 - r₀) (z.1 + r₀)) := by
        refine hi.integral_prod_left.congr (ae_of_all _ fun t => ?_)
        exact integral_indicator hUm
      refine integral_mono (hcθ.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := z.1 - r) (b := z.1 + r)) fun t ht => by
          simp [hθ, (hout t ht).1]))
        (hiU.integrable_indicator measurableSet_Ioc) fun t => ?_
      by_cases ht : ρ₂ t = 0
      · refine le_trans (le_of_eq (by simp [hθ, ht])) (indicator_nonneg (fun s _ => ?_) _)
        exact setIntegral_nonneg hUm fun y _ => hu0 n s y
      have hd' : dist t z.1 < r := not_le.1 fun h => ht (ρ₂.zero_of_le_dist h)
      rw [Real.dist_eq, abs_lt] at hd'
      rw [indicator_of_mem (show t ∈ Ioc (z.1 - r₀) (z.1 + r₀) from
        ⟨by linarith, by linarith⟩), ← integral_indicator hUm]
      have hu' : Continuous (u n t) := (huc n).comp (continuous_const.prodMk continuous_id)
      refine integral_mono (hdc ((hθc.comp (continuous_const.prodMk continuous_id) :
        Continuous (θ t)).mul hu')) ((hdc hu').indicator hUm) fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact mul_le_of_le_one_left (hu0 n t x) (mul_le_one₀ ρ₂.le_one (hσ₂I x).1 (hσ₂I x).2)
      · simp [indicator_of_notMem hx, hθ, hσ₂0 x hx]
    obtain ⟨-, h⟩ := hL _ _ _ _ _ _ _ _ _ _ hsubn hθε
    simp only [powerPrimitive, powerWeight, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero, one_mul] at h
    rw [Real.sqrt_le_iff] at h
    refine h.2.trans (pow_le_pow_left₀ h.1 (mul_le_mul_of_nonneg_left ?_ hCL0) 2)
    have h1 : ∀ t, ∫ x, Γ t x * u n t x + χ t x ^ 2 * W n t x ∂ν ≤ (Icc a₀ b₀).indicator
        (fun t => (|G| + 1) * ((∫ x, u n t x ∂ν) + ∫ x, W n t x ∂ν)) t := fun t => by
      by_cases ht : t ∈ Icc a₀ b₀
      · have hu' : Continuous (u n t) := (huc n).comp (continuous_const.prodMk continuous_id)
        have hW' : Continuous (W n t) := (hWc n).comp (continuous_const.prodMk continuous_id)
        rw [indicator_of_mem ht, mul_add, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hdc hu').const_mul _) ((hdc hW').const_mul _)]
        refine integral_mono (hdc ((((hΓc.comp (continuous_const.prodMk continuous_id)) :
            Continuous (Γ t)).mul hu').add
            (((hχc.comp (continuous_const.prodMk continuous_id) : Continuous (χ t)).pow 2).mul
              hW'))) (((hdc hu').const_mul _).add ((hdc hW').const_mul _)) fun x => ?_
        have hGx : |Γ t x| ≤ |G| := (hG (t, x) ⟨ht, mem_univ x⟩).trans (le_abs_self G)
        have hχx : χ t x ^ 2 ≤ Γ t x := by
          simp only [hΓ]
          linarith [sq_nonneg (deriv (fun s => χ s x) t),
            Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
              sq_nonneg (frameDeriv e.toFun i (χ t) x)]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Γ t x)])
            (hu0 n t x))
          (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Γ t x)])
            ((hd n).nonneg t x).2.2)
      · simp [indicator_of_notMem ht, hΓ0 t ht, hχ0 t ht]
    have hcΨ : Continuous fun t => ∫ x, Γ t x * u n t x + χ t x ^ 2 * W n t x ∂ν :=
      hfull (F := fun t x => Γ t x * u n t x + χ t x ^ 2 * W n t x)
        ((hΓc.mul (huc n)).add ((hχc.pow 2).mul (hWc n)))
    have hcR : Continuous fun t => (|G| + 1) * ((∫ x, u n t x ∂ν) + ∫ x, W n t x ∂ν) :=
      continuous_const.mul ((hfull (huc n)).add (hfull (hWc n)))
    refine (integral_mono (hcΨ.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := a₀) (b := b₀)) fun t ht => by
        simp [hΓ0 t ht, hχ0 t ht]))
      (hcR.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc) h1).trans ?_
    rw [integral_indicator measurableSet_Icc, integral_const_mul,
      integral_add (hfull (huc n)).continuousOn.integrableOn_Icc
        (hfull (hWc n)).continuousOn.integrableOn_Icc]
    exact mul_le_mul_of_nonneg_left (add_le_add (hnu.trans (le_abs_self E))
      (hnW.trans (le_abs_self E))) (by positivity)
  -- finitely many cut-offs cover
  choose! χ hχ1 hχs hχ0 B hB using hloc
  obtain ⟨F, hFK, hF⟩ := (isCompact_Icc.prod hK).elim_nhds_subcover
    (fun z : ℝ × M => {y : ℝ × M | χ z y.1 y.2 = 1}) fun z hz => hχ1 z hz
  refine ⟨∑ z ∈ F, B z, ?_⟩
  filter_upwards [(eventually_all_finset F).2 fun z hz => hB z (hFK z hz)] with n hn
  refine le_trans ?_ (Finset.sum_le_sum hn)
  have hc4 : ∀ z ∈ F, Continuous fun y : ℝ × M => χ z y.1 y.2 ^ 4 * u n y.1 y.2 ^ 2 :=
    fun z hz => ((hχs z (hFK z hz)).continuous.pow 4).mul ((huc n).pow 2)
  have hint : ∀ z ∈ F, Integrable fun t => ∫ x, χ z t x ^ 4 * u n t x ^ 2 ∂ν := fun z hz =>
    (hfull (F := fun t x => χ z t x ^ 4 * u n t x ^ 2) (hc4 z hz)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := a₀) (b := b₀)) fun t ht => by
        simp [hχ0 z (hFK z hz) t ht])
  have h4 : ∀ z t x, 0 ≤ χ z t x ^ 4 * u n t x ^ 2 := fun z t x =>
    mul_nonneg ((show Even 4 by decide).pow_nonneg _) (sq_nonneg _)
  have hle : ∀ t ∈ Icc a b, ∫ x in K, u n t x ^ 2 ∂ν ≤
      ∑ z ∈ F, ∫ x, χ z t x ^ 4 * u n t x ^ 2 ∂ν := fun t ht => by
    have hu' : Continuous fun x => u n t x ^ 2 :=
      ((huc n).comp (continuous_const.prodMk continuous_id)).pow 2
    have hz' : ∀ z ∈ F, Continuous fun x => χ z t x ^ 4 * u n t x ^ 2 := fun z hz =>
      (hc4 z hz).comp (continuous_const.prodMk continuous_id)
    rw [← integral_finsetSum F fun z hz => hdc (hz' z hz)]
    refine le_trans (setIntegral_mono_on (hdc hu').integrableOn
      (hdc (continuous_finsetSum F hz')).integrableOn hK.measurableSet fun x hx => ?_)
      (setIntegral_le_integral (hdc (continuous_finsetSum F hz'))
        (ae_of_all _ fun x => Finset.sum_nonneg fun z _ => h4 z t x))
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 (hF (mk_mem_prod ht hx))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => h4 z t x) hz)
    rw [show χ z t x = 1 from hzx, one_pow, one_mul]
  refine (setIntegral_mono_on (hslice ((huc n).pow 2) hK).continuousOn.integrableOn_Icc
    (integrable_finsetSum F fun z hz => (hint z hz).integrableOn) measurableSet_Icc hle).trans ?_
  rw [integral_finsetSum F fun z hz => (hint z hz).integrableOn]
  exact Finset.sum_le_sum fun z hz => setIntegral_le_integral (hint z hz)
    (ae_of_all _ fun t => integral_nonneg fun x => h4 z t x)

end FarTopology.InstantonClosed
