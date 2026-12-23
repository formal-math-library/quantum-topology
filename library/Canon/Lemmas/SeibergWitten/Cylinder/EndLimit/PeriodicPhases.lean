/-
Periodic phases of a converging sequence of maps of a slab to the circle.
-/
import Canon.Lemmas.Analysis.PeriodicPhase
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PeriodBox

/-!
# Periodic phases

Let periodic maps `Q k` of a slab to the circle have angular forms `Y k` which are bounded in
square mean on periods and converge in square mean on one short period.  Then all late quotients
`Q k / Q N₀` are exponentials of periodic phases whose differentials are the differences of the
angular forms and which are bounded in square mean.

## Main results

* `SeibergWitten.Cylinder.exists_periodic_phases`: the phases.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

/-- The square mean over the larger box of a periodic function which is continuous on a slab. -/
private theorem setIntegral_box_le {L c : ℝ} (h1 : -L < c - 1) (h2 : c + 2 < L)
    {G : (Fin 3 → ℝ) → ℝ} (hG : ContinuousOn G (slab L)) (h0 : ∀ z, 0 ≤ G z)
    (hper : ∀ i : Fin 3, i ≠ 2 → ∀ z ∈ slab L, G (z + Pi.single i 1) = G z) :
    ∫ z in Icc ![-1, -1, c - 1] ![2, 2, c + 2], G z ≤ 9 * ∫ z in neckBox (c - 1) (c + 2), G z := by
  set p : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z =>
    Function.update z 2 (max (c - 1) (min (c + 2) (z 2))) with hp
  have hps : ∀ z, p z ∈ slab L := fun z => by
    simp only [hp, mem_slab, Function.update_self, abs_lt]
    exact ⟨h1.trans_le (le_max_left _ _), (max_le (by linarith) (min_le_left _ _)).trans_lt h2⟩
  have hpc : Continuous p := continuous_id.update 2
    (continuous_const.max (continuous_const.min (continuous_apply 2)))
  have h := setIntegral_periods_le (g := fun z => G (p z))
    (hG.comp_continuous hpc hps) (fun z => h0 _) (fun i hi z => by
      rw [← hper i hi _ (hps z)]
      congr 1
      funext j
      by_cases hj : j = 2
      · subst hj
        simp [hp, Pi.single_eq_of_ne (Ne.symm hi)]
      · simp [hp, Function.update_of_ne hj]) c
  have heq : ∀ z : Fin 3 → ℝ, z 2 ∈ Icc (c - 1) (c + 2) → G (p z) = G z := fun z hz => by
    simp [hp, min_eq_right hz.2, max_eq_right hz.1]
  rwa [setIntegral_congr_fun (s := Icc ![-1, -1, c - 1] ![2, 2, c + 2]) measurableSet_Icc
      (fun z hz => heq z ⟨hz.1 2, hz.2 2⟩),
    setIntegral_congr_fun (s := neckBox (c - 1) (c + 2)) measurableSet_Icc
      (fun z hz => heq z (mem_neckBox.1 hz).2.2)] at h

variable {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {L : ℝ}

/-- The differential of the composition of a phase with the equivalence. -/
private theorem norm_fderiv_comp_le {θ : (Fin 3 → ℝ) → ℝ} {d : Fin 3 → ℝ} {z : Fin 3 → ℝ}
    (hθ : DifferentiableAt ℝ θ (A z)) (hd : ∀ i, fderiv ℝ θ (A z) (Pi.single i 1) = d i) :
    ‖fderiv ℝ (fun z => θ (A z)) z‖ ^ 2 ≤
      (3 * ‖(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖) ^ 2 * ‖d‖ ^ 2 := by
  have hop : ‖fderiv ℝ θ (A z)‖ ≤ 3 * ‖d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin 3 → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (show ∑ _i : Fin 3, ‖d‖ * ‖v‖ = 3 * ‖d‖ * ‖v‖ by simp; ring))
    rw [map_smul, hd, norm_smul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm d i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
  rw [show (fun z => θ (A z)) = θ ∘ A from rfl, (hθ.hasFDerivAt.comp z A.hasFDerivAt).fderiv,
    ← mul_pow, mul_right_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) 2

/-- **The phases.** -/
theorem exists_periodic_phases (hA2 : ∀ y, A y 2 = y 2) {T c B : ℝ} (hT : T < L)
    (hc : -T ≤ c - 1) (hc' : c + 2 ≤ T) {Q : ℕ → (Fin 3 → ℝ) → ℂ}
    {Y : ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ} (hQ : ∀ k, ContDiffOn ℝ ∞ (Q k) (slab L))
    (hQ1 : ∀ k, ∀ y ∈ slab L, ‖Q k y‖ = 1)
    (hper : ∀ k (i : Fin 3), i ≠ 2 → ∀ y ∈ slab L, Q k (y + A (Pi.single i 1)) = Q k y)
    (hY : ∀ k, ∀ y ∈ slab L, ∀ i,
      (conj (Q k y) * fderiv ℝ (Q k) y (Pi.single i 1)).im = Y k y i)
    (hB : ∀ k, ∫ y in A '' neckBox (-T) T, ‖Y k y‖ ^ 2 ≤ B)
    (hC : SquareMeanCauchy (volume.restrict (A '' neckBox (c - 1) (c + 2))) Y) :
    ∃ N, ∀ N₀ ≥ N, ∃ (θ : ℕ → (Fin 3 → ℝ) → ℝ) (C : ℝ), ∀ k ≥ N₀,
      ContDiffOn ℝ ∞ (θ k) (slab L) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ y, θ k (y + A (Pi.single i 1)) = θ k y) ∧
      (∀ y ∈ slab L, Q k y = Q N₀ y * Complex.exp (θ k y * Complex.I)) ∧
      (∀ y ∈ slab L, ∀ i, fderiv ℝ (θ k) y (Pi.single i 1) = Y k y i - Y N₀ y i) ∧
      ∫ y in A '' neckBox (-T) T, θ k y ^ 2 ≤ C := by
  classical
  set a := ‖(A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖
  set dt := |LinearMap.det (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))|
  have hdt : 0 < dt := abs_pos.2 A.toLinearEquiv.isUnit_det'.ne_zero
  have hadd : ∀ {i : Fin 3}, i ≠ 2 → ∀ {y}, y ∈ slab L → y + A (Pi.single i 1) ∈ slab L :=
    fun hi y hy => by simpa [mem_slab, hA2, Pi.single_eq_of_ne (Ne.symm hi)] using hy
  have hopen := isOpen_slab L
  have hconv : Convex ℝ (slab L) := by
    have : slab L = (fun y : Fin 3 → ℝ => y 2) ⁻¹' Ioo (-L) L := ext fun y => by
      simp [mem_slab, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  have hYc : ∀ k, ContinuousOn (Y k) (slab L) := fun k => continuousOn_pi.2 fun i => by
    refine ContinuousOn.congr ?_ fun y hy => (hY k y hy i).symm
    exact Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (hQ k).continuousOn).mul
        (((hQ k).continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const))
  have hYper : ∀ k (i : Fin 3), i ≠ 2 → ∀ y ∈ slab L, Y k (y + A (Pi.single i 1)) = Y k y :=
    fun k i hi y hy => funext fun j => by
      have hev : (fun z => Q k (z + A (Pi.single i 1))) =ᶠ[𝓝 y] Q k :=
        eventually_of_mem (hopen.mem_nhds hy) fun z hz => hper k i hi z hz
      rw [← hY k y hy j, ← hY k _ (hadd hi hy) j, hper k i hi y hy, ← fderiv_comp_add_right,
        hev.fderiv_eq]
  have hV : ∀ z, A z ∈ slab L ↔ z ∈ slab L := fun z => by simp only [mem_slab, hA2]
  -- quotients and their phases
  have hquot : ∀ k N₀, ∃ θ : (Fin 3 → ℝ) → ℝ, ContDiffOn ℝ ∞ θ (slab L) ∧
      (∀ y ∈ slab L, Q k y = Q N₀ y * Complex.exp (θ y * Complex.I)) ∧
      ∀ y ∈ slab L, ∀ i, fderiv ℝ θ y (Pi.single i 1) = Y k y i - Y N₀ y i := fun k N₀ => by
    obtain ⟨θ, hθ, hexp, hd⟩ := PeriodicPhase.exists_phase hopen hconv
      (h := fun y => Q k y * conj (Q N₀ y))
      ((hQ k).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hQ N₀)))
      fun y hy => by simp [hQ1 k y hy, hQ1 N₀ y hy]
    have hone : ∀ m, ∀ y ∈ slab L, Q m y * conj (Q m y) = 1 := fun m y hy => by
      rw [Complex.mul_conj', hQ1 m y hy]
      norm_num
    refine ⟨θ, hθ, fun y hy => ?_, fun y hy i => ?_⟩
    · rw [← hexp y hy]
      linear_combination -(Q k y) * hone N₀ y hy
    · have d1 := (((hQ k).differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hy)).hasFDerivAt
      have d2 : HasFDerivAt (fun y => conj (Q N₀ y))
          ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ (Q N₀) y)) y :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y
          (((hQ N₀).differentiableOn (by simp)).differentiableAt
            (hopen.mem_nhds hy)).hasFDerivAt
      rw [hd y hy, (d1.fun_mul d2).fderiv, ← hY k y hy i, ← hY N₀ y hy i]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, map_mul, Complex.conj_conj]
      have e1 := hone k y hy
      have e2 := hone N₀ y hy
      rw [show conj (Q k y) * Q N₀ y * (Q k y * Complex.conjCLE.toContinuousLinearMap
          (fderiv ℝ (Q N₀) y (Pi.single i 1)) + conj (Q N₀ y) * fderiv ℝ (Q k) y (Pi.single i 1)) =
        conj (Q k y) * fderiv ℝ (Q k) y (Pi.single i 1) +
          conj (conj (Q N₀ y) * fderiv ℝ (Q N₀) y (Pi.single i 1)) by
        rw [map_mul, Complex.conj_conj]
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
        linear_combination (Q N₀ y * conj (fderiv ℝ (Q N₀) y (Pi.single i 1))) * e1 +
          (conj (Q k y) * fderiv ℝ (Q k) y (Pi.single i 1)) * e2]
      rw [Complex.add_im, Complex.conj_im]
      ring
  -- the periods
  set U : Set (Fin 3 → ℝ) := univ.pi fun i => Ioo (![-1, -1, c - 1] i) (![2, 2, c + 2] i)
  set W : Set (Fin 3 → ℝ) := univ.pi fun i => Ioo (![0, 0, c] i) (![1, 1, c + 1] i)
  set R : ℝ := 2 * T + 3
  have hUI : U ⊆ Icc ![-1, -1, c - 1] ![2, 2, c + 2] := fun z hz =>
    ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩
  obtain ⟨N, hN⟩ := hC.cauchy (dt / (4 * (R ^ 2 * 8) * (9 * (3 * a) ^ 2) + 1)) (by positivity)
  refine ⟨N, fun N₀ hN₀ => ?_⟩
  have hperiod : ∀ k ≥ N₀, ∀ θ : (Fin 3 → ℝ) → ℝ, ContDiffOn ℝ ∞ θ (slab L) →
      (∀ y ∈ slab L, Q k y = Q N₀ y * Complex.exp (θ y * Complex.I)) →
      (∀ y ∈ slab L, ∀ i, fderiv ℝ θ y (Pi.single i 1) = Y k y i - Y N₀ y i) →
      ∀ i : Fin 3, i ≠ 2 → ∀ y ∈ slab L, θ (y + A (Pi.single i 1)) = θ y := by
    intro k hk θ hθ hexp hd i hi
    obtain ⟨m, hm⟩ := PeriodicPhase.exists_period hconv.isPreconnected hθ.continuousOn
      (hθ.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun y hy => hadd hi hy) fun y hy => by
          have h := (hexp _ (hadd hi hy)).symm.trans ((hper k i hi y hy).trans (hexp y hy))
          rw [hper N₀ i hi y hy] at h
          exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hQ1 N₀ y hy) h
    suffices m = 0 by simpa [this] using hm
    have hsl : ∀ z : Fin 3 → ℝ, z 2 ∈ Icc (c - 1) (c + 2) → z ∈ slab L := fun z hz => by
      rw [mem_slab, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hWU : W ⊆ U := fun z hz j _ => by
      have h := hz j (mem_univ j)
      fin_cases j <;> simp at h ⊢ <;> constructor <;> linarith [h.1, h.2]
    have hθA : ContDiffOn ℝ 1 (fun z => θ (A z)) (slab L) :=
      (hθ.of_le (by simp)).comp A.contDiff.contDiffOn fun z hz => (hV z).2 hz
    refine PeriodicPhase.period_eq_zero volume hopen (U := U) (R := R) (l := Pi.single i 1)
      (W := W) (θ := fun z => θ (A z)) (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      (univ_pi_nonempty_iff.2 fun j => nonempty_Ioo.2 (by
        fin_cases j <;> simp
        all_goals linarith))
      ((Metric.isBounded_Icc _ _).subset hUI) (convex_pi fun _ _ => convex_Ioo _ _)
      ((closure_minimal hUI isClosed_Icc).trans fun z hz => hsl z ⟨hz.1 2, hz.2 2⟩)
      (fun x hx z hz => (pi_norm_le_iff_of_nonneg (by linarith [hc, hc'])).2 fun j => by
        have h1 := hx j (mem_univ j)
        have h2 := hz j (mem_univ j)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        fin_cases j <;> simp at h1 h2 ⊢ <;> constructor <;>
          linarith [h1.1, h1.2, h2.1, h2.2, hc, hc'])
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) hWU
      (fun z hz j _ => by
        have h := hz j (mem_univ j)
        fin_cases i <;> fin_cases j <;> simp at h hi ⊢ <;> constructor <;> linarith [h.1, h.2])
      hθA (fun z hz => by
        rw [map_add]
        exact hm (A z) ((hV z).2 (hsl z ⟨(hUI (hWU hz)).1 2, (hUI (hWU hz)).2 2⟩))) ?_
    have hWvol : (volume W).toReal = 1 := by
      simp [W, Real.volume_pi_Ioo, Fin.prod_univ_three]
    set G : (Fin 3 → ℝ) → ℝ := fun z => ‖Y k (A z) - Y N₀ (A z)‖ ^ 2
    have hGc : ContinuousOn G (slab L) :=
      (((hYc k).comp A.continuous.continuousOn fun z hz => (hV z).2 hz).sub
        ((hYc N₀).comp A.continuous.continuousOn fun z hz => (hV z).2 hz)).norm.pow 2
    have hI : IntegrableOn (fun z => (3 * a) ^ 2 * G z) (Icc ![-1, -1, c - 1] ![2, 2, c + 2]) :=
      ((hGc.mono fun z hz => hsl z ⟨hz.1 2, hz.2 2⟩).integrableOn_compact
        isCompact_Icc).const_mul _
    have h9 := setIntegral_box_le (L := L) (c := c) (by linarith) (by linarith) hGc
      (fun z => sq_nonneg _)
      fun j hj z hz => by
        simp only [G, map_add, hYper _ j hj _ ((hV z).2 hz)]
    have hCk : dt * ∫ z in neckBox (c - 1) (c + 2), G z ≤
        dt / (4 * (R ^ 2 * 8) * (9 * (3 * a) ^ 2) + 1) := by
      rw [← setIntegral_linearImage A (S := neckBox (c - 1) (c + 2)) measurableSet_Icc
        fun y => ‖Y k y - Y N₀ y‖ ^ 2]
      exact hN k (hN₀.trans hk) N₀ hN₀
    have hle : ∫ z in U, ‖fderiv ℝ (fun z => θ (A z)) z‖ ^ 2 ≤
        (3 * a) ^ 2 * (9 * ∫ z in neckBox (c - 1) (c + 2), G z) := by
      have hiU : IntegrableOn (fun z => ‖fderiv ℝ (fun z => θ (A z)) z‖ ^ 2) U :=
        (((hθA.continuousOn_fderiv_of_isOpen hopen le_rfl).mono fun z hz =>
          hsl z ⟨hz.1 2, hz.2 2⟩).norm.pow 2).integrableOn_compact isCompact_Icc |>.mono_set hUI
      refine (setIntegral_mono_on hiU (hI.mono_set hUI)
        (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet fun z hz => ?_).trans ?_
      · have hzs := (hV z).2 (hsl z ⟨(hUI hz).1 2, (hUI hz).2 2⟩)
        exact norm_fderiv_comp_le ((hθ.differentiableOn (by simp)).differentiableAt
          (hopen.mem_nhds hzs)) (d := Y k (A z) - Y N₀ (A z)) (fun j => hd _ hzs j)
      · refine (setIntegral_mono_set hI (ae_of_all _ fun z => by positivity)
          hUI.eventuallyLE).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h9 (sq_nonneg _)
    rw [hWvol, mul_one, finrank_fin_fun, show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hK : ∫ z in neckBox (c - 1) (c + 2), G z ≤
        1 / (4 * (R ^ 2 * 8) * (9 * (3 * a) ^ 2) + 1) := by
      refine le_of_mul_le_mul_left ?_ hdt
      rwa [mul_one_div]
    set K := 4 * (R ^ 2 * 8) * (9 * (3 * a) ^ 2)
    have h1 : K * (1 / (K + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (R ^ 2 * 8))
    have h3 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ K)
    nlinarith [Real.pi_gt_three]
  -- the shifts
  set U' : Set (Fin 3 → ℝ) := univ.pi fun i => Ioo (![0, 0, -T] i) (![1, 1, T] i)
  have hU' : U' ⊆ neckBox (-T) T := fun z hz =>
    ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩
  have hsl' : ∀ z ∈ neckBox (-T) T, z ∈ slab L := fun z hz => by
    have h := (mem_neckBox.1 hz).2.2
    rw [mem_slab, abs_lt]
    constructor <;> linarith [h.1, h.2]
  have hshift : ∀ k ≥ N₀, ∃ θ : (Fin 3 → ℝ) → ℝ, ContDiffOn ℝ ∞ θ (slab L) ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ y ∈ slab L, θ (y + A (Pi.single i 1)) = θ y) ∧
      (∀ y ∈ slab L, Q k y = Q N₀ y * Complex.exp (θ y * Complex.I)) ∧
      (∀ y ∈ slab L, ∀ i, fderiv ℝ θ y (Pi.single i 1) = Y k y i - Y N₀ y i) ∧
      ∫ z in neckBox (-T) T, θ (A z) ^ 2 ≤ 2 * (R ^ 2 * 8 * ((3 * a) ^ 2 * (4 * (B / dt)))) +
        2 * ((2 * Real.pi) ^ 2 * (volume U').toReal) := by
    intro k hk
    obtain ⟨θ₀, hθ₀, hexp₀, hd₀⟩ := hquot k N₀
    have hθA : ContDiffOn ℝ 1 (fun z => θ₀ (A z)) (slab L) :=
      (hθ₀.of_le (by simp)).comp A.contDiff.contDiffOn fun z hz => (hV z).2 hz
    obtain ⟨m, hm⟩ := PeriodicPhase.exists_shift_integral_sq_le volume hopen (U := U')
      (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      (univ_pi_nonempty_iff.2 fun j => nonempty_Ioo.2 (by
        fin_cases j <;> simp
        linarith))
      ((Metric.isBounded_Icc _ _).subset hU') (convex_pi fun _ _ => convex_Ioo _ _)
      ((closure_minimal hU' isClosed_Icc).trans hsl') (R := R)
      (fun x hx z hz => (pi_norm_le_iff_of_nonneg (by linarith [hc, hc'])).2 fun j => by
        have h1 := hx j (mem_univ j)
        have h2 := hz j (mem_univ j)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        fin_cases j <;> simp at h1 h2 ⊢ <;> constructor <;>
          linarith [h1.1, h1.2, h2.1, h2.2, hc, hc']) hθA
    refine ⟨fun y => θ₀ y + m * (2 * Real.pi), hθ₀.add contDiffOn_const, fun i hi y hy => by
      simp only [hperiod k hk θ₀ hθ₀ hexp₀ hd₀ i hi y hy], fun y hy => ?_,
      fun y hy i => by rw [fderiv_add_const]; exact hd₀ y hy i, ?_⟩
    · rw [hexp₀ y hy, Complex.ofReal_add, add_mul, Complex.exp_add,
        show Complex.exp ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 by
          push_cast
          rw [show (m : ℂ) * (2 * Real.pi) * Complex.I = m * (2 * Real.pi * Complex.I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I m, mul_one]
    have hae : neckBox (-T) T =ᵐ[volume] U' :=
      (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))).symm
    rw [setIntegral_congr_set hae]
    refine hm.trans ?_
    rw [finrank_fin_fun, show (2 : ℝ) ^ 3 = 8 by norm_num]
    refine add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)) _
    have hYsq : ∀ j, IntegrableOn (fun z => ‖Y j (A z)‖ ^ 2) (neckBox (-T) T) := fun j =>
      ((((hYc j).comp A.continuous.continuousOn fun z hz => (hV z).2 hz).mono
        hsl').norm.pow 2).integrableOn_compact isCompact_Icc
    have hi1 : IntegrableOn (fun z => (3 * a) ^ 2 * (2 * ‖Y k (A z)‖ ^ 2 + 2 * ‖Y N₀ (A z)‖ ^ 2))
        (neckBox (-T) T) := (((hYsq k).const_mul 2).add ((hYsq N₀).const_mul 2)).const_mul _
    have hiU : IntegrableOn (fun z => ‖fderiv ℝ (fun z => θ₀ (A z)) z‖ ^ 2) U' :=
      ((((hθA.continuousOn_fderiv_of_isOpen hopen le_rfl).mono hsl').norm.pow 2)
        |>.integrableOn_compact isCompact_Icc).mono_set hU'
    refine (setIntegral_mono_on hiU (hi1.mono_set hU')
      (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet fun z hz => ?_).trans ?_
    · have hzs := (hV z).2 (hsl' z (hU' hz))
      refine (norm_fderiv_comp_le ((hθ₀.differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hzs)) (d := Y k (A z) - Y N₀ (A z)) fun j => hd₀ _ hzs j).trans
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      nlinarith [norm_sub_le (Y k (A z)) (Y N₀ (A z)), norm_nonneg (Y k (A z) - Y N₀ (A z)),
        sq_nonneg (‖Y k (A z)‖ - ‖Y N₀ (A z)‖)]
    · refine (setIntegral_mono_set hi1 (ae_of_all _ fun z => by positivity)
        hU'.eventuallyLE).trans ?_
      rw [integral_const_mul, integral_add ((hYsq k).const_mul 2) ((hYsq N₀).const_mul 2),
        integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hb : ∀ j, ∫ z in neckBox (-T) T, ‖Y j (A z)‖ ^ 2 ≤ B / dt := fun j => by
        rw [le_div_iff₀ hdt, mul_comm, ← setIntegral_linearImage A (S := neckBox (-T) T)
          measurableSet_Icc fun y => ‖Y j y‖ ^ 2]
        exact hB j
      linarith [hb k, hb N₀]
  choose! θ hθ hθper hθexp hθd hθle using hshift
  refine ⟨fun k => (slab L).indicator (θ k), dt * (2 * (R ^ 2 * 8 * ((3 * a) ^ 2 * (4 * (B / dt))))
    + 2 * ((2 * Real.pi) ^ 2 * (volume U').toReal)), fun k hk => ?_⟩
  have heq : ∀ y ∈ slab L, (slab L).indicator (θ k) y = θ k y := fun y hy => indicator_of_mem hy _
  dsimp only
  refine ⟨(hθ k hk).congr heq, fun i hi y => ?_, fun y hy => by
    rw [heq y hy]; exact hθexp k hk y hy, fun y hy i => ?_, ?_⟩
  · by_cases hy : y ∈ slab L
    · rw [heq y hy, heq _ (hadd hi hy), hθper k hk i hi y hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (by
        simpa [mem_slab, hA2, Pi.single_eq_of_ne (Ne.symm hi)] using h)]
  · have hev : (slab L).indicator (θ k) =ᶠ[𝓝 y] θ k :=
      eventually_of_mem (hopen.mem_nhds hy) heq
    rw [hev.fderiv_eq]
    exact hθd k hk y hy i
  · rw [setIntegral_linearImage A (S := neckBox (-T) T) measurableSet_Icc
      fun y => (slab L).indicator (θ k) y ^ 2,
      setIntegral_congr_fun (s := neckBox (-T) T) measurableSet_Icc
        (g := fun z => θ k (A z) ^ 2) fun z hz => by
          show _ ^ 2 = _
          rw [heq _ ((hV z).2 (hsl' z hz))]]
    exact mul_le_mul_of_nonneg_left (hθle k hk) hdt.le

end SeibergWitten.Cylinder

end
