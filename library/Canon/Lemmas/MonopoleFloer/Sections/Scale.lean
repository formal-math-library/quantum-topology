/-
Functions on a scale of norms which are smooth along smooth families.
-/
import Canon.Lemmas.Analysis.SpecialCurve
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smoothness along families

A vector space has a scale of norms.  A sequence which is small in them lies on a curve which is
smooth in all of them.  So a function which is smooth along families with finitely many parameters
is Lipschitz continuous for one of the norms, and it is differentiable for one of them.

## Main results

* `MonopoleFloer.exists_contDiff_curve`: a curve through a sequence.
* `MonopoleFloer.exists_norm_sub_le_of_families`: Lipschitz continuity in some norm.
* `MonopoleFloer.exists_derivative_of_families`: differentiability in some norm.
* `MonopoleFloer.tendsto_of_families`: continuity.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace MonopoleFloer

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℝ (H n)]
  {ι : ∀ n, V →ₗ[ℝ] H n}

/-- A curve which is smooth in all norms runs through a sequence which is small in them. -/
theorem exists_contDiff_curve [∀ n, CompleteSpace (H n)] {u : ℕ → V}
    (hu : ∀ j, ∀ n ≤ j, ‖ι n (u j)‖ ≤ SpecialCurve.size j) :
    ∃ σ : ℝ → V, (∀ n, ContDiff ℝ ∞ fun t => ι n (σ t)) ∧ σ 0 = 0 ∧
      ∀ j : ℕ, σ (2⁻¹ ^ j) = u j := by
  let B : ContDiffBump (8 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩
  have hB (m : ℕ) : ∃ C : ℝ, ∀ t, ‖iteratedDeriv m B t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (B.hasCompactSupport.iteratedFDeriv m).exists_bound_of_continuous
      (B.contDiff.continuous_iteratedFDeriv (m := m) (n := m) le_rfl)
    exact ⟨C, fun t => norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm.trans_le (hC t)⟩
  choose C hC using hB
  have hBc (c : ℝ) : ContDiff ℝ ∞ fun t => B (c * t) := B.contDiff.comp (contDiff_const_smul c)
  -- the bumps have disjoint supports
  have h0 {x : ℝ} (hx : B x ≠ 0) : x ∈ Ioo 6 10 := by
    have h1 : dist x 8 < 2 := lt_of_not_ge fun h => hx (B.zero_of_le_dist h)
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith
  have h1 {i j : ℕ} {t : ℝ} (hij : i < j) (hi : B (2 ^ (i + 3) * t) ≠ 0) :
      B (2 ^ (j + 3) * t) = 0 := by
    by_contra hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h2 : (2 : ℝ) ^ (i + d + 1 + 3) * t = 2 ^ (d + 1) * (2 ^ (i + 3) * t) := by ring
    have h3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    have h4 := h0 hj
    rw [h2, pow_succ] at h4
    nlinarith [h4.2, (h0 hi).1]
  have hfin (t : ℝ) : {j : ℕ | B (2 ^ (j + 3) * t) ≠ 0}.Finite :=
    Set.Subsingleton.finite fun i hi j hj => by
      by_contra hij
      obtain h | h := lt_or_gt_of_ne hij
      · exact hj (h1 h hi)
      · exact hi (h1 h hj)
  have hsupp (t : ℝ) : (Function.support fun j : ℕ => B (2 ^ (j + 3) * t) • u j).Finite :=
    (hfin t).subset fun j hj h => hj (by simp [h])
  refine ⟨fun t => ∑ᶠ j : ℕ, B (2 ^ (j + 3) * t) • u j, fun n => ?_, ?_, fun l => ?_⟩
  · have h2 (t : ℝ) : ι n (∑ᶠ j : ℕ, B (2 ^ (j + 3) * t) • u j) =
        ∑' j : ℕ, B (2 ^ (j + 3) * t) • ι n (u j) := by
      rw [tsum_eq_finsum ((hfin t).subset fun j hj h => hj (by simp [h])),
        ← LinearMap.toAddMonoidHom_coe, AddMonoidHom.map_finsum _ (hsupp t)]
      simp
    simp_rw [h2]
    refine contDiff_tsum_of_eventually (v := fun m j => C m * 2⁻¹ ^ j)
      (fun j => (hBc _).smul contDiff_const)
      (fun m _ => (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      fun m _ => ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max m n)] with j hj t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_smul_const ((hBc _).of_le (mod_cast le_top)).contDiffAt,
      iteratedDeriv_comp_const_mul B.contDiff, norm_smul, norm_mul, norm_pow,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ((2 : ℝ) ^ (j + 3)) ^ j * C m * SpecialCurve.size j := by
          gcongr
          · exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hC m 0))
          · exact one_le_pow₀ one_le_two
          · exact (le_max_left m n).trans hj
          · exact hC m _
          · exact hu j n ((le_max_right m n).trans hj)
      _ = C m * 2⁻¹ ^ j := by
          rw [SpecialCurve.size, inv_pow]
          field_simp
  · have h2 : B (0 : ℝ) = 0 := by
      by_contra h
      exact absurd (h0 h).1 (by norm_num)
    simp [h2]
  · have h2 : (2 : ℝ) ^ (l + 3) * 2⁻¹ ^ l = 8 := by
      rw [pow_add, inv_pow]
      field_simp
      norm_num
    have h3 : B ((2 : ℝ) ^ (l + 3) * 2⁻¹ ^ l) = 1 := by
      rw [h2, B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
    beta_reduce
    rw [finsum_eq_single _ l fun j hj => ?_, h3, one_smul]
    obtain h | h := lt_or_gt_of_ne hj
    · by_contra h4
      exact one_ne_zero (h3.symm.trans (h1 h fun h5 => h4 (by rw [h5, zero_smul])))
    · rw [h1 h (by rw [h3]; exact one_ne_zero), zero_smul]

/-- A function which is smooth along families with two parameters is **Lipschitz continuous for one
of the norms**. -/
theorem exists_norm_sub_le_of_families [∀ n, CompleteSpace (H n)] {g : V → E} {v₀ : V}
    (hι : ∀ n, Function.Injective (ι n)) (hmono : ∀ m n, m ≤ n → ∃ C, ∀ v, ‖ι m v‖ ≤ C * ‖ι n v‖)
    (hg : ∀ c : (Fin 2 → ℝ) → V, (∀ n, ContDiff ℝ ∞ fun x => ι n (c x)) → c 0 = v₀ →
      ContDiffAt ℝ 1 (fun x => g (c x)) 0) :
    ∃ n, ∃ r > 0, ∃ C, ∀ v v', ‖ι n (v - v₀)‖ < r → ‖ι n (v' - v₀)‖ < r →
      ‖g v - g v'‖ ≤ C * ‖ι n (v - v')‖ := by
  by_contra! hcon
  choose! A hA using hmono
  -- vectors of norm at most `ε j` for the norm of order `j` are small enough
  obtain ⟨ε, hε, hε1, hεA⟩ : ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ (∀ j, ε j ≤ 2⁻¹ ^ j) ∧
      ∀ j v, ‖ι j v‖ ≤ ε j → ∀ n ≤ j, ‖ι n v‖ ≤ SpecialCurve.size j := by
    have hs (j : ℕ) : 0 < 1 + ∑ n ∈ Finset.range (j + 1), |A n j| :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨fun j =>
        min (2⁻¹ ^ j) (SpecialCurve.size j / (1 + ∑ n ∈ Finset.range (j + 1), |A n j|)),
      fun j => lt_min (by positivity) (div_pos (SpecialCurve.size_pos j) (hs j)),
      fun j => min_le_left _ _, fun j v hv n hn => ?_⟩
    have h1 := (le_div_iff₀ (hs j)).1 (hv.trans (min_le_right _ _))
    have h2 := Finset.single_le_sum (f := fun n => |A n j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (show n < j + 1 by omega))
    have h3 := mul_le_mul_of_nonneg_right ((le_abs_self (A n j)).trans h2) (norm_nonneg (ι j v))
    linarith [hA n j hn v, norm_nonneg (ι j v)]
  choose v w hv hw hvw using fun j => hcon j (ε j ^ 2 / 2) (by have := hε j; positivity) (ε j ^ 2)⁻¹
  have hε2 (j : ℕ) : ε j ^ 2 / 2 ≤ ε j := by
    have := (hε1 j).trans (pow_le_one₀ (n := j) (by norm_num) (by norm_num))
    nlinarith [hε j]
  have hd (j : ℕ) : 0 < ‖ι j (v j - w j)‖ := norm_pos_iff.2 fun h => by
    have h1 : v j = w j := sub_eq_zero.1 (hι j (h.trans (map_zero _).symm))
    have h2 := hvw j
    rw [h1] at h2
    simp at h2
  set T : ℕ → ℝ := fun j => ‖ι j (v j - w j)‖ / ε j with hT
  obtain ⟨σ, hσ, hσ0, hσj⟩ := exists_contDiff_curve (ι := ι) (u := fun j => w j - v₀)
    fun j => hεA j _ ((hw j).le.trans (hε2 j))
  obtain ⟨τ, hτ, hτ0, hτj⟩ := exists_contDiff_curve (ι := ι) (u := fun j => (T j)⁻¹ • (v j - w j))
    fun j => hεA j _ (by
      rw [map_smul, norm_smul, norm_inv, hT, Real.norm_of_nonneg (by have := hε j; positivity),
        inv_div, div_mul_cancel₀ _ (hd j).ne'])
  obtain ⟨K, s, hs, hK⟩ := (hg (fun x => v₀ + σ (x 0) + x 1 • τ (x 0)) (fun n => by
    simp only [map_add, map_smul]
    exact (contDiff_const.add ((hσ n).comp (contDiff_apply ℝ ℝ 0))).add
      ((contDiff_apply ℝ ℝ 1).smul ((hτ n).comp (contDiff_apply ℝ ℝ 0))))
    (by simp [hσ0])).exists_lipschitzOnWith
  have hTε (j : ℕ) : T j ≤ ε j := by
    have h1 := norm_sub_le (ι j (v j - v₀)) (ι j (w j - v₀))
    rw [← map_sub, sub_sub_sub_cancel_right] at h1
    exact (div_le_iff₀ (hε j)).2 (by nlinarith [hv j, hw j])
  have h2 : Tendsto (fun j : ℕ => (2⁻¹ : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hT0 (j : ℕ) : 0 < T j := div_pos (hd j) (hε j)
  have h3 : Tendsto T atTop (𝓝 0) :=
    squeeze_zero (fun j => (hT0 j).le) (fun j => (hTε j).trans (hε1 j)) h2
  have h4 : Tendsto (fun j => ![(2⁻¹ : ℝ) ^ j, T j]) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    fin_cases i
    exacts [h2, h3]
  have h5 : Tendsto (fun j => ![(2⁻¹ : ℝ) ^ j, 0]) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    fin_cases i
    exacts [h2, tendsto_const_nhds]
  obtain ⟨j, h6, h7, h8⟩ := ((h4.eventually_mem hs).and ((h5.eventually_mem hs).and
    ((h2.const_mul (K : ℝ)).eventually_lt_const (show (K : ℝ) * 0 < 1 by simp)))).exists
  have h9 := hK.dist_le_mul _ h6 _ h7
  have h10 : dist ![(2⁻¹ : ℝ) ^ j, T j] ![2⁻¹ ^ j, 0] ≤ T j :=
    (dist_pi_le_iff (hT0 j).le).2 fun i => by
      fin_cases i
      · simpa using (hT0 j).le
      · simp [abs_of_pos (hT0 j)]
  have h11 : v₀ + σ (2⁻¹ ^ j) + T j • τ (2⁻¹ ^ j) = v j := by
    rw [hσj, hτj, smul_inv_smul₀ (hT0 j).ne']
    abel
  have h12 : v₀ + σ (2⁻¹ ^ j) + (0 : ℝ) • τ (2⁻¹ ^ j) = w j := by
    rw [hσj, zero_smul]
    abel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h11, h12, dist_eq_norm (g (v j))] at h9
  have h13 := (hvw j).trans_le (h9.trans (mul_le_mul_of_nonneg_left h10 K.coe_nonneg))
  have h14 : (ε j ^ 2)⁻¹ * ‖ι j (v j - w j)‖ = T j / ε j := by
    rw [hT]
    field_simp
  rw [h14, div_lt_iff₀ (hε j)] at h13
  have h15 := mul_lt_mul_of_pos_left
    ((mul_le_mul_of_nonneg_left (hε1 j) K.coe_nonneg).trans_lt h8) (hT0 j)
  linarith

/-- The norms of pairs increase up to constants. -/
private theorem exists_norm_prodMap_le {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {H' : ℕ → Type*}
    [∀ n, NormedAddCommGroup (H' n)] [∀ n, NormedSpace ℝ (H' n)] {ι' : ∀ n, V' →ₗ[ℝ] H' n}
    (h : ∀ m n, m ≤ n → ∃ C, ∀ v, ‖ι m v‖ ≤ C * ‖ι n v‖)
    (h' : ∀ m n, m ≤ n → ∃ C, ∀ v, ‖ι' m v‖ ≤ C * ‖ι' n v‖) (m n : ℕ) (hmn : m ≤ n) :
    ∃ C, ∀ v, ‖(ι m).prodMap (ι' m) v‖ ≤ C * ‖(ι n).prodMap (ι' n) v‖ := by
  obtain ⟨C, hC⟩ := h m n hmn
  obtain ⟨C', hC'⟩ := h' m n hmn
  have h2 : 0 ≤ max 0 (max C C') := le_max_left _ _
  refine ⟨max 0 (max C C'), fun v => ?_⟩
  rw [LinearMap.prodMap_apply, LinearMap.prodMap_apply, Prod.norm_def, Prod.norm_def,
    mul_max_of_nonneg _ _ h2]
  exact max_le_max ((hC _).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)))
    ((hC' _).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)))

section Derivative

variable {F : Type*} {s : F → V → E}

/-- The derivative of a function at a vector in a direction. -/
private def slope (s : F → V → E) (x : F × V × V) : E :=
  deriv (fun t : ℝ => s x.1 (x.2.1 + t • x.2.2)) 0

/-- The derivative in a multiple of a direction. -/
private theorem slope_smul (κ : F) (w h : V) (c : ℝ) :
    slope s (κ, w, c • h) = c • slope s (κ, w, h) := by
  have h1 := deriv_comp_mul_left c (fun t : ℝ => s κ (w + t • h)) 0
  rw [mul_zero] at h1
  simpa only [slope, smul_smul, mul_comm _ c] using h1

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V}
  (hs : ∀ {k : ℕ} (κ : (Fin k → ℝ) → F) (z : (Fin k → ℝ) → V), ContDiff ℝ ∞ κ →
    (∀ n, ContDiff ℝ ∞ fun x => ι n (z x)) → z 0 ∈ U → ContDiffAt ℝ ∞ (fun x => s (κ x) (z x)) 0)
include hs

/-- The derivative is smooth along families. -/
private theorem contDiffAt_slope {c : (Fin 2 → ℝ) → F × V × V}
    (hc : ContDiff ℝ ∞ fun x => (c x).1) (hc' : ∀ n, ContDiff ℝ ∞ fun x => ι n (c x).2.1)
    (hc'' : ∀ n, ContDiff ℝ ∞ fun x => ι n (c x).2.2) (h0 : (c 0).2.1 ∈ U) :
    ContDiffAt ℝ 1 (fun x => slope s (c x)) 0 := by
  let π (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]
  have hπ : ContDiff ℝ ∞ π := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ ℝ 0, contDiff_apply ℝ ℝ 1]
  have hπ0 : π 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  let G (x : Fin 3 → ℝ) : E := s (c (π x)).1 ((c (π x)).2.1 + x 2 • (c (π x)).2.2)
  have hG : ContDiffAt ℝ ∞ G 0 := hs _ _ (hc.comp hπ) (fun n => by
    simp only [map_add, map_smul]
    exact ((hc' n).comp hπ).add ((contDiff_apply ℝ ℝ 2).smul ((hc'' n).comp hπ))) (by
      simpa [hπ0] using h0)
  let j (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, 0]
  have hj : ContDiff ℝ ∞ j := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ ℝ 0, contDiff_apply ℝ ℝ 1, contDiff_const]
  have hj0 : j 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G (j x) ![0, 0, 1]) 0 := by
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ G) (j 0) := by
      rw [hj0]
      exact hG.fderiv_right (by simp)
    exact (h2.comp 0 hj.contDiffAt).clm_apply contDiffAt_const
  refine (h1.of_le (mod_cast le_top)).congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ y in 𝓝 (j 0), ContDiffAt ℝ 1 G y := by
    rw [hj0]
    exact (hG.of_le (mod_cast le_top)).eventually (by simp)
  filter_upwards [hj.continuous.continuousAt.eventually h2] with x hx
  have h3 : HasDerivAt (fun t : ℝ => ![x 0, x 1, t]) ![0, 0, 1] 0 := hasDerivAt_pi.2 fun i => by
    fin_cases i
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id _]
  have h4 := (hx.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  refine (Eq.trans ?_ h4.deriv)
  have h5 (t : ℝ) : π ![x 0, x 1, t] = x := by
    ext i
    fin_cases i <;> rfl
  simp [slope, Function.comp_def, G, h5]

/-- The function is differentiable in every direction. -/
private theorem hasDerivAt_slope (κ : F) {w : V} (hw : w ∈ U) (h : V) :
    HasDerivAt (fun t : ℝ => s κ (w + t • h)) (slope s (κ, w, h)) 0 := by
  have h1 : ContDiffAt ℝ ∞ (fun x : Fin 1 → ℝ => s κ (w + x 0 • h)) 0 :=
    hs (fun _ => κ) _ contDiff_const (fun n => by
      simp only [map_add, map_smul]
      exact contDiff_const.add ((contDiff_apply ℝ ℝ 0).smul contDiff_const)) (by simpa using hw)
  have h2 : ContDiff ℝ ∞ fun (t : ℝ) (_ : Fin 1) => t := contDiff_pi.2 fun _ => contDiff_id
  exact ((h1.comp (0 : ℝ) h2.contDiffAt).differentiableAt (by simp)).hasDerivAt

/-- The derivative in a sum of directions. -/
private theorem slope_add (κ : F) {w : V} (hw : w ∈ U) (h h' : V) :
    slope s (κ, w, h + h') = slope s (κ, w, h) + slope s (κ, w, h') := by
  let G (x : Fin 2 → ℝ) : E := s κ (w + (x 0 • h + x 1 • h'))
  have h1 : ContDiffAt ℝ ∞ G 0 := hs (fun _ => κ) _ contDiff_const (fun n => by
    simp only [map_add, map_smul]
    exact contDiff_const.add (((contDiff_apply ℝ ℝ 0).smul contDiff_const).add
      ((contDiff_apply ℝ ℝ 1).smul contDiff_const))) (by simpa using hw)
  have h2 (v : Fin 2 → ℝ) : slope s (κ, w, v 0 • h + v 1 • h') = fderiv ℝ G 0 v := by
    have h3 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h4 := (h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3
      (by simp)
    refine Eq.trans ?_ h4.deriv
    simp [slope, Function.comp_def, G, smul_smul]
  have h5 := (fderiv ℝ G 0).map_add ![1, 0] ![0, 1]
  rw [← h2, ← h2, ← h2] at h5
  simpa using h5

/-- A function which is smooth along smooth families is **differentiable in some norm**. -/
theorem exists_derivative_of_families [∀ n, CompleteSpace (H n)] [CompleteSpace F]
    (hι : ∀ n, Function.Injective (ι n)) (hmono : ∀ m n, m ≤ n → ∃ C, ∀ v, ‖ι m v‖ ≤ C * ‖ι n v‖)
    {v₀ : V} {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hU : ∀ v, ‖ι m (v - v₀)‖ < δ → v ∈ U) (κ₀ : F) :
    ∃ L : V →ₗ[ℝ] E, (∀ v, HasDerivAt (fun t : ℝ => s κ₀ (v₀ + t • v)) (L v) 0) ∧
      ∃ n₀, ∀ n ≥ n₀, (∃ C, ∀ v, ‖L v‖ ≤ C * ‖ι n v‖) ∧ ∀ η > 0, ∃ r > 0, ∀ κ v v',
        ‖κ - κ₀‖ < r → ‖ι n (v - v₀)‖ < r → ‖ι n (v' - v₀)‖ < r →
          ‖s κ v - s κ v' - L (v - v')‖ ≤ η * ‖ι n (v - v')‖ := by
  have hv₀ : v₀ ∈ U := hU v₀ (by simpa using hδ)
  -- the slopes are Lipschitz continuous in some norm
  obtain ⟨k, r, hr, C, hC⟩ := exists_norm_sub_le_of_families (v₀ := (κ₀, v₀, (0 : V)))
    (ι := fun n => (LinearMap.id (R := ℝ) (M := F)).prodMap ((ι n).prodMap (ι n))) (g := slope s)
    (fun n => Function.injective_id.prodMap ((hι n).prodMap (hι n)))
    (exists_norm_prodMap_le (fun _ _ _ => ⟨1, fun _ => (one_mul _).ge⟩)
      (exists_norm_prodMap_le hmono hmono))
    fun c hc hc0 => contDiffAt_slope hs (hc 0).fst (fun n => (hc n).snd.fst)
      (fun n => (hc n).snd.snd) (by rwa [hc0])
  have hC' {κ : F} {w h h' : V} (hκ : ‖κ - κ₀‖ < r) (hw : ‖ι k (w - v₀)‖ < r) (hh : ‖ι k h‖ < r)
      (hh' : ‖ι k h'‖ < r) : ‖slope s (κ, w, h) - slope s (κ₀, v₀, h')‖ ≤
        |C| * max ‖κ - κ₀‖ (max ‖ι k (w - v₀)‖ ‖ι k (h - h')‖) := by
    have h1 := hC (κ, w, h) (κ₀, v₀, h')
      (by simpa [Prod.norm_def] using ⟨hκ, by simpa using hw, hh⟩) (by simpa [Prod.norm_def, hr])
    refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans_eq ?_)
    simp [Prod.norm_def]
  have h0 (κ : F) (w : V) : slope s (κ, w, 0) = 0 := by simpa using slope_smul (s := s) κ w 0 0
  -- all directions are multiples of short ones
  have hscale (h : V) : h = 0 ∨ ∃ c > 0, ‖ι k (c • h)‖ < r ∧ 2 * c * ‖ι k h‖ = r := by
    refine or_iff_not_imp_left.2 fun hh => ?_
    have h1 : 0 < ‖ι k h‖ := norm_pos_iff.2 fun h => hh (hι k (h.trans (map_zero _).symm))
    have h2 : r / (2 * ‖ι k h‖) * ‖ι k h‖ = r / 2 := by field_simp
    refine ⟨r / (2 * ‖ι k h‖), by positivity, ?_, by linarith⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), h2]
    linarith
  have hL (h : V) : ‖slope s (κ₀, v₀, h)‖ ≤ |C| * ‖ι k h‖ := by
    obtain rfl | ⟨c, hc, h1, -⟩ := hscale h
    · simp [h0]
    · have h2 := hC' (κ := κ₀) (w := v₀) (h' := 0) (by simpa) (by simpa) h1 (by simpa)
      rw [slope_smul, h0, sub_zero, norm_smul, Real.norm_of_nonneg hc.le] at h2
      simp only [sub_self, norm_zero, map_zero, sub_zero, map_smul, norm_smul,
        Real.norm_of_nonneg hc.le] at h2
      rw [max_eq_right (by positivity), max_eq_right (by positivity)] at h2
      exact le_of_mul_le_mul_left (h2.trans_eq (by ring)) hc
  have hD {κ : F} {w : V} (hκ : ‖κ - κ₀‖ < r) (hw : ‖ι k (w - v₀)‖ < r) (h : V) :
      ‖slope s (κ, w, h) - slope s (κ₀, v₀, h)‖ ≤
        2 * |C| / r * max ‖κ - κ₀‖ ‖ι k (w - v₀)‖ * ‖ι k h‖ := by
    obtain rfl | ⟨c, hc, h1, h2⟩ := hscale h
    · simp [h0]
    · have h3 := hC' hκ hw h1 h1
      rw [slope_smul, slope_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, sub_self,
        map_zero, norm_zero, max_eq_left (norm_nonneg _)] at h3
      refine le_of_mul_le_mul_left (h3.trans_eq ?_) hc
      have h4 : ‖ι k h‖ ≠ 0 := fun h => hr.ne (by rw [← h2, h, mul_zero])
      rw [← h2]
      field_simp
  let L : V →ₗ[ℝ] E :=
    { toFun := fun h => slope s (κ₀, v₀, h)
      map_add' := slope_add hs κ₀ hv₀
      map_smul' := fun c h => slope_smul κ₀ v₀ h c }
  refine ⟨L, hasDerivAt_slope hs κ₀ hv₀, max k m, fun n hn => ?_⟩
  obtain ⟨A, hA⟩ := hmono k n ((le_max_left k m).trans hn)
  obtain ⟨A', hA'⟩ := hmono m n ((le_max_right k m).trans hn)
  refine ⟨⟨|C| * A, fun h => (hL h).trans ?_⟩, fun η hη => ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA h) (abs_nonneg C)
  obtain ⟨B, hB, hAB, hAB'⟩ : ∃ B ≥ 1, A ≤ B ∧ A' ≤ B :=
    ⟨max 1 (max A A'), by simp, by simp, by simp⟩
  have ht (x : ℝ) : Tendsto (fun ρ : ℝ => x * ρ) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨⟨h1, h2⟩, h3⟩, hρ⟩ := (((((ht B).eventually_lt_const hr).and
    ((ht B).eventually_lt_const hδ)).and ((ht (2 * |C| / r * B * B)).eventually_lt_const hη)).and
      self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  refine ⟨ρ, hρ, fun κ v v' hκ hv hv' => ?_⟩
  have hκr : ‖κ - κ₀‖ < r := by nlinarith
  have hw {t : ℝ} (ht : t ∈ Icc 0 1) : ‖ι n (v' + t • (v - v') - v₀)‖ < ρ := by
    have h4 := convex_ball (0 : H n) ρ (mem_ball_zero_iff.2 hv') (mem_ball_zero_iff.2 hv)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rw [← map_smul, ← map_smul, ← map_add, mem_ball_zero_iff] at h4
    rwa [show v' + t • (v - v') - v₀ = (1 - t) • (v' - v₀) + t • (v - v₀) by module]
  have hwB {A : ℝ} (hA : A ≤ B) {w : V} {j : ℕ} (h : ‖ι j w‖ ≤ A * ‖ι n w‖) :
      ‖ι j w‖ ≤ B * ‖ι n w‖ := h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => s κ (v' + t • (v - v')) - t • L (v - v'))
    (f' := fun t => slope s (κ, v' + t • (v - v'), v - v') - L (v - v'))
    (C := η * ‖ι n (v - v')‖) (fun t ht => ?_) fun t ht => ?_
  · simp only [one_smul, zero_smul, sub_zero, add_zero, add_sub_cancel] at h4
    rwa [sub_right_comm] at h4
  · have h5 : v' + t • (v - v') ∈ U := hU _ ((hwB hAB' (hA' _)).trans_lt (by nlinarith [hw ht]))
    have h6 := HasDerivAt.comp_sub_const t t
      (by simpa using hasDerivAt_slope hs κ h5 (v - v'))
    have h7 (τ : ℝ) : v' + t • (v - v') + (τ - t) • (v - v') = v' + τ • (v - v') := by module
    simp only [h7] at h6
    have h8 := (hasDerivAt_id' t).smul_const (L (v - v'))
    rw [one_smul] at h8
    exact (h6.sub h8).hasDerivWithinAt
  · have h5 := hw (Ico_subset_Icc_self ht)
    have h6 := hwB hAB (hA (v' + t • (v - v') - v₀))
    refine (hD hκr (h6.trans_lt (by nlinarith)) (v - v')).trans ?_
    have h7 : max ‖κ - κ₀‖ ‖ι k (v' + t • (v - v') - v₀)‖ ≤ B * ρ :=
      max_le (by nlinarith) (by nlinarith)
    calc _ ≤ 2 * |C| / r * (B * ρ) * (B * ‖ι n (v - v')‖) := by
          gcongr
          exact hwB hAB (hA _)
      _ ≤ η * ‖ι n (v - v')‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- A function which is smooth along smooth families is **continuous**. -/
theorem tendsto_of_families [∀ n, CompleteSpace (H n)] [CompleteSpace F]
    (hι : ∀ n, Function.Injective (ι n)) (hmono : ∀ m n, m ≤ n → ∃ C, ∀ v, ‖ι m v‖ ≤ C * ‖ι n v‖)
    {v₀ : V} (hv₀ : v₀ ∈ U) {α : Type*} {l : Filter α} {κ : α → F} {κ₀ : F}
    (hκ : Tendsto κ l (𝓝 κ₀)) {v : α → V}
    (hv : ∀ n, Tendsto (fun i => ι n (v i)) l (𝓝 (ι n v₀))) :
    Tendsto (fun i => s (κ i) (v i)) l (𝓝 (s κ₀ v₀)) := by
  obtain ⟨k, r, hr, C, hC⟩ := exists_norm_sub_le_of_families (v₀ := (κ₀, v₀))
    (ι := fun n => (LinearMap.id (R := ℝ) (M := F)).prodMap (ι n)) (g := fun x => s x.1 x.2)
    (fun n => Function.injective_id.prodMap (hι n))
    (exists_norm_prodMap_le (fun _ _ _ => ⟨1, fun _ => (one_mul _).ge⟩) hmono)
    fun c hc hc0 => (hs _ _ (hc 0).fst (fun n => (hc n).snd) (by rwa [hc0])).of_le (mod_cast le_top)
  have h1 : Tendsto (fun i => ‖(LinearMap.id (R := ℝ) (M := F)).prodMap (ι k)
      ((κ i, v i) - (κ₀, v₀))‖) l (𝓝 0) := by
    simp_rw [map_sub]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (hκ.prodMk_nhds (hv k))
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((h1.eventually_lt_const hr).mono fun i hi => hC (κ i, v i) (κ₀, v₀) hi (by simpa)) h2)

end Derivative

end MonopoleFloer
