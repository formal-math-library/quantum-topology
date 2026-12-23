/-
Solutions with a large perturbation are near vacua off the zeros of their spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Decay
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.LargeField.Slice

/-!
# Solutions near vacua

Let `α` be the main part of the spinor of a solution with a large perturbation along a unit field
`v`. If `|α|²` is at least `1 / 2` on an open set, then it is close to `1` on compact subsets. The
derivative of `|α|²` along `v` is bounded.

## Main results

* `SeibergWitten.LargeField.exists_forall_one_sub_le_of_unit`: the decay off the zeros, where `v` is
  a unit field.
* `SeibergWitten.LargeField.exists_abs_frameDeriv_le`: the derivative of `|α|²` along `v`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include he in
/-- A smooth function on `Y`, as a constant path, has bounded derivatives. -/
theorem exists_forall_sum_pathDeriv_sq_le {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ M, 1 ≤ M ∧ ∀ t y, ∑ i, pathDeriv e i (fun _ => f) t y ^ 2 ≤ M ∧
      |pathLaplacian e (fun _ => f) t y| ≤ M := by
  have h0 : pathDeriv e none (fun _ : ℝ => f) = fun _ _ => 0 :=
    funext fun t => funext fun y => deriv_const t (f y)
  have h1 (i : Fin 3) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  have h2 (i : Fin 3) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (h1 i)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun y =>
    (∑ i, frameDeriv e i f y ^ 2, ∑ i, frameDeriv e i (frameDeriv e i f) y))
      (((continuous_finsetSum _ fun i _ => (h1 i).continuous.pow 2).prodMk
        (continuous_finsetSum _ fun i _ => (h2 i).continuous)).continuousOn)
  refine ⟨max 1 M, le_max_left _ _, fun t y => ⟨?_, ?_⟩⟩
  · rw [Fintype.sum_option, h0]
    have h3 := (norm_fst_le _).trans ((hM y (mem_univ y)).trans (le_max_right 1 M))
    have h4 := (le_abs_self _).trans h3
    simpa [pathDeriv] using h4
  · have h3 := (norm_snd_le _).trans ((hM y (mem_univ y)).trans (le_max_right 1 M))
    have h5 : pathDeriv e none (fun (_ : ℝ) (_ : Y) => (0 : ℝ)) t y = 0 := deriv_const t _
    rw [pathLaplacian, Fintype.sum_option, h0, h5, zero_add]
    exact h3

include hdir hn hv hb in
/-- **The decay off the zeros.**  If `v` is a unit field and `|α|²` is at least `1 / 2` on an open
set, then `|α|²` is at least `1 - κ / r` on every compact subset, for `r` large. -/
theorem exists_forall_one_sub_le_of_unit [T2Space Y] : ∃ κ, 0 < κ ∧ ∀ U K : Set Y, IsOpen U →
    IsClosed K → K ⊆ U → (∀ y ∈ U, v y ⬝ᵥ v y = 1) → ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ z B,
      IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
        (∀ t, ∀ y ∈ U, 1 / 2 ≤ ‖alphaPath he u v z t y‖ ^ 2) → ∀ t, ∀ y ∈ K,
          1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ / r := by
  obtain ⟨κ, hκ, h⟩ := exists_one_sub_norm_sq_alphaPath_le_of_unit hdir hn hv hb
  refine ⟨2 * κ, by positivity, fun U K hU hK hKU hv1 => ?_⟩
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  obtain ⟨M, hM1, hM⟩ := exists_forall_sum_pathDeriv_sq_le (he := he) f.contMDiff
  have hM0 : 0 < M := by linarith
  have hfs : IsSmoothFunctionFamily fun (_ : ℝ) => ⇑f := isSmoothFunctionFamily_const f.contMDiff
  refine ⟨max (max 1 κ) (24 * (5 * M) ^ 4), fun r hr z B hz hB hU' t y hy => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have h1 (i : Option (Fin 3)) : pathDeriv e i (fun _ y => M⁻¹ * f y) =
      fun t y => M⁻¹ * pathDeriv e i (fun _ => ⇑f) t y := by
    have h2 := pathDeriv_comp (e := e) (φ := fun x => M⁻¹ * x) (by fun_prop) hfs i
    simpa using h2
  have h2 := h r ((le_max_right _ _).trans ((le_max_left _ _).trans hr)) z B hz hB
    (fun _ y => M⁻¹ * f y) (hfs.clm_comp (M⁻¹ • .id ℝ ℝ)) (fun t y => ?_) (fun t y => ?_)
    (fun t y hy => ?_) t y ?_
  · have h3 : Real.exp (-(√r * (M⁻¹ * f y) / 5)) ≤ 1 / r := by
      rw [hf1 hy, Pi.one_apply, mul_one, Real.exp_neg, one_div]
      refine inv_anti₀ hr0 ?_
      have h4 := Real.pow_div_factorial_le_exp (√r * M⁻¹ / 5) (by positivity) 4
      refine le_trans ?_ h4
      have h5 : √r ^ 4 = r ^ 2 := by
        rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr0.le]
      have h6 : (√r * M⁻¹ / 5) ^ 4 = r ^ 2 / (5 * M) ^ 4 := by
        rw [← h5]
        field_simp
      have h7 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h6, h7, div_div, le_div_iff₀ (by positivity), sq]
      exact mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le ((le_max_right _ _).trans hr)) hr0.le
    calc _ ≤ _ := h2
      _ ≤ κ * (1 / r) + κ / r := by gcongr
      _ = _ := by ring
  · simp only [h1, mul_pow]
    rw [← Finset.mul_sum]
    calc _ ≤ M⁻¹ ^ 2 * M := by gcongr; exact (hM t y).1
      _ = M⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ hM1
  · rw [pathLaplacian_const_mul he hfs]
    have h3 := neg_le_of_abs_le (hM t y).2
    have h4 : M⁻¹ * -M ≤ M⁻¹ * pathLaplacian e (fun _ => ⇑f) t y := by gcongr
    have h5 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
    rw [mul_neg, inv_mul_cancel₀ hM0.ne'] at h4
    linarith
  · have h3 : y ∈ U := by
      by_contra h4
      simp [hf0 (mem_compl h4)] at hy
    exact ⟨Filter.eventually_of_mem (hU.mem_nhds h3) hv1, hU' t y h3⟩
  · simp [hf1 hy, hM0]

include hdir hn hv hv1 hb in
/-- **The decay off the zeros** for a unit field. -/
theorem exists_forall_one_sub_le [T2Space Y] : ∃ κ, 0 < κ ∧ ∀ U K : Set Y, IsOpen U → IsClosed K →
    K ⊆ U → ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t, ∀ y ∈ U, 1 / 2 ≤ ‖alphaPath he u v z t y‖ ^ 2) → ∀ t, ∀ y ∈ K,
        1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ / r := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_one_sub_le_of_unit hdir hn hv hb
  exact ⟨κ, hκ, fun U K hU hK hKU => h U K hU hK hKU fun y _ => hv1 y⟩

include hdir hn hv hv1 hb in
/-- **The derivative of `|α|²` along `v` is bounded**, and the others by a multiple of `√r`. -/
theorem exists_abs_frameDeriv_le [T2Space Y] : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ x,
    IsPath he u v b r (fun _ => x) → ∀ y,
      (∀ k, |frameDeriv e k (fun y => 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) y| ≤ κ * √r) ∧
      |∑ k, v y k * frameDeriv e k (fun y => 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) y| ≤
        κ := by
  obtain ⟨κ, hκ, hgr⟩ := exists_gradientNorm_slice_le hdir hn hv hv1 hb
  obtain ⟨l, hl, hsp⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨C, hC, hal⟩ := exists_norm_sum_smul_covariantPath_le (he := he) (b := b) hdir hn hv hv1
  refine ⟨κ + l + 4 * (1 + 2 * κ) + 4 * (C * (κ + 2)), by positivity, fun r hr x hx y => ?_⟩
  have hκC : 0 ≤ C * (κ + 2) := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hκr : κ ≤ r := by linarith
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  obtain ⟨hA, hB⟩ := hgr r hκr x hx 0 y
  obtain ⟨B, hB', -⟩ := exists_slice_le hdir hx
  have hal := hal r _ 0 y (hx.isPathAt 0 y)
  set a : ℝ → Y → Fin 3 → ℝ := fun _ => x.1
  set α := alphaPath he u v fun _ => x
  have hα : IsSmoothFunctionFamily α := isSmoothFunctionFamily_alphaPath hdir hv hx.smooth
  have hm : ‖α 0 y‖ ^ 2 ≤ 2 := by
    have h1 := norm_sq_spinor_eq (he := he) (u := u) (z := fun _ => x) hn hv1 0 y
    have h2 := hsp r hr0 _ B hx (fun _ => hB') 0 y
    linarith [sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
  have hm2 : ‖α 0 y‖ ≤ 2 := by nlinarith [norm_nonneg (α 0 y)]
  have hA' : gradientNorm he u a α 0 y ≤ (1 + 2 * κ) * √r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hr0.le]
    have h1 : κ / r ≤ 1 := (div_le_one hr0).2 hκr
    calc _ ≤ _ := hA
      _ ≤ κ * r * 2 := by gcongr; linarith [sq_nonneg ‖α 0 y‖]
      _ ≤ (1 + 2 * κ) ^ 2 * r := by nlinarith [mul_pos hκ hr0, mul_nonneg (sq_nonneg κ) hr0.le]
  have hd (k : Fin 3) : frameDeriv e k (fun y => 1 - ‖α 0 y‖ ^ 2) y =
      -(2 * ⟪covariantPath he u a (some k) α 0 y, α 0 y⟫) := by
    have h1 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some k) hα hα) 0) y
    have h2 := congrFun (congrFun (pathDeriv_sub (e := e) (u := fun (_ : ℝ) (_ : Y) => (1 : ℝ))
      contMDiff_const (isSmoothFunctionFamily_norm_sq hα) (some k)) 0) y
    have h3 : pathDeriv e (some k) (fun (_ : ℝ) (_ : Y) => (1 : ℝ)) 0 y = 0 :=
      frameDeriv_fun_const e k 1 y
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [h3, zero_sub, h1, real_inner_comm (covariantPath he u a (some k) α 0 y), ← two_mul] at h2
    exact h2
  refine ⟨fun k => ?_, ?_⟩
  · rw [hd, abs_neg, abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (covariantPath he u a (some k) α 0 y) (α 0 y)
    have h2 := (norm_covariantPath_le (he := he) (u := u) (a := a) (f := α) (some k) 0 y).trans hA'
    have h3 : ‖covariantPath he u a (some k) α 0 y‖ * ‖α 0 y‖ ≤ (1 + 2 * κ) * √r * 2 := by gcongr
    calc _ ≤ 4 * (1 + 2 * κ) * √r := by linarith
      _ ≤ _ := by gcongr; linarith
  · have h1 : covariantPath he u a none α 0 y = 0 := by
      rw [covariantPath_none]
      exact deriv_const 0 (α 0 y)
    have h2 : ∑ k, v y k * frameDeriv e k (fun y => 1 - ‖α 0 y‖ ^ 2) y =
        -(2 * ⟪∑ k, v y k • covariantPath he u a (some k) α 0 y, α 0 y⟫) := by
      rw [sum_inner, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hd, real_inner_smul_left]; ring
    rw [h1, zero_mul, add_zero] at hal
    have h3 : ‖∑ k, v y k • covariantPath he u a (some k) α 0 y‖ ≤ C * (κ + 2) :=
      hal.trans (by gcongr)
    have h4 := (abs_real_inner_le_norm (∑ k, v y k • covariantPath he u a (some k) α 0 y)
      (α 0 y)).trans (mul_le_mul h3 hm2 (norm_nonneg _) hκC)
    rw [h2, abs_neg, abs_mul, abs_two]
    linarith

end SeibergWitten.LargeField
