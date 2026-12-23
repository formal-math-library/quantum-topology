/-
Lorentz maps near the identity and their radial extensions.
-/
import Canon.Lemmas.Analysis.ConicalGluing
import Canon.Lemmas.WebFoams.Tetrahedral.ConeMaps

/-!
# Lorentz maps near the identity

Three rays near three others are their images under a Lorentz map near the identity.  The radial
extension of such a map differs from the identity by a map of small Lipschitz constant.

## Main results

* `WebFoams.lipschitzWith_radial_sub`
* `WebFoams.eventually_exists_isFuture`
-/

open scoped Topology RealInnerProductSpace NNReal
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- The radial extension of a linear map near the identity is near the identity. -/
theorem lipschitzWith_radial_sub {L : (ℝ × E3) →L[ℝ] (ℝ × E3)} {δ : ℝ≥0} (hδ : δ ≤ 1 / 2)
    (hL : ‖L - ContinuousLinearMap.id ℝ (ℝ × E3)‖ ≤ δ) :
    LipschitzWith (19 * δ) fun y => radial L y - y := by
  have hδ' : (δ : ℝ) ≤ 1 / 2 := by exact_mod_cast hδ
  set f : E3 → ℝ × E3 := fun y => (L - ContinuousLinearMap.id ℝ (ℝ × E3)) (‖y‖, y) with hf
  have hfL : LipschitzWith δ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, hf, ← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hL _).trans ?_
    gcongr
    exact max_le (abs_norm_sub_norm_le x y) le_rfl
  have hf0 : f 0 = 0 := by
    simp only [hf, norm_zero]
    exact map_zero _
  have h1 (x y : E3) : |(f x).1 - (f y).1| ≤ δ * ‖x - y‖ := (norm_fst_le (f x - f y)).trans <| by
    simpa only [dist_eq_norm] using hfL.dist_le_mul x y
  have h2 : LipschitzWith δ fun y => (f y).2 := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp hfL
  have h3 (y : E3) : |(f y).1| ≤ δ * ‖y‖ := by simpa [hf0] using h1 y 0
  set τ : E3 → ℝ := fun y => ‖y‖ + (f y).1 with hτ
  have hτ1 (y : E3) : ‖y‖ / 2 ≤ τ y := by
    have := (abs_le.1 (h3 y)).1
    nlinarith [norm_nonneg y]
  have hτ2 (x y : E3) : |τ x - τ y| ≤ 2 * ‖x - y‖ := by
    have := h1 x y
    have h4 := abs_norm_sub_norm_le x y
    calc |τ x - τ y| = |(‖x‖ - ‖y‖) + ((f x).1 - (f y).1)| := by
          congr 1
          simp only [hτ]
          ring
      _ ≤ |‖x‖ - ‖y‖| + |(f x).1 - (f y).1| := abs_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  have hpos {y : E3} (hy : y ≠ 0) : 0 < τ y := (half_pos (norm_pos_iff.2 hy)).trans_le (hτ1 y)
  -- the factor that makes the radial extension keep the norm, less one
  set ρ : E3 → ℝ := fun y => -((f y).1 / τ y) with hρ
  have hB (y : E3) : |ρ y| ≤ (2 * δ : ℝ≥0) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hρ, hf0]
    rw [hρ, abs_neg, abs_div, abs_of_pos (hpos hy), div_le_iff₀ (hpos hy)]
    have := mul_le_mul_of_nonneg_left (hτ1 y) δ.coe_nonneg
    push_cast
    linarith [h3 y]
  have hC (x y : E3) : |ρ x - ρ y| * ‖y‖ ≤ (10 * δ : ℝ≥0) * ‖x - y‖ := by
    push_cast
    rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero, mul_zero]
      positivity
    rcases eq_or_ne x 0 with rfl | hx
    · have := hB y
      have h0 : ρ 0 = 0 := by simp [hρ, hf0]
      push_cast at this
      rw [h0, zero_sub, abs_neg, zero_sub, norm_neg]
      nlinarith [norm_nonneg y, mul_nonneg δ.coe_nonneg (norm_nonneg y)]
    have hx' := hpos hx
    have hy' := hpos hy
    have e : (ρ x - ρ y) * (τ x * τ y) =
        τ x * ((f y).1 - (f x).1) + (f x).1 * (τ x - τ y) := by
      simp only [hρ]
      field_simp
      ring
    have h4 : |ρ x - ρ y| * (τ x * τ y) ≤ 5 * δ * ‖x - y‖ * τ x := by
      rw [← abs_of_pos (mul_pos hx' hy'), ← abs_mul, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hx', abs_sub_comm (f y).1]
      have h5 : |(f x).1| * |τ x - τ y| ≤ (δ * (2 * τ x)) * (2 * ‖x - y‖) := by
        refine mul_le_mul ((h3 x).trans ?_) (hτ2 x y) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [hτ1 x]) δ.coe_nonneg
      have h6 := mul_le_mul_of_nonneg_left (h1 x y) hx'.le
      linarith
    have h7 : |ρ x - ρ y| * τ y ≤ 5 * δ * ‖x - y‖ := by
      refine le_of_mul_le_mul_right ?_ hx'
      linarith
    have h8 := mul_le_mul_of_nonneg_left (hτ1 y) (abs_nonneg (ρ x - ρ y))
    linarith
  have h5 : LipschitzWith (1 + δ) fun y => y + (f y).2 := LipschitzWith.id.add h2
  have e : (fun y => radial L y - y) = fun y => ρ y • (y + (f y).2) + (f y).2 := by
    funext y
    have h6 : L (‖y‖, y) = (τ y, y + (f y).2) := by
      refine Prod.ext ?_ ?_ <;> simp [hτ, hf]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [radial, hf0]
    have h7 := (hpos hy).ne'
    have h8 : ‖y‖ / τ y = 1 + ρ y := by
      rw [div_eq_iff h7]
      simp only [hρ]
      field_simp
      simp [hτ]
    change (‖y‖ / (L (‖y‖, y)).1) • (L (‖y‖, y)).2 - y = _
    rw [h6, h8]
    module
  rw [e]
  refine ((ConicalPartition.lipschitzWith_smul hB hC h5 (by simp [hf0])).add h2).weaken ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [δ.coe_nonneg]

/-- The Lorentz map that carries the model rays to three given rays depends continuously on them. -/
theorem continuousAt_rayMap {m : Fin 3 → E3} (hm : ∀ i, ‖m i‖ = 1)
    (hne : ∀ i j, i ≠ j → m i ≠ m j) :
    ContinuousAt (fun n => LinearMap.toContinuousLinearMap (rayMap n)) m := by
  have h01 := inner_lt_one hm hne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := inner_lt_one hm hne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := inner_lt_one hm hne (show (2 : Fin 3) ≠ 0 by decide)
  have hp (i : Fin 3) : ContinuousAt (fun n => rayScale n i • ((1 : ℝ), n i)) m := by
    have h : ContinuousAt (fun n => rayScale n i) m := by
      fin_cases i <;> simp only [rayScale] <;> fun_prop (disch := simp [h01.ne', h12.ne', h20.ne'])
    exact h.smul (continuousAt_const.prodMk (continuous_apply i).continuousAt)
  have hN : ContinuousAt (fun n : Fin 3 → E3 => nullNormal (n 0) (n 1) (n 2)) m := by
    unfold nullNormal pt
    fun_prop
  have hN0 : 0 < lorentz (nullNormal (m 0) (m 1) (m 2)) (nullNormal (m 0) (m 1) (m 2)) := by
    rw [lorentz_nullNormal_self (hm 0) (hm 1) (hm 2)]
    positivity
  have hν : ContinuousAt (fun n : Fin 3 → E3 => (√(lorentz (nullNormal (n 0) (n 1) (n 2))
      (nullNormal (n 0) (n 1) (n 2))))⁻¹ • nullNormal (n 0) (n 1) (n 2)) m := by
    have h : ContinuousAt (fun n : Fin 3 → E3 => lorentz (nullNormal (n 0) (n 1) (n 2))
        (nullNormal (n 0) (n 1) (n 2))) m :=
      (hN.snd.inner hN.snd).sub (hN.fst.mul hN.fst)
    exact (h.sqrt.inv₀ (Real.sqrt_pos.2 hN0).ne').smul hN
  refine continuousAt_clm_apply.2 fun a => ?_
  have h0 := (hp 0).const_smul (a.2 2)
  have h1 := (hp 1).const_smul ((a.1 - a.2 2 + a.2 0) / 2)
  have h2 := (hp 2).const_smul ((a.1 - a.2 2 - a.2 0) / 2)
  exact ((h0.add h1).add h2).add (hν.const_smul (a.2 1))

/-- Three rays are carried to three rays near them by a Lorentz map near the identity. -/
theorem eventually_exists_isFuture {n : Fin 3 → E3} (hn : ∀ i, ‖n i‖ = 1)
    (hne : ∀ i j, i ≠ j → n i ≠ n j) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n' in 𝓝 n, (∀ i, ‖n' i‖ = 1) → ∃ L : (ℝ × E3) →L[ℝ] (ℝ × E3), IsFuture L ∧
      ‖L - ContinuousLinearMap.id ℝ (ℝ × E3)‖ < δ ∧
        ∀ i, ∃ c : ℝ, 0 < c ∧ L (1, n i) = c • ((1 : ℝ), n' i) := by
  let R := (LinearEquiv.ofInjectiveEndo (rayMap n)
    (injective_of_lorentz (lorentz_rayMap hn hne))).toContinuousLinearEquiv
  have hR (a : ℝ × E3) : R a = rayMap n a := rfl
  let Λ : (Fin 3 → E3) → (ℝ × E3) →L[ℝ] (ℝ × E3) := fun n' =>
    (LinearMap.toContinuousLinearMap (rayMap n')).comp (R.symm : (ℝ × E3) →L[ℝ] (ℝ × E3))
  have h1 : ContinuousAt Λ n := (continuousAt_rayMap hn hne).clm_comp continuousAt_const
  have h2 : Λ n = ContinuousLinearMap.id ℝ (ℝ × E3) :=
    ContinuousLinearMap.ext fun a => R.apply_symm_apply a
  have h3 : ∀ᶠ n' in 𝓝 n, ‖Λ n' - ContinuousLinearMap.id ℝ (ℝ × E3)‖ < δ := by
    have h := h1.eventually (Metric.ball_mem_nhds _ hδ)
    simpa only [h2, Metric.mem_ball, dist_eq_norm] using h
  have h4 : ∀ᶠ n' in 𝓝 n, ∀ i j : Fin 3, i ≠ j → n' i ≠ n' j := by
    exact eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
      fun h => (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (hne i j h)
  filter_upwards [h3, h4] with n' h3 hne' hn'
  have hL (a b : ℝ × E3) : lorentz (Λ n' a) (Λ n' b) = lorentz a b := by
    change lorentz (rayMap n' (R.symm a)) (rayMap n' (R.symm b)) = _
    rw [lorentz_rayMap hn' hne', ← lorentz_rayMap hn hne, ← hR, ← hR, R.apply_symm_apply,
      R.apply_symm_apply]
  have hr (i : Fin 3) : Λ n' (1, n i) = (rayScale n' i / rayScale n i) • ((1 : ℝ), n' i) := by
    have h5 : R.symm (1, n i) = (rayScale n i)⁻¹ • ((1 : ℝ), modelDirections i) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, map_smul, hR, rayMap_modelDirections, smul_smul,
        inv_mul_cancel₀ (rayScale_pos hn hne i).ne', one_smul]
    change rayMap n' (R.symm (1, n i)) = _
    rw [h5, map_smul, rayMap_modelDirections, smul_smul, mul_comm, div_eq_mul_inv]
  have hc (i : Fin 3) : 0 < rayScale n' i / rayScale n i :=
    div_pos (rayScale_pos hn' hne' i) (rayScale_pos hn hne i)
  exact ⟨Λ n', ⟨hL, fun x hx => (future_map (L := (Λ n').toLinearMap) hL (hn 0) (hn 1)
    (hne 0 1 (by decide)) (hc 0) (hc 1) (hn' 0) (hn' 1) (hr 0) (hr 1) hx).1⟩, h3,
    fun i => ⟨_, hc i, hr i⟩⟩

end WebFoams
