/-
The spinor of a solution near the zeros of a moving field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm
import Canon.Lemmas.SeibergWitten.MovingPath.CutOffMaximum
import Canon.Lemmas.SeibergWitten.MovingPath.Excess

/-!
# The spinor near the zeros of a moving field

Let `φ` be the spinor of a solution with the perturbation `r v` for large `r`, where the field `v`
may have zeros and changes in time. The maximum principle shows that `|φ|² ≤ |v| + K r ^ (-1/3)`.
The constant only depends on bounds for the derivatives of `v`.

## Main results

* `SeibergWitten.MovingPath.exists_norm_sq_spinor_le_of_moving`: the spinor is bounded.
* `SeibergWitten.MovingPath.exists_norm_sq_spinor_le_sqrt_of_moving`: this bound.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (he) in
/-- The Laplacian of the square of the length of a field. -/
private theorem exists_metricLaplacian_dotProduct_self_le (κ : ℝ) : ∃ A, 0 ≤ A ∧
    ∀ v : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily v → ∀ t y, derivSize e 2 v t y ≤ κ →
      metricLaplacian he (fun t y => v t y ⬝ᵥ v t y) t y ≤ A := by
  obtain ⟨C, hC, h⟩ := exists_abs_metricLaplacian_le he
  set B := innerSL ℝ (E := ℍ[ℝ])
  refine ⟨C * ((2 ^ (2 + 1) - 1) * ‖B‖ * ((‖imQCLM‖ * |κ|) * (‖imQCLM‖ * |κ|))), ?_,
    fun v hv t y hκ => ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 ^ (2 + 1) - 1 := by norm_num
    positivity
  · have hQ : IsSmoothFunctionFamily fun t y => imQ (v t y) := hv.clm_comp imQCLM
    have h1 : derivSize e 2 (fun t y => imQ (v t y)) t y ≤ ‖imQCLM‖ * |κ| :=
      (derivSize_clm_le he imQCLM 2 hv t y).trans
        (mul_le_mul_of_nonneg_left (hκ.trans (le_abs_self κ)) (norm_nonneg _))
    have h2 : (fun t y => v t y ⬝ᵥ v t y) = fun t y => B (imQ (v t y)) (imQ (v t y)) := by
      funext t y
      exact (norm_imQ_sq _).symm.trans (real_inner_self_eq_norm_sq _).symm
    rw [h2]
    refine (le_abs_self _).trans ((h _ t y).2.trans (mul_le_mul_of_nonneg_left
      ((derivSize_bilin_le he B 2 hQ hQ t y).trans ?_) hC))
    have h3 := derivSize_nonneg (e := e) 2 (fun t y => imQ (v t y)) t y
    have h4 : (0 : ℝ) ≤ 2 ^ (2 + 1) - 1 := by norm_num
    gcongr

/-- The Laplacian of the square of the length of the spinor of a solution, from below. -/
private theorem exists_le_metricLaplacian_norm_sq
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) : ∃ C, 0 ≤ C ∧
    ∀ (v : ℝ → Y → Fin 3 → ℝ) r z t y, 0 ≤ r → IsPathAt he u (fun _ _ => 1) v r z t y →
      (r * (‖(z t).2 y‖ ^ 2 - √(v t y ⬝ᵥ v t y)) - C) * ‖(z t).2 y‖ ^ 2 ≤
        metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) t y := by
  classical
  obtain ⟨C, hC, h1⟩ := exists_abs_metricLaplacian_norm_sq_sub_le hdir hn
  refine ⟨C, hC, fun v r z t y hr hz => ?_⟩
  have hvv (t : ℝ) (y : Y) : 0 ≤ v t y ⬝ᵥ v t y := dotProduct_self_star_nonneg _
  let v' (t : ℝ) (y : Y) : Fin 3 → ℝ :=
    if v t y = 0 then Pi.single 0 1 else (√(v t y ⬝ᵥ v t y))⁻¹ • v t y
  have h5 (t : ℝ) (y : Y) (h : v t y ≠ 0) : √(v t y ⬝ᵥ v t y) ≠ 0 :=
    (Real.sqrt_pos.2 ((hvv t y).lt_of_ne' (dotProduct_self_eq_zero.not.2 h))).ne'
  have h6 (t : ℝ) (y : Y) (k : Fin 3) : √(v t y ⬝ᵥ v t y) * v' t y k = v t y k := by
    by_cases h : v t y = 0
    · simp [h]
    · simp [v', h, h5 t y h]
  have h7 : v' t y ⬝ᵥ v' t y = 1 := by
    by_cases h : v t y = 0
    · simp [v', h]
    · simp only [v', h, if_false, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have h8 := Real.mul_self_sqrt (hvv t y)
      field_simp [h5 t y h]
      linarith
  have h8 : IsPathAt he u (fun t y => √(v t y ⬝ᵥ v t y)) v' r z t y :=
    ⟨hz.smooth, hz.deriv_form.mono fun p hp k => by rw [hp, h6, one_mul], hz.deriv_spinor⟩
  have h9 := (abs_le.1 (h1 _ _ r z t y h8 h7)).1
  rw [defect] at h9
  have h10 : 0 ≤ 2 * r * √(v t y ⬝ᵥ v t y) * ‖betaField he u v' z t y‖ ^ 2 := by positivity
  nlinarith [sq_nonneg (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y)]

/-- **The spinor of a solution is bounded** by a constant that depends on the length of the field
only. -/
theorem exists_norm_sq_spinor_le_of_moving [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (κ : ℝ) :
    ∃ B : ℝ, ∀ r ≥ 1, ∀ v : ℝ → Y → Fin 3 → ℝ, (∀ t y, √(v t y ⬝ᵥ v t y) ≤ κ) → ∀ z,
      (∀ t y, IsPathAt he u (fun _ _ => 1) v r z t y) → ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ B := by
  obtain ⟨C, hC, h1⟩ := exists_le_metricLaplacian_norm_sq hdir hn
  obtain ⟨D, hD, h2⟩ := exists_le_div_of_mul_sq_le he (A := Icc 0 0 ×ˢ univ)
    (B := Icc (-1) 1 ×ˢ univ) (isCompact_Icc.prod isCompact_univ)
    (isCompact_Icc.prod isCompact_univ) <| by
      rw [interior_prod_eq, interior_Icc, interior_univ]
      exact prod_mono_left fun t ht => by simp [le_antisymm ht.2 ht.1]
  refine ⟨|κ| + C + D, fun r hr v hv z hz t y => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  set f : ℝ → Y → ℝ := fun t y => ‖(z t).2 y‖ ^ 2
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 + t, p.2) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have hφ : IsSmoothFunctionFamily fun s => (z (s + t)).2 := (hz t y).smooth.2.comp hm
  have hs : IsSmoothFunctionFamily fun s => f (s + t) := isSmoothFunctionFamily_norm_sq hφ
  have h3 (s : ℝ) (y : Y) :
      metricLaplacian he (fun s => f (s + t)) s y = metricLaplacian he f (s + t) y := by
    have h4 (g : ℝ → Y → ℝ) (i : Option (Fin 3)) :
        pathDeriv e i (fun s => g (s + t)) = fun s => pathDeriv e i g (s + t) := by
      cases i with
      | none => exact funext₂ fun s y => deriv_comp_add_const (fun s => g s y) t s
      | some i => rfl
    simp only [metricLaplacian, pathLaplacian, h4]
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => |κ| + C := contMDiff_const
  have h4 := h2 (fun s y => f (s + t) y - (|κ| + C)) (hs.sub hc) r hr0 (fun p _ hp => ?_) (0, y)
    ⟨⟨le_rfl, le_rfl⟩, trivial⟩
  · have h5 : D / r ≤ D := div_le_self hD hr
    simp only [zero_add] at h4
    linarith
  · rw [metricLaplacian_sub he hs hc, metricLaplacian_const, sub_zero, h3]
    refine le_trans ?_ (h1 v r z _ _ hr0.le (hz _ _))
    have h5 := (hv (p.1 + t) p.2).trans (le_abs_self κ)
    have h6 : C ≤ r * C := le_mul_of_one_le_left hC hr
    have h7 : r * (f (p.1 + t) p.2 - (|κ| + C)) ≤
        r * (f (p.1 + t) p.2 - √(v (p.1 + t) p.2 ⬝ᵥ v (p.1 + t) p.2)) - C := by
      linarith [mul_le_mul_of_nonneg_left h5 hr0.le]
    have h8 := mul_nonneg hr0.le hp.le
    have h9 : f (p.1 + t) p.2 - (|κ| + C) ≤ f (p.1 + t) p.2 :=
      sub_le_self _ (add_nonneg (abs_nonneg κ) hC)
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul h7 h9 hp.le (h8.trans h7)

/-- **The spinor is bounded by the field**, also when the field moves. -/
theorem exists_norm_sq_spinor_le_sqrt_of_moving [T2Space Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (κ : ℝ) :
    ∃ K : ℝ, ∀ r ≥ 1, ∀ v : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily v →
      (∀ t y, derivSize e 2 v t y ≤ κ) → ∀ z, (∀ t y, IsPathAt he u (fun _ _ => 1) v r z t y) →
        ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ √(v t y ⬝ᵥ v t y) + K * r ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C, hC, h1⟩ := exists_le_metricLaplacian_norm_sq hdir hn
  obtain ⟨B, hB⟩ := exists_norm_sq_spinor_le_of_moving hdir hn (‖imQCLM‖ * |κ|)
  obtain ⟨A, hA, h2⟩ := exists_metricLaplacian_dotProduct_self_le he κ
  refine ⟨C + A + 2, fun r hr v hv hκ z hz => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hrs : r * s ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hr0.ne'
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hvv (t : ℝ) (y : Y) : 0 ≤ v t y ⬝ᵥ v t y := dotProduct_self_star_nonneg _
  have hvB (t : ℝ) (y : Y) : √(v t y ⬝ᵥ v t y) ≤ ‖imQCLM‖ * |κ| := by
    rw [← norm_imQ_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((norm_le_derivSize 2 v t y).trans (hκ t y)).trans (le_abs_self κ)) (norm_nonneg _))
  -- the length of the field, changed near the zeros
  set F : ℝ → Y → ℝ := fun t y => √(v t y ⬝ᵥ v t y + s ^ 2)
  have h0 (t : ℝ) (y : Y) : 0 < v t y ⬝ᵥ v t y + s ^ 2 :=
    add_pos_of_nonneg_of_pos (hvv t y) (by positivity)
  have hF2 (t : ℝ) (y : Y) : F t y ^ 2 = v t y ⬝ᵥ v t y + s ^ 2 := Real.sq_sqrt (h0 t y).le
  have hFs (t : ℝ) (y : Y) : s ≤ F t y := Real.le_sqrt_of_sq_le (by linarith [hvv t y])
  have hc (c : ℝ) : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => c := contMDiff_const
  have hvs := isSmoothFunctionFamily_dotProduct_self hv
  have hF : IsSmoothFunctionFamily F := fun p =>
    (Real.contDiffAt_sqrt (h0 p.1 p.2).ne').contMDiffAt.comp p ((hvs p).add contMDiffAt_const)
  have h3 (t : ℝ) (y : Y) : s * metricLaplacian he F t y ≤ A := by
    have h5 := metricLaplacian_comp he (φ := (· ^ 2)) (contDiff_id.pow 2) hF t y
    have h6 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := funext fun x => by simp
    have h7 : metricLaplacian he (fun t y => F t y ^ 2) t y ≤ A := by
      simp only [hF2]
      rw [metricLaplacian_add he hvs (hc _), metricLaplacian_const, add_zero]
      exact h2 v hv t y (hκ t y)
    rw [h5, h6, deriv_const_mul_id] at h7
    have h8 : 0 ≤ ∑ i, pathDeriv e i F t y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases le_total (metricLaplacian he F t y) 0 with h9 | h9
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le h9).trans hA
    · have h10 := mul_le_mul_of_nonneg_right (hFs t y) h9
      have h11 := mul_nonneg hs.le h9
      linarith
  set k := C + A + 1
  intro t y
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := (hz t y).smooth.2
  have hN := isSmoothFunctionFamily_norm_sq hφ
  have h5 : ‖(z t).2 y‖ ^ 2 - (F t y + k * s) ≤ 0 := by
    refine nonpos_of_le_metricLaplacian he (hN.sub (hF.add (hc (k * s)))) (B := B)
      (fun t y => ?_) one_pos (fun t y h6 => ?_) t y
    · have h7 := hB r hr v hvB z hz t y
      have h8 : 0 ≤ F t y + k * s := add_nonneg (Real.sqrt_nonneg _) (by positivity)
      linarith
    · rw [metricLaplacian_sub he hN (hF.add (hc (k * s))), metricLaplacian_add he hF (hc (k * s)),
        metricLaplacian_const, add_zero]
      have h7 : √(v t y ⬝ᵥ v t y) ≤ F t y := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
      have h8 : 1 ≤ r * s := hrs.symm.trans_le (by
        rw [pow_succ', ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs1))
      have h9 : (A + 1) * (r * s) ≤ r * (‖(z t).2 y‖ ^ 2 - √(v t y ⬝ᵥ v t y)) - C := by
        have h10 : r * (k * s) ≤ r * (‖(z t).2 y‖ ^ 2 - √(v t y ⬝ᵥ v t y)) :=
          mul_le_mul_of_nonneg_left (by linarith) hr0.le
        have h11 := mul_le_mul_of_nonneg_left h8 hC
        linarith
      have h10 : s ≤ ‖(z t).2 y‖ ^ 2 := by
        have : 0 ≤ k * s := by positivity
        linarith [hFs t y]
      have h11 := (mul_le_mul h9 h10 hs.le (le_trans (by positivity) h9)).trans
        (h1 v r z t y hr0.le (hz t y))
      have h12 := mul_le_mul_of_nonneg_left h11 hs.le
      refine le_of_mul_le_mul_left ?_ hs
      rw [mul_sub, mul_one]
      have h13 : s * ((A + 1) * (r * s) * s) = A + 1 := by linear_combination (A + 1) * hrs
      linarith [h3 t y]
  have h6 : F t y ≤ √(v t y ⬝ᵥ v t y) + s := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith [Real.sq_sqrt (hvv t y), Real.sqrt_nonneg (v t y ⬝ᵥ v t y)]
  linarith

end SeibergWitten.MovingPath
