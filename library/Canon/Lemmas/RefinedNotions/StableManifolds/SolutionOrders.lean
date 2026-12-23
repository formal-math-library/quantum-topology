/-
Curves of solutions gain orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.Orders
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition
import Canon.Lemmas.Analysis.SemilinearFlow.Translates

/-!
# Curves of solutions gain orders

Let `R` be a diagonal operator which gains one order, and let `f n` be the term of an equation
`z' + D z + f n (e n (t), s, z) = 0` in the order `n`.  A curve of bounded solutions which is smooth
in the parameter and the time, with limits at both ends of the line, is such a curve in every order.

## Main result

* `RefinedNotions.exists_solutionCurve_order`
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution)
open SemilinearFlow
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace RefinedNotions

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- Bounded entries give a diagonal operator. -/
private theorem exists_clm_diag (b : HilbertBasis ι ℝ H) {a : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, |a k| ≤ C) : ∃ T : H →L[ℝ] H, ∀ k x, ⟪b k, T x⟫ = a k * ⟪b k, x⟫ := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have h (x : H) (s : Finset ι) : ∑ k ∈ s, ‖a k * b.repr x k‖ ^ (2 : ENNReal).toReal ≤
      (C * ‖x‖) ^ (2 : ENNReal).toReal := by
    calc ∑ k ∈ s, ‖a k * b.repr x k‖ ^ (2 : ENNReal).toReal
        ≤ ∑ k ∈ s, C ^ (2 : ENNReal).toReal * ‖b.repr x k‖ ^ (2 : ENNReal).toReal := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (ha k) h2.le)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ C ^ (2 : ENNReal).toReal * ‖b.repr x‖ ^ (2 : ENNReal).toReal := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow h2 _ s) (Real.rpow_nonneg hC _)
      _ = (C * ‖x‖) ^ (2 : ENNReal).toReal := by
          rw [b.repr.norm_map, Real.mul_rpow hC (norm_nonneg _)]
  have hm (x : H) : Memℓp (E := fun _ : ι => ℝ) (fun k => a k * b.repr x k) 2 :=
    memℓp_gen' (h x)
  have hL : ∃ L : H →ₗ[ℝ] lp (fun _ : ι => ℝ) 2, ∀ x k, L x k = a k * b.repr x k :=
    ⟨{ toFun := fun x => ⟨fun k => a k * b.repr x k, hm x⟩
       map_add' := fun x y => by
         refine lp.ext (funext fun k => ?_)
         change a k * b.repr (x + y) k = a k * b.repr x k + a k * b.repr y k
         rw [b.repr.map_add, lp.coeFn_add, Pi.add_apply, mul_add]
       map_smul' := fun r x => by
         refine lp.ext (funext fun k => ?_)
         change a k * b.repr (r • x) k = r * (a k * b.repr x k)
         rw [b.repr.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] },
      fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ := hL
  have hLn (x : H) : ‖L x‖ ≤ C * ‖x‖ :=
    lp.norm_le_of_forall_sum_le h2 (mul_nonneg hC (norm_nonneg x)) fun s => by
      simpa only [hL] using h x s
  refine ⟨(b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι => ℝ) 2 →L[ℝ] H).comp
    (L.mkContinuous C hLn), fun k x => ?_⟩
  rw [← b.repr_apply_apply, ← b.repr_apply_apply]
  change b.repr (b.repr.symm (L x)) k = _
  rw [b.repr.apply_symm_apply, hL]

/-- A diagonal operator which gains one order has an inverse which is bounded in `x` and `D x`. -/
private theorem exists_clm_inverse {R : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) : ∃ Q Q' : H →L[ℝ] H, ∀ x y : H,
      (∀ k, ⟪b k, y⟫ = lam k * ⟪b k, x⟫) → R (Q x + Q' y) = x ∧
        ∀ k, ⟪b k, Q x + Q' y⟫ = (ρ k)⁻¹ * ⟪b k, x⟫ := by
  have h0 (k : ι) : 0 < |ρ k| := by
    by_contra h
    have h1 : |ρ k| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    have h2 := hρ k
    rw [h1, zero_mul] at h2
    exact absurd hc (not_lt.2 h2)
  have hq (k : ι) (t : ℝ) (ht : (1 + |lam k|) * |t| ≤ 2 * (1 + lam k ^ 2)) :
      |t / (ρ k * (1 + lam k ^ 2))| ≤ 2 / c := by
    have h1 : 0 < 1 + lam k ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_of_pos h1, div_le_div_iff₀ (mul_pos (h0 k) h1) hc]
    calc |t| * c ≤ |t| * (|ρ k| * (1 + |lam k|)) :=
          mul_le_mul_of_nonneg_left (hρ k) (abs_nonneg t)
      _ = |ρ k| * ((1 + |lam k|) * |t|) := by ring
      _ ≤ |ρ k| * (2 * (1 + lam k ^ 2)) := mul_le_mul_of_nonneg_left ht (h0 k).le
      _ = 2 * (|ρ k| * (1 + lam k ^ 2)) := by ring
  have hC : 0 ≤ 2 / c := div_nonneg zero_le_two hc.le
  obtain ⟨Q, hQ⟩ := exists_clm_diag b (a := fun k => 1 / (ρ k * (1 + lam k ^ 2))) hC
    fun k => hq k 1 (by
      rw [abs_one, ← sq_abs (lam k)]
      nlinarith [sq_nonneg (|lam k| - 1), sq_nonneg |lam k|])
  obtain ⟨Q', hQ'⟩ := exists_clm_diag b (a := fun k => lam k / (ρ k * (1 + lam k ^ 2))) hC
    fun k => hq k (lam k) (by
      rw [← sq_abs (lam k)]
      nlinarith [sq_nonneg (|lam k| - 1), sq_nonneg |lam k|])
  refine ⟨Q, Q', fun x y h => ?_⟩
  suffices hx : R (Q x + Q' y) = x from
    ⟨hx, fun k => by
      have h1 := hR k (Q x + Q' y)
      rw [hx] at h1
      rw [h1, inv_mul_cancel_left₀ (abs_pos.1 (h0 k))]⟩
  refine b.repr.injective (lp.ext (funext fun k => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, hR, inner_add_right, hQ, hQ', h]
  change ρ k * (1 / (ρ k * (1 + lam k ^ 2)) * ⟪b k, x⟫ +
    lam k / (ρ k * (1 + lam k ^ 2)) * (lam k * ⟪b k, x⟫)) = ⟪b k, x⟫
  have h1 : ρ k ≠ 0 := abs_pos.1 (h0 k)
  have h2 : 1 + lam k ^ 2 ≠ 0 := by positivity
  have h3 : ρ k * (1 + lam k ^ 2) * (ρ k * (1 + lam k ^ 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero h1 h2)
  linear_combination ⟪b k, x⟫ * h3

/-- **Curves of solutions gain orders.** -/
theorem exists_solutionCurve_order [CompleteSpace H] {R : H →L[ℝ] H} {ρ : ι → ℝ}
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|)) {U : Set H} (hU : IsOpen U) (hRU : ∀ x, R x ∈ U ↔ x ∈ U)
    {f : ℕ → (E × ℝ) × H → H} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (univ ×ˢ U)) {e : ℕ → ℝ →ᵇ E}
    (he : ∀ n j, IsBddSmooth j (e n)) (he₀ : ∀ n, ∃ a, Tendsto (e n) atBot (𝓝 a))
    (he₁ : ∀ n, ∃ a, Tendsto (e n) atTop (𝓝 a)) (hfR : ∀ n t s, ∀ x ∈ U,
      R (f (n + 1) ((e (n + 1) t, s), x)) = f n ((e n t, s), R x))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {Z : ℝ → ℝ →ᵇ H}
    (hZ : ∀ s, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => SemilinearFlow.translate (Z p.1) p.2) (s, 0))
    (hZU : ∀ s t, Z s t ∈ U)
    (hs : ∀ s, IsSolution b lam (fun t => -f 0 ((e 0 t, κ s), Z s t)) (Z s))
    (h₀ : ∀ s, ∃ x ∈ U, Tendsto (Z s) atBot (𝓝 x)) (h₁ : ∀ s, ∃ x ∈ U, Tendsto (Z s) atTop (𝓝 x))
    (n : ℕ) : ∃ Z' : ℝ → ℝ →ᵇ H, (∀ s t, (R ^ n) (Z' s t) = Z s t) ∧
      ∀ s, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => SemilinearFlow.translate (Z' p.1) p.2) (s, 0) := by
  obtain ⟨Q, Q', hQ⟩ := exists_clm_inverse hR hc hρ
  suffices h : ∃ Z' : ℝ → ℝ →ᵇ H, (∀ s t, (R ^ n) (Z' s t) = Z s t) ∧
      (∀ s, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => SemilinearFlow.translate (Z' p.1) p.2) (s, 0)) ∧
      (∀ s t, Z' s t ∈ U) ∧ (∀ s, IsSolution b lam (fun t => -f n ((e n t, κ s), Z' s t)) (Z' s)) ∧
      (∀ s, ∃ x ∈ U, Tendsto (Z' s) atBot (𝓝 x)) ∧ ∀ s, ∃ x ∈ U, Tendsto (Z' s) atTop (𝓝 x) by
    obtain ⟨Z', h1, h2, -⟩ := h
    exact ⟨Z', h1, h2⟩
  induction n with
  | zero => exact ⟨Z, fun _ _ => rfl, hZ, hZU, hs, h₀, h₁⟩
  | succ n ih =>
    obtain ⟨V, hVZ, hV, hVU, hVs, hV₀, hV₁⟩ := ih
    set W : ℝ × ℝ → ℝ →ᵇ H := fun p => SemilinearFlow.translate (V p.1) p.2
    have hfc {p : (E × ℝ) × H} (hp : p.2 ∈ U) : ContinuousAt (f n) p :=
      (hf n).continuousOn.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp⟩)
    -- the term of order zero
    set q : ℝ × ℝ → ℝ →ᵇ (E × ℝ) × H := fun p =>
      pairPath (pairPath (SemilinearFlow.translate (e n) p.2, κ p.1 • (1 : ℝ →ᵇ ℝ)), W p)
    have hq (p : ℝ × ℝ) (t : ℝ) : q p t = ((e n (t + p.2), κ p.1), V p.1 (t + p.2)) := by
      simp [q, W, pairPath_apply]
    have hqK (p : ℝ × ℝ) : ∃ K ⊆ univ ×ˢ U, IsCompact K ∧ ∀ t, q p t ∈ K := by
      obtain ⟨x, hx, hx'⟩ := hV₀ p.1
      obtain ⟨y, hy, hy'⟩ := hV₁ p.1
      obtain ⟨a, ha⟩ := he₀ n
      obtain ⟨a', ha'⟩ := he₁ n
      obtain ⟨K, hKU, hK, h1⟩ := exists_isCompact_subset_of_tendsto (U := univ ×ˢ U)
        (y := fun t => ((e n t, κ p.1), V p.1 t)) (by fun_prop)
        ((ha.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx')
        ((ha'.prodMk_nhds tendsto_const_nhds).prodMk_nhds hy') (fun t => ⟨mem_univ _, hVU _ t⟩)
        ⟨mem_univ _, hx⟩ ⟨mem_univ _, hy⟩
      exact ⟨K, hKU, hK, fun t => by rw [hq]; exact h1 _⟩
    have hqs (s : ℝ) : ContDiffAt ℝ ∞ q (s, 0) :=
      (pairPath (E := E × ℝ) (F := H)).contDiff.contDiffAt.comp (s, 0)
        (((pairPath (E := E) (F := ℝ)).contDiff.comp (((contDiff_translate (he n)).comp
          contDiff_snd).prodMk ((hκ.comp contDiff_fst).smul contDiff_const))).contDiffAt.prodMk
            (hV s))
    set F : ℝ × ℝ → ℝ →ᵇ H := fun p => superpose (f n) (q p)
    have hF (p : ℝ × ℝ) (t : ℝ) : F p t = f n ((e n (t + p.2), κ p.1), V p.1 (t + p.2)) := by
      obtain ⟨K, hKU, hK, h1⟩ := hqK p
      rw [← hq]
      exact ((eventually_superpose_apply (isOpen_univ.prod hU) (hf n) hK hKU h1).self_of_nhds t).2
    have hFs (s : ℝ) : ContDiffAt ℝ ∞ F (s, 0) := by
      obtain ⟨K, hKU, hK, h1⟩ := hqK (s, 0)
      exact (contDiffAt_superpose (isOpen_univ.prod hU) (hf n) hK hKU h1).comp (s, 0) (hqs s)
    -- the derivative in the time
    have hW {p : ℝ × ℝ} (h : DifferentiableAt ℝ W p) :
        HasDerivAt (fun τ => W (p.1, τ)) (fderiv ℝ W p (0, 1)) p.2 :=
      h.hasFDerivAt.comp_hasDerivAt p.2 (f := fun τ => (p.1, τ))
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hWt {p : ℝ × ℝ} (h : DifferentiableAt ℝ W p) (t : ℝ) :
        HasDerivAt (V p.1) (fderiv ℝ W p (0, 1) t) (t + p.2) := by
      have h1 := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt p.2 (hW h)
      rw [← add_sub_cancel_left t p.2] at h1
      simpa [Function.comp_def, W] using h1.comp_sub_const (t + p.2) t
    have hWd (s : ℝ) : DifferentiableAt ℝ W (s, 0) := (hV s).differentiableAt (by simp)
    set D : ℝ → ℝ →ᵇ H := fun s => fderiv ℝ W (s, 0) (0, 1)
    have hD (s t : ℝ) : HasDerivAt (V s) (D s t) t := by simpa using hWt (hWd s) t
    have hD0 (s : ℝ) {l : Filter ℝ} (hl : ∀ h : ℝ, Tendsto (fun t => t + h) l l) {x : H}
        (hx : Tendsto (V s) l (𝓝 x)) : Tendsto (D s) l (𝓝 0) := by
      have h1 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
        (hasDerivAt_iff_tendsto_slope_zero.1 (hW (hWd s)))
      refine h1.tendstoUniformlyOnFilter.mono_right le_top |>.tendsto_of_eventually_tendsto
        (L := fun _ => 0) (.of_forall fun h => ?_) tendsto_const_nhds
      simpa [W] using ((hx.comp (hl h)).sub hx).const_smul h⁻¹
    set P : ℝ → ℝ →ᵇ H := fun s => -D s - F (s, 0)
    have hP (s t : ℝ) (k : ι) : ⟪b k, P s t⟫ = lam k * ⟪b k, V s t⟫ := by
      have h1 := ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t (hD s t)).unique (hVs s k t)
      rw [innerSL_apply_apply] at h1
      simp only [P, BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_neg,
        Pi.sub_apply, Pi.neg_apply, inner_sub_right, inner_neg_right, h1, hF, add_zero]
      ring
    set V' : ℝ → ℝ →ᵇ H := fun s =>
      Q.compLeftContinuousBounded ℝ (V s) + Q'.compLeftContinuousBounded ℝ (P s)
    have hV' (s t : ℝ) : R (V' s t) = V s t ∧ ∀ k, ⟪b k, V' s t⟫ = (ρ k)⁻¹ * ⟪b k, V s t⟫ :=
      hQ _ _ (hP s t)
    have hlim (s : ℝ) {l : Filter ℝ} [l.NeBot] (hl : ∀ h : ℝ, Tendsto (fun t => t + h) l l) {x : H}
        (hx : Tendsto (V s) l (𝓝 x)) (hxU : x ∈ U) (he : ∃ a, Tendsto (e n) l (𝓝 a)) :
        ∃ x ∈ U, Tendsto (V' s) l (𝓝 x) := by
      obtain ⟨a, ha⟩ := he
      have h1 : Tendsto (F (s, 0)) l (𝓝 (f n ((a, κ s), x))) :=
        ((hfc (p := ((a, κ s), x)) hxU).tendsto.comp
          ((ha.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx)).congr fun t => by simp [hF]
      have h2 := ((Q.continuous.tendsto x).comp hx).add
        ((Q'.continuous.tendsto _).comp ((hD0 s hl hx).neg.sub h1))
      refine ⟨_, (hRU _).1 ?_, h2⟩
      rwa [tendsto_nhds_unique ((R.continuous.tendsto _).comp h2)
        (hx.congr fun t => (hV' s t).1.symm)]
    refine ⟨V', fun s t => ?_, fun s => ?_, fun s t => ?_, fun s k t => ?_, fun s => ?_,
      fun s => ?_⟩
    · rw [pow_succ, mul_apply_eq_comp, (hV' s t).1, hVZ]
    · have h1 : ContDiffAt ℝ ∞ (fun p => fderiv ℝ W p (0, 1)) (s, 0) :=
        ((hV s).fderiv_right (by simp)).clm_apply contDiffAt_const
      refine (((Q.compLeftContinuousBounded ℝ).contDiff.contDiffAt.comp (s, 0) (hV s)).add
        ((Q'.compLeftContinuousBounded ℝ).contDiff.contDiffAt.comp (s, 0)
          (h1.neg.sub (hFs s)))).congr_of_eventuallyEq ?_
      filter_upwards [((hV s).of_le (m := 1) (by simp)).eventually (by simp)] with p hp
      ext t
      have h2 := (hD p.1 (t + p.2)).unique (hWt (hp.differentiableAt (by simp)) t)
      simp [V', P, W, h2, hF]
    · rw [← hRU, (hV' s t).1]
      exact hVU s t
    · have hρ0 : ρ k ≠ 0 := fun h0 => by simpa [h0, hc.not_ge] using hρ k
      have h1 := hfR n t (κ s) (V' s t) ((hRU _).1 (by rw [(hV' s t).1]; exact hVU s t))
      rw [(hV' s t).1] at h1
      simp only [fun t => (hV' s t).2 k]
      refine ((hVs s k t).const_mul (ρ k)⁻¹).congr_deriv ?_
      beta_reduce
      rw [← h1, inner_neg_right, inner_neg_right, hR]
      field_simp
    · obtain ⟨x, hx, hx'⟩ := hV₀ s
      exact hlim s (fun h => tendsto_atBot_add_const_right _ _ tendsto_id) hx' hx (he₀ n)
    · obtain ⟨x, hx, hx'⟩ := hV₁ s
      exact hlim s (fun h => tendsto_atTop_add_const_right _ _ tendsto_id) hx' hx (he₁ n)

end RefinedNotions
