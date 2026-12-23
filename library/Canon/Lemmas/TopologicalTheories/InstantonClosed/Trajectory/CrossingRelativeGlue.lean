/-
One order more for glued solutions of an equation with operators near a diagonal one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingSmoothing

/-!
# Glued solutions with moving operators

A path of smooth vectors with derivative `w` is glued by bounded maps on the two sides of a time.
For operators `H t` near a diagonal `T` its coefficients solve `c' = λ c + ⟪(H - T) eₖ, x⟫ + g`,
where `g` is the image of `w` less the pairing with `H eₖ`.  So a bound of `g` in the order `n`
gives the path one order more where the map is the inclusion.  For `n = 1` the forcing may contain
a bounded map of the completion whose first order is controlled on smooth vectors by the first two
orders: after smoothing it costs a small multiple of the second order.

## Main results

* `FarTopology.InstantonClosed.exists_pow_bound_of_relative`: one order.
* `FarTopology.InstantonClosed.sum_smoothed_map_sq_le`: a map of the completion in the first order.
-/

open Set MeasureTheory Filter Function Module UniformSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {T : End ℝ S} {b : HilbertBasis ι ℝ (Completion S)} {ek : ι → S} {lam : ι → ℝ}
  (hsymm : T.IsSymmetric) (hek : ∀ k, (ek k : Completion S) = b k)
  (heig : ∀ k, T (ek k) = lam k • ek k)

/-- A sided image of a continuous path is continuous off the time. -/
theorem continuousOn_sideMap {G₁ G₂ : S →L[ℝ] Completion S} {t₀ : ℝ} {s : Set ℝ} (hs : t₀ ∉ s)
    {q : ℝ → S} (hq : ContinuousOn q s) :
    ContinuousOn (fun t => sideMap G₁ G₂ t₀ t (q t)) s := fun t ht =>
  ((sideMap G₁ G₂ t₀ t).continuous.continuousAt.comp_continuousWithinAt
    (hq t ht)).congr_of_eventuallyEq
    (((eventually_sideMap_eq G₁ G₂ (t₀ := t₀) (t := t) (ne_of_mem_of_not_mem ht hs)).filter_mono
      nhdsWithin_le_nhds).mono fun s h => by simp only [h, Function.comp_apply]) rfl

include hsymm hek heig

/-- **One order** for operators near the diagonal one: where the map is the inclusion,
`T ^ (n + 1) u` is square integrable up to the time. -/
theorem exists_pow_bound_of_relative [Countable ι] {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 16)
    {H : ℝ → End ℝ S} {u w : ℝ → S} {G₁ G₂ : S →L[ℝ] Completion S} {U V J : ℝ → ℝ}
    {A M : ℝ} {a₀ a₁ b₁ b₀ t₀ : ℝ} (ha : a₀ < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < b₀)
    (hH : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → (H t).IsSymmetric)
    (hHb : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∀ j ≤ max n 1, ∀ y,
      ‖(T ^ j) (H t y - T y)‖ ≤ δ * ∑ i ∈ Finset.range (j + 2), ‖(T ^ i) y‖)
    (hu : ContinuousOn u (Icc a₀ b₀ \ {t₀})) (hw : ContinuousOn w (Icc a₀ b₀ \ {t₀}))
    (hHc : ∀ k, ContinuousOn (fun t => H t (ek k)) (Icc a₀ b₀ \ {t₀}))
    (hd : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → HasDerivAt u (w t) t)
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪b k, sideMap G₁ G₂ t₀ t (u t)⟫) (𝓝[≠] t₀) (𝓝 l))
    (hU : IntervalIntegrable U volume a₀ b₀) (hV : IntervalIntegrable V volume a₀ b₀)
    (hUc : ∀ i ≤ n, ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, (lam k ^ i * ⟪b k, sideMap G₁ G₂ t₀ t (u t)⟫) ^ 2 ≤ U t)
    (hA : 0 ≤ A) (hV0 : ∀ t, 0 ≤ V t)
    (hJ : IntervalIntegrable (fun t => J t ^ 2) volume a₀ b₀)
    (hM : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → J t ≠ 0 → ∀ F : Finset ι,
      ∑ k ∈ F, (lam k ^ (n - 1) * ⟪b k, sideMap G₁ G₂ t₀ t (u t)⟫) ^ 2 ≤ M)
    (hVg : ∀ ε, 0 < ε → ε ≤ 1 → ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∀ N Z : ℝ,
      (∀ F : Finset ι, ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ *
        (lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (u t)⟫)) ^ 2 ≤ N) →
      (∀ F : Finset ι, ∑ k ∈ F, (lam k * ((1 + ε ^ 2 * lam k ^ 2)⁻¹ *
        (lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (u t)⟫))) ^ 2 ≤ Z) →
      ∀ F : Finset ι, ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k ^ n *
          (⟪b k, sideMap G₁ G₂ t₀ t (w t)⟫ -
            ⟪(H t (ek k) : Completion S), sideMap G₁ G₂ t₀ t (u t)⟫))) ^ 2 ≤
        V t + J t * (1 + Real.sqrt N) * Real.sqrt Z + A * ε ^ 2 * Z) :
    ∃ C, ∀ s t, a₁ ≤ s → s ≤ t → t ≤ b₁ → (∀ x ∈ Icc s t, x ≠ t₀) →
      (∀ x ∈ Icc s t, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion S)) →
      ContinuousOn (fun x => ‖(T ^ (n + 1)) (u x)‖ ^ 2) (Icc s t) →
        ∫ x in s..t, ‖(T ^ (n + 1)) (u x)‖ ^ 2 ≤ C := by
  choose l hl using hlim
  set x : ℝ → Completion S := fun t => sideMap G₁ G₂ t₀ t (u t)
  set c : ι → ℝ → ℝ := fun k => update (fun t => ⟪b k, x t⟫) t₀ (l k)
  have hcne : ∀ k t, t ≠ t₀ → c k t = ⟪b k, x t⟫ := fun k t ht => update_of_ne ht _ _
  have hnot : t₀ ∉ Icc a₀ b₀ \ {t₀} := fun h => h.2 rfl
  have hxc : ContinuousOn x (Icc a₀ b₀ \ {t₀}) := continuousOn_sideMap hnot hu
  have hcc : ∀ k, ContinuousOn (c k) (Icc a₀ b₀) := fun k => by
    rw [continuousOn_update_iff]
    exact ⟨(innerSL ℝ (b k)).continuous.comp_continuousOn hxc,
      fun _ => (hl k).mono_left (nhdsWithin_mono _ fun y hy => hy.2)⟩
  have hsub : Ioo a₀ b₀ \ {t₀} ⊆ Icc a₀ b₀ \ {t₀} :=
    sdiff_subset_sdiff_left Ioo_subset_Icc_self
  have hq : ∀ k, ContinuousOn (fun t => ⟪(((H t - T) (ek k) : S) : Completion S), x t⟫)
      (Ioo a₀ b₀ \ {t₀}) := fun k => by
    simp only [LinearMap.sub_apply]
    exact (((UniformSpace.Completion.continuous_coe S).comp_continuousOn
      ((hHc k).sub continuousOn_const)).inner hxc).mono hsub
  have hg : ∀ k, ContinuousOn (fun t => ⟪b k, sideMap G₁ G₂ t₀ t (w t)⟫ -
      ⟪(H t (ek k) : Completion S), x t⟫) (Ioo a₀ b₀ \ {t₀}) := fun k =>
    (((innerSL ℝ (b k)).continuous.comp_continuousOn (continuousOn_sideMap hnot hw)).sub
      (((UniformSpace.Completion.continuous_coe S).comp_continuousOn (hHc k)).inner hxc)).mono
        hsub
  obtain ⟨C, hC⟩ := exists_energy_bound_of_relative hsymm hek heig hδ hδ' (n := n)
    (E := fun t => H t - T) (x := x) (c := c)
    (g := fun k t => ⟪b k, sideMap G₁ G₂ t₀ t (w t)⟫ - ⟪(H t (ek k) : Completion S), x t⟫)
    ha h₁ hb (fun t ht hne => (hH t ht hne).sub hsymm)
    (fun t ht hne j hj y => by simpa using hHb t ht hne j hj y)
    (fun k t _ hne => (hcne k t hne).symm) hcc
    (fun k t ht hne => by
      refine (((innerSL ℝ (b k)).comp (sideMap G₁ G₂ t₀ t)).hasFDerivAt.comp_hasDerivAt t
        (hd t ht hne)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [eventually_sideMap_eq G₁ G₂ hne, isOpen_ne.mem_nhds hne] with y hy hy'
        simp [hcne k y hy', x, hy]
      · have hTe : ⟪((T (ek k) : S) : Completion S), x t⟫ = lam k * c k t := by
          rw [heig, Completion.coe_smul, real_inner_smul_left, hek, hcne k t hne]
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
          LinearMap.sub_apply, Completion.coe_sub, inner_sub_left, hTe]
        ring)
    hq hg hU hV (fun i hi F t ht hne => by simpa only [hcne _ t hne] using hUc i hi F t ht hne)
    hA hV0 hJ (fun t ht hne hJt F => by simpa only [hcne _ t hne] using hM t ht hne hJt F)
    (fun ε h0 h1 t ht hne N Z hN hZ F => by
      simp only [hcne _ t hne] at hN hZ
      exact hVg ε h0 h1 t ht hne N Z hN hZ F)
  refine ⟨C, fun s t hs' hst ht hne hid hcont => ?_⟩
  have hI : Icc s t ⊆ Icc a₀ b₀ :=
    (Icc_subset_Icc hs' ht).trans (Icc_subset_Icc ha.le hb.le)
  have heq : ∀ y ∈ Icc s t, ∀ k, lam k ^ (n + 1) * c k y =
      ⟪b k, ((T ^ (n + 1)) (u y) : Completion S)⟫ := fun y hy k => by
    rw [inner_pow_coe hsymm hek heig, hcne k y (hne y hy)]
    simp only [x, hid y hy]
  have hm : ∀ k, AEStronglyMeasurable
      (fun y => ⟪b k, ((T ^ (n + 1)) (u y) : Completion S)⟫) (volume.restrict (Ioc s t)) :=
    fun k => (((continuousOn_const (c := lam k ^ (n + 1))).mul (hcc k)).mono
      (Ioc_subset_Icc_self.trans hI)).congr
        (fun y hy => (heq y (Ioc_subset_Icc_self hy) k).symm) |>.aestronglyMeasurable
          measurableSet_Ioc
  have hφ : IntervalIntegrable (fun y => ‖((T ^ (n + 1)) (u y) : Completion S)‖ ^ 2) volume
      s t := by
    simp only [Completion.norm_coe]
    exact hcont.intervalIntegrable_of_Icc hst
  have h := intervalIntegral_norm_sq_le (b := b) (M := C) hst hm hφ fun F => ?_
  · simpa only [Completion.norm_coe] using h
  · calc ∫ y in s..t, ∑ k ∈ F, ⟪b k, ((T ^ (n + 1)) (u y) : Completion S)⟫ ^ 2
        = ∫ y in s..t, ∑ k ∈ F, (lam k ^ (n + 1) * c k y) ^ 2 := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hst] at hy
          exact Finset.sum_congr rfl fun k _ => by rw [heq y hy k]
      _ ≤ ∫ y in a₁..b₁, ∑ k ∈ F, (lam k ^ (n + 1) * c k y) ^ 2 :=
          intervalIntegral.integral_mono_interval hs' hst ht
            (ae_of_all _ fun y => Finset.sum_nonneg fun k _ => sq_nonneg _)
            (((continuousOn_finsetSum F fun k _ => (continuousOn_const.mul (hcc k)).pow 2).mono
              (Icc_subset_Icc ha.le hb.le)).intervalIntegrable_of_Icc h₁)
      _ ≤ C := hC F

/-- **A map of the completion in the first order, smoothed.**  If `Q` is bounded by `A` and its
first order on smooth vectors by the geometric mean of their first two orders, the smoothed first
order of the image of `x` costs the mixed term and a small multiple of the second order. -/
theorem sum_smoothed_map_sq_le {Q : Completion S →L[ℝ] Completion S} {A W R : ℝ}
    (hW : 0 ≤ W) (hQ : ∀ y, ‖Q y‖ ≤ A * ‖y‖)
    (hQ1 : ∀ (F : Finset ι) (z : S), ∑ k ∈ F, (lam k * ⟪b k, Q z⟫) ^ 2 ≤
      W * ((∑ j ∈ Finset.range 2, ‖(T ^ j) z‖) * ∑ j ∈ Finset.range 3, ‖(T ^ j) z‖))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {x : Completion S} (hx : ‖x‖ ≤ R) {N Z : ℝ}
    (hN : ∀ F : Finset ι,
      ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k * ⟪b k, x⟫)) ^ 2 ≤ N)
    (hZ : ∀ F : Finset ι,
      ∑ k ∈ F, (lam k * ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k * ⟪b k, x⟫))) ^ 2 ≤ Z)
    (F : Finset ι) :
    ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k * ⟪b k, Q x⟫)) ^ 2 ≤
      2 * W * (2 * R ^ 2 + (3 * R + 1) * ((1 + Real.sqrt N) * Real.sqrt Z)) +
        A ^ 2 * ε ^ 2 * Z := by
  set ρ : ι → ℝ := fun k => (1 + ε ^ 2 * lam k ^ 2)⁻¹
  have hρ := fun k => smoothingWeight_bounds h0 h1 (lam k)
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hN0 : 0 ≤ N := le_trans (by simp) (hN ∅)
  have hZ0 : 0 ≤ Z := le_trans (by simp) (hZ ∅)
  set c : ι → ℝ := fun k => ⟪b k, x⟫
  suffices hfin : ∀ G : Finset ι, ∑ k ∈ F, (ρ k * (lam k *
      ⟪b k, Q ((∑ l ∈ G, (ρ l * c l) • ek l : S) : Completion S) +
        Q (∑ l ∈ G, (c l - ρ l * c l) • b l)⟫)) ^ 2 ≤
      2 * W * (2 * R ^ 2 + (3 * R + 1) * ((1 + Real.sqrt N) * Real.sqrt Z)) +
        A ^ 2 * ε ^ 2 * Z by
    refine le_of_tendsto (x := (atTop : Filter (Finset ι))) ?_ (Eventually.of_forall hfin)
    refine tendsto_finsetSum F fun k _ =>
      (((tendsto_const_nhds.inner ?_).const_mul _).const_mul _).pow 2
    refine ((Q.continuous.tendsto _).comp (b.hasSum_repr x)).congr fun G => ?_
    simp only [Function.comp_apply, ← map_add]
    rw [← Completion.coe_toComplL (𝕜 := ℝ), map_sum Completion.toComplL,
      ← Finset.sum_add_distrib]
    refine congrArg Q (Finset.sum_congr rfl fun l _ => ?_)
    simp only [map_smul, Completion.coe_toComplL, hek, ← add_smul, b.repr_apply_apply, c]
    rw [add_sub_cancel]
  intro G
  set y := ∑ l ∈ G, (ρ l * c l) • ek l
  set z : Completion S := ∑ l ∈ G, (c l - ρ l * c l) • b l
  -- the orders of the smoothed part
  have hy : ∀ i, ‖(T ^ i) y‖ ^ 2 = ∑ l ∈ G, (lam l ^ i * (ρ l * c l)) ^ 2 := fun i =>
    norm_sq_pow_sum_eigen hek heig G _ i
  have hy0 : ‖y‖ ≤ R := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hR (le_of_eq_of_le ((by simpa using hy 0) :
      ‖y‖ ^ 2 = ∑ l ∈ G, (ρ l * c l) ^ 2) ((Finset.sum_le_sum fun l _ => ?_).trans
        ((sum_sq_coeff_le (b := b) G x).trans (pow_le_pow_left₀ (norm_nonneg x) hx 2))))
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hρ l).1.le (hρ l).2.1)
  have hy1 : ‖T y‖ ≤ Real.sqrt N := Real.le_sqrt_of_sq_le <| by
    refine le_of_eq_of_le ((by simpa using hy 1) :
      ‖T y‖ ^ 2 = ∑ l ∈ G, (lam l * (ρ l * c l)) ^ 2) (le_of_eq_of_le ?_ (hN G))
    exact Finset.sum_congr rfl fun l _ => by simp only [c, ρ]; ring
  have hy2 : ‖(T ^ 2) y‖ ≤ Real.sqrt Z := Real.le_sqrt_of_sq_le <| by
    refine le_of_eq_of_le (hy 2) (le_of_eq_of_le ?_ (hZ G))
    exact Finset.sum_congr rfl fun l _ => by simp only [c, ρ]; ring
  have hint : ‖T y‖ ^ 2 ≤ R * Real.sqrt Z := by
    rw [← real_inner_self_eq_norm_sq, hsymm, show T (T y) = (T ^ 2) y by
      rw [pow_two, Module.End.mul_apply]]
    exact (real_inner_le_norm _ _).trans (mul_le_mul hy0 hy2 (norm_nonneg _) hR)
  -- the remainder
  have hz : ‖z‖ ^ 2 ≤ ε ^ 4 * Z := by
    rw [show ‖z‖ ^ 2 = ∑ l ∈ G, (c l - ρ l * c l) ^ 2 by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]; simp [sq]]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_)
      (le_of_eq_of_le (Finset.mul_sum G _ _).symm
        (mul_le_mul_of_nonneg_left (hZ G) (by positivity)))
    simp only [ρ, c]
    field_simp
    ring
  have hw : ∀ k, (ρ k * lam k) ^ 2 ≤ (4 * ε ^ 2)⁻¹ := fun k => by
    simp only [ρ]
    rw [mul_pow, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - ε ^ 2 * lam k ^ 2)]
  have hQz : ∑ k ∈ F, (ρ k * (lam k * ⟪b k, Q z⟫)) ^ 2 ≤ A ^ 2 * ε ^ 2 * Z / 4 := by
    refine (Finset.sum_le_sum (g := fun k => (4 * ε ^ 2)⁻¹ * ⟪b k, Q z⟫ ^ 2) fun k _ => by
      rw [← mul_assoc, mul_pow]
      exact mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    have h : ∑ k ∈ F, ⟪b k, Q z⟫ ^ 2 ≤ A ^ 2 * (ε ^ 4 * Z) :=
      (sum_sq_coeff_le (b := b) F _).trans ((pow_le_pow_left₀ (norm_nonneg _) (hQ z) 2).trans
        ((mul_pow A ‖z‖ 2).le.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg A))))
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  have hQy : ∑ k ∈ F, (ρ k * (lam k * ⟪b k, Q (y : Completion S)⟫)) ^ 2 ≤
      W * (2 * R ^ 2 + (3 * R + 1) * ((1 + Real.sqrt N) * Real.sqrt Z)) := by
    refine ((Finset.sum_le_sum fun k _ => ?_).trans (hQ1 F y)).trans
      (mul_le_mul_of_nonneg_left ?_ hW)
    · rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hρ k).1.le (hρ k).2.1)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Module.End.one_apply, pow_one]
      nlinarith [hint, norm_nonneg y, norm_nonneg (T y), norm_nonneg ((T ^ 2) y),
        mul_le_mul (add_le_add hy0 hy1) hy2 (norm_nonneg _) (add_nonneg hR (Real.sqrt_nonneg N)),
        pow_le_pow_left₀ (norm_nonneg y) hy0 2, sq_nonneg (‖y‖ - ‖T y‖),
        mul_nonneg hR (mul_nonneg (Real.sqrt_nonneg N) (Real.sqrt_nonneg Z)),
        mul_nonneg (Real.sqrt_nonneg N) (Real.sqrt_nonneg Z)]
  refine (Finset.sum_le_sum (g := fun k => 2 * ((ρ k * (lam k * ⟪b k, Q (y : Completion S)⟫)) ^ 2 +
    (ρ k * (lam k * ⟪b k, Q z⟫)) ^ 2)) fun k _ => ?_).trans ?_
  · rw [inner_add_right, mul_add, mul_add]
    exact add_sq_le
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg ε)) hZ0]

end FarTopology.InstantonClosed
