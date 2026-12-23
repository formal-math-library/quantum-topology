/-
The mass of a solution over an open set at other times.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBeta
import Canon.Lemmas.SeibergWitten.LargeField.MassTransport
import Canon.Lemmas.SeibergWitten.LargeField.SmallerSets
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The mass at other times

Let `(a, φ)` be a solution with the perturbation `r v - b` over an open set `U` of a closed
three-manifold, for times between `-S` and `S`. The mass with a weight that moves in the time
changes slowly: its derivative is bounded by its root. So the mass over a compact subset at all
times is bounded by the mass over `U` near the time zero.

## Main results

* `SeibergWitten.LargeField.sqrt_one_add_le_of_hasDerivAt`: functions that grow slowly.
* `SeibergWitten.LargeField.exists_isTamePathOn`: solutions over an open set have a small part `β`
  inside.
* `SeibergWitten.LargeField.exists_mass_le_of_time`: the mass at other times.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- **Functions on a segment whose derivative is bounded by their root.** -/
theorem sqrt_one_add_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ s ∈ uIcc a b, HasDerivAt f (f' s) s) (h0 : ∀ s ∈ uIcc a b, 0 ≤ f s)
    (h : ∀ s ∈ uIcc a b, |f' s| ≤ C * √(1 + f s)) :
    √(1 + f b) ≤ √(1 + f a) + C / 2 * |b - a| := by
  have h1 : ∀ s ∈ uIcc a b, HasDerivWithinAt (fun s => √(1 + f s)) (f' s / (2 * √(1 + f s)))
      (uIcc a b) s := fun s hs =>
    (((hf s hs).const_add 1).sqrt (by linarith [h0 s hs])).hasDerivWithinAt
  have h2 := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := C / 2)
    (fun s hs => by
      have h3 : 0 < √(1 + f s) := Real.sqrt_pos.2 (by linarith [h0 s hs])
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * √(1 + f s)),
        div_le_iff₀ (by positivity)]
      linarith [h s hs]) left_mem_uIcc right_mem_uIcc
  exact sub_le_iff_le_add'.1 ((le_abs_self _).trans h2)

/-- A function that is not negative has a bounded integral over an interval if it has over all
intervals of length `ρ` around its points. -/
theorem integral_le_ceil_mul {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {ρ T C : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (h : ∀ c, |c| ≤ T → ∫ t in (c - ρ / 2)..(c + ρ / 2), f t ≤ C) :
    ∫ t in (-T)..T, f t ≤ ⌈2 * T / ρ⌉₊ * C := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  set n := ⌈2 * T / ρ⌉₊
  have hn : 2 * T / ρ ≤ n := Nat.le_ceil _
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h1 : 2 * T / n ≤ ρ := (div_le_comm₀ hρ hn0).1 hn
  have h2 : 0 < 2 * T / n := by positivity
  have h3 := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => -T + k * (2 * T / n)) (n := n) fun k _ => hi _ _
  have h4 : -T + n * (2 * T / n) = T := by field_simp; ring
  simp only [h4, Nat.cast_zero, zero_mul, add_zero] at h3
  rw [← h3]
  refine (Finset.sum_le_card_nsmul _ _ C fun k hk => ?_).trans_eq (by simp)
  have hk1 : (k + 1 : ℝ) * (2 * T / n) ≤ n * (2 * T / n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.1 hk) h2.le
  have hk0 : 0 ≤ k * (2 * T / n) := by positivity
  push_cast
  refine (intervalIntegral.integral_mono_interval ?_ ?_ ?_ (ae_of_all _ h0) (hi _ _)).trans
    (h (-T + (k + 1 / 2) * (2 * T / n)) (abs_le.2 ⟨?_, ?_⟩)) <;> linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {U K : Set Y}

/-- The derivative of the integral of a family of functions. -/
theorem hasDerivAt_slabIntegral_curry {a b : ℝ} {F F' : C(ℝ × ℝ × Y, ℝ)}
    (h : ∀ s t y, HasDerivAt (fun s => F (s, t, y)) (F' (s, t, y)) s) (s : ℝ) :
    HasDerivAt (fun s => slabIntegral he U a b (F.curry s)) (slabIntegral he U a b (F'.curry s))
      s := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod ((isCompact_uIcc (a := a)
    (b := b)).prod (isCompact_univ (X := Y)))).exists_bound_of_continuousOn (f := F')
      F'.continuous.continuousOn
  have h1 (F : C(ℝ × ℝ × Y, ℝ)) (s : ℝ) :
      Continuous fun t => ∫ y in U, F (s, t, y) ∂frameVolume e :=
    continuous_setIntegral_frameVolume he U (F.curry s)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => ∫ y in U, F (s, t, y) ∂frameVolume e)
    (F' := fun s t => ∫ y in U, F' (s, t, y) ∂frameVolume e)
    (bound := fun _ => C * (frameVolume e).real U) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun s => (h1 F s).aestronglyMeasurable) ((h1 F s).intervalIntegrable _ _)
    (h1 F' s).aestronglyMeasurable (.of_forall fun t ht x hx => norm_setIntegral_le_of_norm_le_const
      (measure_lt_top _ _) fun y _ => hC (x, t, y) ⟨?_, uIoc_subset_uIcc ht, mem_univ y⟩)
    intervalIntegrable_const (.of_forall fun t _ x _ => hasDerivAt_setIntegral_frameVolume he U
      (F := F.comp ⟨fun p => (p.1, t, p.2), by fun_prop⟩)
      (F' := F'.comp ⟨fun p => (p.1, t, p.2), by fun_prop⟩) (fun s y => h s t y) x)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The integral over a smaller piece is at most the one with a weight that is at least one
there. -/
theorem integral_le_slabIntegral_mul {F w : C(ℝ × Y, ℝ)} (hF : ∀ p, 0 ≤ F p) (hw : ∀ p, 0 ≤ w p)
    (hU : MeasurableSet U) (hK : K ⊆ U) {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (h : ∀ t ∈ Icc a b, ∀ y ∈ K, 1 ≤ w (t, y)) :
    ∫ t in a..b, ∫ y in K, F (t, y) ∂frameVolume e ≤ slabIntegral he U c d (w * F) := by
  have hi (F : C(ℝ × Y, ℝ)) (t : ℝ) (U : Set Y) :
      IntegrableOn (fun y => F (t, y)) U (frameVolume e) :=
    (MonopoleFloer.integrable_frameVolume he (F.continuous.comp (.prodMk_right t))).integrableOn
  refine (intervalIntegral.integral_mono_on hab
    ((continuous_setIntegral_frameVolume he K F).intervalIntegrable _ _)
    ((continuous_setIntegral_frameVolume he U (w * F)).intervalIntegrable _ _) fun t ht => ?_).trans
      (slabIntegral_le_of_subset hU hca hab hbd fun t _ y _ => mul_nonneg (hw _) (hF _))
  have h1 : MeasurableSet {y | 1 ≤ w (t, y)} :=
    (isClosed_le continuous_const (w.continuous.comp (.prodMk_right t))).measurableSet
  refine (setIntegral_mono_set (hi F t (U ∩ {y | 1 ≤ w (t, y)})) (ae_of_all _ fun _ => hF _)
    (subset_inter hK (h t ht)).eventuallyLE).trans ((setIntegral_mono_on (hi F t _) (hi (w * F) t _)
      (hU.inter h1) fun y hy => le_mul_of_one_le_left (hF _) hy.2).trans
        (setIntegral_mono_set (hi (w * F) t U) (ae_of_all _ fun _ => mul_nonneg (hw _) (hF _))
          inter_subset_left.eventuallyLE))

/-- The integral with a weight that is at most one. -/
theorem slabIntegral_mul_le_integral {F w : C(ℝ × Y, ℝ)} (hF : ∀ p, 0 ≤ F p) (hw : ∀ p, w p ≤ 1)
    (hU : MeasurableSet U) {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (h : ∀ t y, w (t, y) ≠ 0 → t ∈ Icc a b ∧ y ∈ K) :
    slabIntegral he U c d (w * F) ≤ ∫ t in a..b, ∫ y in K, F (t, y) ∂frameVolume e := by
  have hi (F : C(ℝ × Y, ℝ)) (t : ℝ) (U : Set Y) :
      IntegrableOn (fun y => F (t, y)) U (frameVolume e) :=
    (MonopoleFloer.integrable_frameVolume he (F.continuous.comp (.prodMk_right t))).integrableOn
  have h0 {a' b' : ℝ} (hab' : a' ≤ b') (h' : ∀ t ∈ Ioo a' b', t ∉ Icc a b) :
      slabIntegral he U a' b' (w * F) ≤ 0 := by
    refine (slabIntegral_mono (G := 0) hU hab' fun t ht y _ => ?_).trans_eq (map_zero _)
    have : w (t, y) = 0 := not_imp_comm.1 (fun h1 => (h t y h1).1) (h' t ht)
    simp [this]
  have h1 := h0 hca fun t ht h => ht.2.not_ge h.1
  have h2 := h0 hbd fun t ht h => ht.1.not_ge h.2
  have h3 : slabIntegral he U a b (w * F) ≤ ∫ t in a..b, ∫ y in K, F (t, y) ∂frameVolume e := by
    refine intervalIntegral.integral_mono_on hab
      ((continuous_setIntegral_frameVolume he U (w * F)).intervalIntegrable _ _)
      ((continuous_setIntegral_frameVolume he K F).intervalIntegrable _ _) fun t _ => ?_
    have h4 : MeasurableSet {y | w (t, y) ≠ 0} :=
      (isOpen_ne_fun (w.continuous.comp (.prodMk_right t)) continuous_const).measurableSet
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU (s := U ∩ {y | w (t, y) ≠ 0})
      inter_subset_left fun y hy => by simp [not_ne_iff.1 fun h => hy.2 ⟨hy.1, h⟩]]
    exact (setIntegral_mono_on (hi (w * F) t _) (hi F t _) (hU.inter h4) fun y _ =>
      mul_le_of_le_one_left (hF _) (hw _)).trans (setIntegral_mono_set (hi F t K)
        (ae_of_all _ fun _ => hF _) (LE.le.eventuallyLE fun y hy => (h t y hy.2).2))
  linarith [slabIntegral_add_adjacent (he := he) (U := U) (w * F) c a b,
    slabIntegral_add_adjacent (he := he) (U := U) (w * F) c b d]

variable [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hU : IsOpen U)

include hdir hn hv hv1 hb hU in
/-- **Solutions over an open set** have a small part `β` inside. -/
theorem exists_isTamePathOn (hK : closure K ⊆ U) {S S' : ℝ} (hS : S' < S) (hS0 : 0 < S) :
    ∃ κ, 1 ≤ κ ∧ ∀ r, κ ≤ r → ∀ D z, IsPathOn he u v b r D S U z →
      IsTamePathOn he u v b κ r D S' K z := by
  obtain ⟨κ, hκ, h⟩ := exists_mul_norm_sq_betaPath_le_inside (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (v := fun _ => v) (b := fun _ => b) (isFrameFamily_const he) (fun _ => hdir)
    (fun _ => hn) isCompact_singleton (hv.comp contMDiff_snd) (fun _ => hv1) (hb.comp contMDiff_snd)
    (O := Ioo (-S) S ×ˢ U) (A := Icc (-S') S' ×ˢ closure K) (isOpen_Ioo.prod hU)
    (isCompact_Icc.prod isClosed_closure.isCompact)
    (prod_mono (Icc_subset_Ioo (neg_lt_neg hS) hS) hK)
  exact ⟨κ, hκ, fun r hr D z hz =>
    { hz.mono (by linarith) le_rfl (subset_closure.trans hK) hS.le hS0 with
      norm_sq_betaPath_le t ht y hy := h 0 rfl r hr z
        (fun p hp => hz.isPathAt p.1 (abs_lt.2 hp.1) p.2 hp.2)
        (fun p hp => hz.norm_le p.1 (abs_lt.2 hp.1) p.2 hp.2) (t, y)
        ⟨abs_le.1 ht.le, subset_closure hy⟩ }⟩

variable (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
  (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0)

include hdir hn hv hv1 hb hU hv0 hb0 in
/-- **The mass with a weight that moves in the time** changes slowly. -/
theorem exists_sqrt_integral_shift_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) {ζ : Y → ℝ} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (hζ0 : ∀ y, 0 ≤ ζ y)
    (hζU : tsupport ζ ⊆ U) {S : ℝ} (hS : 0 < S) {κ : ℝ} (hκ : 0 < κ) (D : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, IsTamePathOn he u v b κ r D S U z → ∀ c,
      (∀ s ∈ uIcc 0 c, tsupport (fun t => χ (t + s)) ⊆ Ioo (-S) S) →
      √(1 + ∫ t in (-S)..S, ∫ y in U, (χ (t + c) * ζ y) ^ 2 *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) ≤
      √(1 + ∫ t in (-S)..S, ∫ y in U, (χ t * ζ y) ^ 2 *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) + C / 2 * |c| := by
  obtain ⟨N, hN⟩ := exists_isCutOff_mul (he := he) hχ hχc hχ0 (ζ := fun _ => ζ)
    (hζ.comp contMDiff_snd) (fun _ => hζ0) 0 0 S U
  obtain ⟨C, hC, h⟩ := exists_abs_integral_deriv_le (he := he) hdir hn hv (fun y _ => hv1 y) hb hS
    hU hv0 hb0 hκ N D
  refine ⟨C, hC, fun r hr z hz c hc => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hs := (hz.isPathAt 0 (by rwa [abs_zero]) y₀ hy₀).smooth
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs).continuous
  have hχ2 : ContDiff ℝ ∞ fun t => χ t ^ 2 := hχ.pow 2
  have hp : Continuous fun p : ℝ × ℝ × Y => p.2.1 + p.1 := by fun_prop
  have hζc : Continuous fun p : ℝ × ℝ × Y => ζ p.2.2 := hζ.continuous.comp (by fun_prop)
  let G : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.2.1 p.2.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub ((hα.comp continuous_snd).norm.pow 2)).abs⟩
  let w : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => (χ (p.2.1 + p.1) * ζ p.2.2) ^ 2,
    ((hχ.continuous.comp hp).mul hζc).pow 2⟩
  let w' : C(ℝ × ℝ × Y, ℝ) := ⟨fun p => deriv (fun t => χ t ^ 2) (p.2.1 + p.1) * ζ p.2.2 ^ 2,
    ((hχ2.continuous_deriv (by simp)).comp hp).mul (hζc.pow 2)⟩
  have h1 (s t : ℝ) (y : Y) : HasDerivAt (fun s => (w * G) (s, t, y)) ((w' * G) (s, t, y)) s := by
    have h2 := ((hχ2.differentiable (by simp)) (t + s)).hasDerivAt.comp_const_add t s
    refine ((h2.mul_const (ζ y ^ 2)).mul_const (G (s, t, y))).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    exact congrArg (· * G (s, t, y)) (mul_pow _ _ _)
  have h2 := sqrt_one_add_le_of_hasDerivAt (a := 0) (b := c) (C := C)
    (fun s _ => hasDerivAt_slabIntegral_curry (he := he) (U := U) (a := -S) (b := S) h1 s)
    (fun s _ => slabIntegral_nonneg hU.measurableSet (by linarith) fun t _ y _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hC.le.trans hr) (abs_nonneg _))) fun s hs => by
      refine Eq.trans_le (congrArg abs (intervalIntegral.integral_congr fun t _ =>
        integral_congr_ae (.of_forall fun y => ?_)))
          (h _ (hN s (hc s hs) 0 ⟨le_rfl, le_rfl⟩ hζU) r hr z hz)
      simp only [mul_pow]
      rw [deriv_mul_const_field, deriv_comp_add_const (fun t => χ t ^ 2)]
      rfl
  rw [sub_zero] at h2
  refine h2.trans_eq (congrArg (fun x => √(1 + x) + C / 2 * |c|) ?_)
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  exact congrArg (fun s => (χ s * ζ y) ^ 2 * _) (add_zero t)

include hdir hn hv hv1 hb hU hv0 hb0 in
/-- **The mass at other times** is bounded by the mass near the time zero. -/
theorem exists_mass_le_of_time (hK : IsCompact K) (hKU : K ⊆ U) (D : ℝ) {ρ S : ℝ} (hρ : 0 < ρ)
    (hS : 2 * ρ ≤ S) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, IsPathOn he u v b r D S U z →
      mass he u v r z ρ U ≤ D → mass he u v r z (S - ρ) K ≤ C := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.2 hKU)
  have hVU' := subset_closure.trans hVU
  obtain ⟨ζ, hζ0, hζ1, hζ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  have hζV : tsupport ζ ⊆ V := fun y => not_imp_not.1 fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (hζ0.filter_mono (nhds_le_nhdsSet h))
  obtain ⟨χ, hχ, hχc, hχS, hχ0, hχ1, hχ1'⟩ := exists_timeCutOff (S' := ρ / 2) (S := 3 * ρ / 4)
    (by linarith) (by linarith)
  obtain ⟨κ, hκ, ht⟩ := exists_isTamePathOn (he := he) hdir hn hv hv1 hb hU hVU (S := S)
    (S' := S - ρ / 4) (by linarith) (by linarith)
  obtain ⟨C, hC, h⟩ := exists_sqrt_integral_shift_le (he := he) hdir hn hv hv1 hb hV
    (fun y hy => hv0 y (hVU' hy)) (fun y hy => hb0 y (hVU' hy)) hχ hχc hχ0 ζ.contMDiff
    (fun y => (hζ y).1) hζV (S := S - ρ / 4) (by linarith) (zero_lt_one.trans_le hκ) D
  have hn1 : 1 ≤ (⌈2 * (S - ρ) / ρ⌉₊ : ℝ) :=
    ((one_le_div hρ).2 (by linarith)).trans (Nat.le_ceil _)
  refine ⟨⌈2 * (S - ρ) / ρ⌉₊ * ((√(1 + D) + C / 2 * (S - ρ)) ^ 2 + C + κ), by positivity,
    fun r hr z hz hD => ?_⟩
  have hr1 := (le_mul_of_one_le_left (by positivity) hn1).trans hr
  have hE : 0 ≤ (√(1 + D) + C / 2 * (S - ρ)) ^ 2 := sq_nonneg _
  have hr0 : 0 ≤ r := by linarith
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [subset_empty_iff.1 hKU, mass]
    simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero]
    positivity
  have hs := (hz.isPathAt 0 (by rw [abs_zero]; linarith) y₀ hy₀).smooth
  have hα := (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs).continuous
  let G : C(ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub (hα.norm.pow 2)).abs⟩
  have hG (p : ℝ × Y) : 0 ≤ G p := mul_nonneg hr0 (abs_nonneg _)
  refine integral_le_ceil_mul (continuous_setIntegral_frameVolume he K G)
    (fun t => integral_nonneg fun y => hG (t, y)) hρ (by linarith) fun c hc => ?_
  have hζc : Continuous fun p : ℝ × Y => ζ p.2 := ζ.contMDiff.continuous.comp continuous_snd
  let w (η : C(ℝ, ℝ)) : C(ℝ × Y, ℝ) := ⟨fun p => (η p.1 * ζ p.2) ^ 2,
    ((η.continuous.comp continuous_fst).mul hζc).pow 2⟩
  have h2 := h r (by linarith) z (ht r (by linarith) D z hz) (-c) fun s hs =>
    (tsupport_comp_subset_preimage χ (by fun_prop : Continuous fun t => t + s)).trans fun t ht => by
      have h3 := abs_sub_left_of_mem_uIcc hs
      rw [sub_zero, sub_zero, abs_neg] at h3
      have h4 := abs_le.1 (h3.trans hc)
      exact ⟨by linarith [(hχS ht).1], by linarith [(hχS ht).2]⟩
  have h3 := integral_le_slabIntegral_mul (he := he) (F := G)
    (w := w ⟨fun t => χ (t + -c), hχ.continuous.comp (by fun_prop)⟩)
    (U := V) (K := K) (a := c - ρ / 2) (b := c + ρ / 2) (c := -(S - ρ / 4)) (d := S - ρ / 4) hG
    (fun _ => sq_nonneg _) hV.measurableSet hKV (by linarith [abs_le.1 hc]) (by linarith)
    (by linarith [abs_le.1 hc]) fun t ht y hy => by
      change 1 ≤ (χ (t + -c) * ζ y) ^ 2
      rw [hχ1' (t + -c) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        (hζ1.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds, one_mul, one_pow]
  have h4 := slabIntegral_mul_le_integral (he := he) (F := G) (w := w ⟨χ, hχ.continuous⟩)
    (U := V) (K := U) (a := -ρ) (b := ρ) (c := -(S - ρ / 4)) (d := S - ρ / 4) hG
    (fun p => pow_le_one₀ (mul_nonneg (hχ0 _) (hζ _).1) (mul_le_one₀ (hχ1 _) (hζ _).1 (hζ _).2))
    hV.measurableSet (by linarith) (by linarith) (by linarith) fun t y h => by
      have h5 : χ t * ζ y ≠ 0 := fun h5 =>
        h ((congrArg (· ^ 2) h5).trans (zero_pow two_ne_zero))
      have h6 := hχS (subset_tsupport _ (left_ne_zero_of_mul h5))
      exact ⟨⟨by linarith [h6.1], by linarith [h6.2]⟩,
        hVU' (hζV (subset_tsupport _ (right_ne_zero_of_mul h5)))⟩
  rw [abs_neg] at h2
  have h5 := (Real.sqrt_le_iff.1 (h2.trans (add_le_add
    (Real.sqrt_le_sqrt (add_le_add_right (h4.trans hD) 1))
      (mul_le_mul_of_nonneg_left hc (by positivity))))).2
  refine h3.trans (le_trans ?_ (by linarith :
    (√(1 + D) + C / 2 * (S - ρ)) ^ 2 ≤ (√(1 + D) + C / 2 * (S - ρ)) ^ 2 + C + κ))
  exact (le_add_of_nonneg_left zero_le_one).trans h5

end SeibergWitten.LargeField
