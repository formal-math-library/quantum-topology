/-
Exponential decay of the velocity of a trajectory on the slices where the Hessian has a gap.
-/
import Canon.Lemmas.Analysis.ExponentialMaximum
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GapStability
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The square mean of the velocity on the slices

Along a solution of the flow equation the velocity `v` satisfies `v' = L v` with `L` the perturbed
Hessian at the connection of the time.  As `L` is symmetric, the square mean `h` of `v` satisfies
`h'' ≥ 4 |L v|² - O(sup |v|) h`.  Where the Hessian has a gap this is `h'' ≥ μ² h`, so on an
interval `h` is at most the sum of two exponentials falling from the values at the ends.

## Main results

* `FarTopology.InstantonClosed.exists_abs_slice_second_deriv_le`: the second derivative of `h`.
* `FarTopology.InstantonClosed.exists_slice_decay`: decay on an interval with a gap.
* `FarTopology.InstantonClosed.exists_decay_near`, `exists_decay_atTop_near`,
  `exists_decay_atBot_near`: decay near a connection whose Hessian has a gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]

/-- The square mean pairing of two smooth paths of forms is differentiated by the product rule. -/
theorem hasDerivAt_l2Inner [CompactSpace M] [T2Space M] (e : OrientedFrame o) {u w : ℝ → Form M}
    (hu : IsSmoothPath u) (hw : IsSmoothPath w) (t : ℝ) :
    HasDerivAt (fun s => l2Inner e (u s) (w s))
      (l2Inner e (formVelocity u t) (w t) + l2Inner e (u t) (formVelocity w t)) t := by
  have hu' := isSmoothPath_formVelocity hu
  have hw' := isSmoothPath_formVelocity hw
  have hc : ∀ {z : ℝ → Form M}, IsSmoothPath z → ∀ (a : Fin 3),
      Continuous fun p : ℝ × M => z p.1 a p.2 := fun hz a => (hz a).continuous
  have hs : ∀ {z : ℝ → Form M}, IsSmoothPath z → ∀ s (a : Fin 3), Continuous (z s a) :=
    fun hz s a => (contMDiff_slice (hz a) s).continuous
  refine (hasDerivAt_integral_family e (f' := fun s x => (∑ a, ⟪formVelocity u s a x, w s a x⟫) +
      ∑ a, ⟪u s a x, formVelocity w s a x⟫)
    (fun s => continuous_finsetSum _ fun a _ => (hs hu s a).inner (hs hw s a))
    ((continuous_finsetSum _ fun a _ => (hc hu' a).inner (hc hw a)).add
      (continuous_finsetSum _ fun a _ => (hc hu a).inner (hc hw' a)))
    (fun s x => ?_) t).congr_deriv ?_
  · rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun a _ => ?_
    exact ((hasDerivAt_formVelocity hu s a x).inner ℝ
      (hasDerivAt_formVelocity hw s a x)).congr_deriv (add_comm _ _)
  · rw [l2Inner, l2Inner, ← integral_add (integrable_inner_forms e (hs hu' t) (hs hw t))
      (integrable_inner_forms e (hs hu t) (hs hw' t))]

variable [CompactSpace M] [T2Space M] {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pair with vanishing function part. -/
theorem isSmoothPair_zero_form {b : Form M} (hb : IsConnection b) :
    IsSmoothPair ((0 : M → ℍ[ℝ]), b) :=
  ⟨contMDiff_const, fun _ => Quaternion.re_zero, hb⟩

/-- Where a path solves the flow equation near a time, the derivative of the velocity there is the
Hessian of it, and the function part of the Hessian of it vanishes. -/
theorem hessian_velocity {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    {t : ℝ} (hflow : ∀ᶠ s in 𝓝 t, formVelocity A s = vectorField P π (A s)) :
    hessian P π (A t) (0, formVelocity A t) = (0, formVelocity (formVelocity A) t) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · have h0 := congrFun (covAdjoint_vectorField P π (hA' t)) x
    rw [← hflow.self_of_nhds] at h0
    show covAdjoint e (A t) (formVelocity A t) x + 0 = 0
    rw [h0]
    simp
  · have hc : covDeriv e (A t) 0 a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact add_zero _
    show covDeriv e (A t) 0 a x + starCovCurl e (A t) (formVelocity A t) a x +
      P.gradientDeriv π (A t) (formVelocity A t) a x = formVelocity (formVelocity A) t a x
    rw [hc, zero_add]
    exact ((hasDerivAt_formVelocity (isSmoothPath_formVelocity hA) t a x).unique
      ((hasDerivAt_vectorField_path (π := π) hA hA' t a x).congr_of_eventuallyEq
        (hflow.mono fun s hs => congrFun (congrFun hs a) x))).symm

variable (P) in
/-- **The second derivative of the square mean of the velocity.**  Up to a multiple of
`sup |v| h`, the pairing of the velocity with its second derivative is the square mean of the
first derivative. -/
theorem exists_abs_slice_second_deriv_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A : ℝ → Form M), IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ (t ε : ℝ), (∀ᶠ q in 𝓝 t, formVelocity A q = vectorField P π (A q)) → 0 < ε →
        (∀ᶠ q in 𝓝 t, ∀ a x, ‖formVelocity A q a x‖ ≤ ε) →
          |l2Inner e (formVelocity A t) (formVelocity (formVelocity (formVelocity A)) t) -
              l2Inner e (formVelocity (formVelocity A) t) (formVelocity (formVelocity A) t)| ≤
            K * (1 + P.norm π) * ε * l2Inner e (formVelocity A t) (formVelocity A t) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_sqMean_hessian_sub_le P
  refine ⟨Real.sqrt K₀ + 1, by positivity, fun π A hA hA' t ε hflow hε hsup => ?_⟩
  set v := formVelocity A
  set w := formVelocity v with hwdef
  have hv := isSmoothPath_formVelocity hA
  have hw := isSmoothPath_formVelocity hv
  have hv' := fun s => isConnection_formVelocity hA hA' s
  have hw' := fun s => isConnection_formVelocity hv hv' s
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set c := (Real.sqrt K₀ + 1) * (1 + P.norm π) with hc
  have hc0 : 0 < c := by positivity
  set μ := Manifold.frameVolume e.toFun
  have hu : ∀ s, IsSmoothPair ((0 : M → ℍ[ℝ]), v s) := fun s => isSmoothPair_zero_form (hv' s)
  -- the symmetric operators paired
  have hsym : ∀ s, (∀ᶠ q in 𝓝 s, formVelocity A q = vectorField P π (A q)) →
      l2Inner e (v t) (w s) =
      l2Inner e (hessian P π (A s) (0, v t)).2 (v s) := fun s hs => by
    have h := integral_pairInner_hessian_comm P π (hA' s) (hu t) (hu s)
    rw [hessian_velocity hA hA' hs] at h
    simpa [pairInner, l2Inner, hwdef] using h.symm
  set J := fun s => l2Inner e (v t) (w s) - l2Inner e (w t) (v s) with hJdef
  have hwt : IsSmoothPath fun _ : ℝ => w t := fun a =>
    (contMDiff_slice (hw a) t).comp contMDiff_snd
  have hvt : IsSmoothPath fun _ : ℝ => v t := fun a =>
    (contMDiff_slice (hv a) t).comp contMDiff_snd
  have hzero : ∀ b : Form M, formVelocity (fun _ : ℝ => b) t = 0 := fun b => by
    funext a x
    exact deriv_const _ _
  have hJd : HasDerivAt J (l2Inner e (v t) (formVelocity w t) - l2Inner e (w t) (w t)) t := by
    refine ((hasDerivAt_l2Inner e hvt hw t).sub (hasDerivAt_l2Inner e hwt hv t)).congr_deriv ?_
    simp only [hzero]
    simp [l2Inner, hwdef, v]
  have hJ0 : J t = 0 := by
    simp only [hJdef, sub_eq_zero, l2Inner]
    exact integral_congr_ae (.of_forall fun x =>
      Finset.sum_congr rfl fun a _ => real_inner_comm _ _)
  -- the estimate at nearby times
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hsup.and hflow.eventually_nhds)
  set h := fun s => l2Inner e (v s) (v s)
  have hbound : ∀ s ∈ Metric.ball t δ, s ≠ t → |slope J t s| ≤ c * ε / 2 * (h t + h s) := by
    intro s hs hne
    have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
    set b : Form M := A s + (-1 : ℝ) • A t
    have hb : IsConnection b := (hA' s).add ((hA' t).smul _)
    have hbR : ∀ a x, ‖b a x‖ ≤ ε * |s - t| := fun a x => by
      have hm := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun q => A q a x) (fun q _ => (hasDerivAt_formVelocity hA q a x).hasDerivWithinAt)
        (fun q hq => (hball hq).1 a x) (Metric.mem_ball_self hδ) hs
      simpa [b, ← sub_eq_add_neg] using hm
    set D := hessian P π (A s) (0, v t) - hessian P π (A t) (0, v t)
    have hD : IsSmoothPair D := isSmoothPair_sub (isSmoothPair_hessian P π (hA' s) (hu t))
      (isSmoothPair_hessian P π (hA' t) (hu t))
    have hDc : ∀ a, Continuous (D.2 a) := fun a => (hD.2.2 a).1.continuous
    have hvc : ∀ r a, Continuous (v r a) := fun r a => (contMDiff_slice (hv a) r).continuous
    have hJD : J s = l2Inner e D.2 (v s) := by
      simp only [hJdef, hsym s (hball hs).2]
      rw [l2Inner, l2Inner, l2Inner, ← integral_sub
        (integrable_inner_forms e (fun a =>
          ((isSmoothPair_hessian P π (hA' s) (hu t)).2.2 a).1.continuous) (hvc s))
        (integrable_inner_forms e (fun a => (contMDiff_slice (hw a) t).continuous) (hvc s))]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hwt' : (hessian P π (A t) (0, v t)).2 = w t :=
        congrArg Prod.snd (hessian_velocity hA hA' hflow)
      simp only [← Finset.sum_sub_distrib, D, Prod.snd_sub, Pi.sub_apply, inner_sub_left, hwt']
      rfl
    have hD2 : ∫ x, pairInner D D x ∂μ ≤ (c * (ε * |s - t|)) ^ 2 * h t := by
      have h1 := hK π (A t) b (0, v t) (ε * |s - t|) (hA' t) hb (hu t) (mul_pos hε hpos) hbR
      rw [show A t + b = A s by funext a x; simp [b],
        show ∫ x, pairInner ((0 : M → ℍ[ℝ]), v t) (0, v t) x ∂μ = h t by
          simp [pairInner, h, l2Inner, μ]] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (l2Inner_self_nonneg _))
      rw [mul_pow c]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hc, mul_pow]
      refine mul_le_mul ?_ (by nlinarith) (by positivity) (by positivity)
      nlinarith [Real.sq_sqrt hK₀, Real.sqrt_nonneg K₀]
    set r := c * (ε * |s - t|) with hr
    have hr0 : 0 < r := by positivity
    have hpt : ∀ x, |∑ a, ⟪D.2 a x, v s a x⟫| ≤
        r⁻¹ / 2 * pairInner D D x + r / 2 * ∑ a, ⟪v s a x, v s a x⟫ := fun x => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have key : ∀ a, |⟪D.2 a x, v s a x⟫| ≤
          r⁻¹ / 2 * ⟪D.2 a x, D.2 a x⟫ + r / 2 * ⟪v s a x, v s a x⟫ := fun a => by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        refine (abs_real_inner_le_norm _ _).trans (le_of_mul_le_mul_left ?_ hr0)
        have h2 := two_mul_le_add_sq ‖D.2 a x‖ (r * ‖v s a x‖)
        field_simp
        nlinarith
      refine (Finset.sum_le_sum fun a _ => key a).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [pairInner]
      nlinarith [mul_nonneg (by positivity : 0 ≤ r⁻¹ / 2)
        (real_inner_self_nonneg (x := D.1 x))]
    have hJle : |J s| ≤ r⁻¹ / 2 * ∫ x, pairInner D D x ∂μ + r / 2 * h s := by
      rw [hJD, l2Inner]
      refine abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_inner_forms e hDc (hvc s)).abs
        (((integrable_pairInner_self (e := e) hD).const_mul _).add
          ((integrable_inner_forms e (hvc s) (hvc s)).const_mul _)) hpt).trans_eq ?_)
      rw [Pi.add_def, integral_add ((integrable_pairInner_self (e := e) hD).const_mul _)
        ((integrable_inner_forms e (hvc s) (hvc s)).const_mul _), integral_const_mul,
        integral_const_mul]
      rfl
    have hJle' : |J s| ≤ r / 2 * (h t + h s) := by
      have h3 := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ r⁻¹ / 2)
      have h4 : r⁻¹ / 2 * (r ^ 2 * h t) = r / 2 * h t := by field_simp
      linarith
    rw [slope_def_field, hJ0, sub_zero, abs_div, div_le_iff₀ hpos]
    calc |J s| ≤ r / 2 * (h t + h s) := hJle'
      _ = _ := by rw [hr]; ring
  have hlim : Tendsto (fun s => c * ε / 2 * (h t + h s)) (𝓝[≠] t) (𝓝 (c * ε / 2 * (h t + h t))) :=
    ((((hasDerivAt_l2Inner e hv hv t).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).const_add
      _).const_mul _
  have := le_of_tendsto_of_tendsto hJd.tendsto_slope.abs hlim (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hne hs
    exact hbound s hs hne)
  exact this.trans_eq (by rw [hc]; ring)

variable (P) in
/-- **Decay on an interval with a gap.**  If the Hessians along the solution have the gap `C` and
the velocity is at most `ε` there, the square mean of the velocity is at most the sum of two
exponentials falling from the ends, at any rate `r` with `r² + K (1 + ‖π‖) ε ≤ 4 / C`. -/
theorem exists_slice_decay : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A : ℝ → Form M), IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ (a b C ε r : ℝ), (∀ q ∈ Ioo a b, formVelocity A q = vectorField P π (A q)) → 0 < C →
        0 < ε →
        (∀ q ∈ Icc a b, ∀ i x, ‖formVelocity A q i x‖ ≤ ε) →
        (∀ q ∈ Icc a b, ∀ u, IsSmoothPair u → u.1 = 0 →
          ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C *
            ∫ x, pairInner (hessian P π (A q) u) (hessian P π (A q) u) x
              ∂Manifold.frameVolume e.toFun) →
        r ^ 2 + K * (1 + P.norm π) * ε ≤ 4 / C → ∀ t ∈ Icc a b,
          l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)) +
            l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_slice_second_deriv_le P
  refine ⟨2 * K, by positivity,
    fun π A hA hA' a b C ε r hflow hC hε hsup hgap hr t ht => ?_⟩
  set v := formVelocity A
  set w := formVelocity v with hwdef
  have hv := isSmoothPath_formVelocity hA
  have hw := isSmoothPath_formVelocity hv
  refine le_add_exp_of_sq_mul_le_deriv2 (f := fun s => l2Inner e (v s) (v s)) (μ := r)
    (f' := fun s => l2Inner e (w s) (v s) + l2Inner e (v s) (w s))
    (f'' := fun s => (l2Inner e (formVelocity w s) (v s) + l2Inner e (w s) (w s)) +
      (l2Inner e (w s) (w s) + l2Inner e (v s) (formVelocity w s)))
    (fun s _ => hasDerivAt_l2Inner e hv hv s)
    (fun s _ => (hasDerivAt_l2Inner e hw hv s).add (hasDerivAt_l2Inner e hv hw s))
    (fun s hs => ?_) (l2Inner_self_nonneg _) (l2Inner_self_nonneg _) ht
  have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have h1 := hK π A hA hA' s ε (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hflow) hε
    (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun q hq => hsup q (Ioo_subset_Icc_self hq))
  have h2 := hgap s hs' (0, v s) (isSmoothPair_zero_form (isConnection_formVelocity hA hA' s)) rfl
  rw [hessian_velocity hA hA' (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hflow)] at h2
  simp only [pairInner, inner_self_eq_zero.2 (rfl : ((0 : M → ℍ[ℝ]) _) = 0), zero_add] at h2
  change l2Inner e (v s) (v s) ≤ C * l2Inner e (w s) (w s) at h2
  have hcomm : l2Inner e (formVelocity w s) (v s) = l2Inner e (v s) (formVelocity w s) :=
    integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => real_inner_comm _ _)
  change |l2Inner e (v s) (formVelocity w s) - l2Inner e (w s) (w s)| ≤ _ at h1
  have h0 := l2Inner_self_nonneg (e := e) (v s)
  have h3 : 4 / C * l2Inner e (v s) (v s) ≤ 4 * l2Inner e (w s) (w s) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith
  rw [hcomm]
  nlinarith [(abs_le.1 h1).1, mul_le_mul_of_nonneg_right hr h0]

/-- **Decay near a connection with a gap.**  Near a connection whose Hessian has a lower bound in
square mean, slowly moving solutions of the flow equation decay into the interval from both ends
at a fixed rate. -/
theorem exists_decay_near {γ : Form M} {C : ℝ} (hγ : IsConnection γ) (hC : 0 < C)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ r > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ a b, (∀ q ∈ Ioo a b, formVelocity A q = vectorField P π (A q)) →
        (∀ q ∈ Icc a b, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          ∀ t ∈ Icc a b, l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)) +
            l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)) := by
  obtain ⟨R₀, hR₀, hR₀'⟩ := exists_gap_near P hγ hC.le hgap
  obtain ⟨K, hK0, hK⟩ := exists_slice_decay P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set D := 2 * C * (K * (1 + P.norm π) + 1)
  have hD : 0 < D := by positivity
  refine ⟨min R₀ D⁻¹, lt_min hR₀ (by positivity), Real.sqrt (1 / (2 * C)), by positivity,
    fun A hA hA' a b hflow hnear t ht => hK π A hA hA' a b (4 * C) (min R₀ D⁻¹) _ hflow
      (by positivity) (lt_min hR₀ (by positivity)) (fun q hq i x => (hnear q hq i x).2)
      (fun q hq u hu hu0 => ?_) ?_ t ht⟩
  · have := hR₀' (A q + (-1 : ℝ) • γ) ((hA' q).add (hγ.smul _)) (fun i x => by
      simpa [← sub_eq_add_neg] using (hnear q hq i x).1.trans (min_le_left _ _)) u hu hu0
    rwa [show γ + (A q + (-1 : ℝ) • γ) = A q by module] at this
  · rw [Real.sq_sqrt (by positivity)]
    have h1 : K * (1 + P.norm π) * min R₀ D⁻¹ ≤ (K * (1 + P.norm π) + 1) * D⁻¹ :=
      mul_le_mul (by linarith) (min_le_right _ _) (lt_min hR₀ (by positivity)).le (by positivity)
    have h2 : (K * (1 + P.norm π) + 1) * D⁻¹ = 1 / (2 * C) := by
      simp only [D]
      field_simp
    have h3 : 1 / (2 * C) + 1 / (2 * C) = 4 / (4 * C) := by field_simp; ring
    linarith

/-- **Decay at an end near a connection with a gap.**  A solution that stays near the connection
with small speed on a half line has velocity falling exponentially in square mean there. -/
theorem exists_decay_atTop_near {γ : Form M} {C : ℝ} (hγ : IsConnection γ) (hC : 0 < C)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ r > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ a, (∀ q ∈ Ioi a, formVelocity A q = vectorField P π (A q)) →
        (∀ q ∈ Ici a, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          ∀ t ∈ Ici a, l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)) := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_near hγ hC hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨R, hR, r, hr, fun A hA hA' a hflow hnear t ht => ?_⟩
  set B := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  have hlim : Tendsto (fun b => l2Inner e (formVelocity A a) (formVelocity A a) *
      Real.exp (-r * (t - a)) + B * Real.exp (-r * (b - t))) atTop
      (𝓝 (l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)))) := by
    simpa [← sub_eq_add_neg] using
      ((Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-t)
      tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hr))).const_mul B).const_add
        (l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop t] with b hb
  refine (hdec A hA hA' a b (fun q hq => hflow q hq.1) (fun q hq => hnear q hq.1) t
    ⟨ht, hb⟩).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  exact (le_abs_self _).trans (abs_l2Inner_le hR.le (fun i x => (hnear b (le_trans ht hb) i x).2)
    fun i x => (hnear b (le_trans ht hb) i x).2)

/-- The same at the end at minus infinity. -/
theorem exists_decay_atBot_near {γ : Form M} {C : ℝ} (hγ : IsConnection γ) (hC : 0 < C)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ r > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ b, (∀ q ∈ Iio b, formVelocity A q = vectorField P π (A q)) →
        (∀ q ∈ Iic b, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          ∀ t ∈ Iic b, l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)) := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_near hγ hC hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨R, hR, r, hr, fun A hA hA' b hflow hnear t ht => ?_⟩
  set B := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  have hlim : Tendsto (fun a => B * Real.exp (-r * (t - a)) +
      l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t))) atBot
      (𝓝 (l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)))) := by
    simpa [neg_mul, mul_sub, sub_eq_add_neg, add_comm, mul_add] using
      ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right
      atBot (-(r * t)) (tendsto_id.const_mul_atBot hr))).const_mul B).add_const
        (l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot t] with a ha
  refine (hdec A hA hA' a b (fun q hq => hflow q hq.2) (fun q hq => hnear q hq.2) t
    ⟨ha, ht⟩).trans
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) le_rfl)
  exact (le_abs_self _).trans (abs_l2Inner_le hR.le (fun i x => (hnear a (le_trans ha ht) i x).2)
    fun i x => (hnear a (le_trans ha ht) i x).2)

end FarTopology.InstantonClosed
