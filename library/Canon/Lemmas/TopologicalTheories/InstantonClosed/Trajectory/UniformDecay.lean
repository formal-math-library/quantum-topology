/-
Exponential decay of all derivatives of the velocity of a trajectory near a gap.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SupInterpolation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Lagrange

/-!
# Uniform decay of the jets

Near a connection whose Hessian has a gap the square mean of the velocity of a slowly moving
solution decays exponentially.  Integration by parts along the frame bounds the square mean of
every derivative along the frame by the root of that of the velocity, given bounds of the higher
derivatives; the supremum follows by interpolation.  For a derivative of order `n` in time a
divided difference of step `η ^ (1/n)` gives `O(η)` when the function is `O(η²)` and its derivative
of order `2 n` is bounded.  So, given bounds of all derivatives, they all decay at one rate, with
constants depending on the bounds alone.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_pow_le`: the supremum of a derivative
  along the frame from the square mean of the function.
* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_time_le`: interpolation in time.
* `FarTopology.InstantonClosed.exists_jet_decay_near`, `exists_jet_decay_atTop_near`,
  `exists_jet_decay_atBot_near`: decay of all derivatives of the velocity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- There are weights on `m` integer nodes that pick out one coefficient of a polynomial of degree
less than `m`. -/
theorem exists_node_weights {m n : ℕ} (hn : n < m) :
    ∃ c : ℕ → ℝ, ∀ k < m,
      ∑ i ∈ Finset.range m, c i * (i : ℝ) ^ k = if k = n then (n.factorial : ℝ) else 0 := by
  refine ⟨fun i => n.factorial *
    (Lagrange.basis (Finset.range m) (fun i : ℕ => (i : ℝ)) i).coeff n, fun k hk => ?_⟩
  have h := congrArg (fun p : Polynomial ℝ => p.coeff n) (Lagrange.eq_interpolate
    (s := Finset.range m) (v := fun i : ℕ => (i : ℝ)) (f := (Polynomial.X ^ k : Polynomial ℝ))
    Nat.cast_injective.injOn (by simpa [Polynomial.degree_X_pow] using hk))
  simp only [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
  calc _ = (n.factorial : ℝ) * ∑ i ∈ Finset.range m,
        (i : ℝ) ^ k * (Lagrange.basis (Finset.range m) (fun i : ℕ => (i : ℝ)) i).coeff n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [← h]
        rcases eq_or_ne k n with rfl | hne
        · simp
        · simp [hne, hne.symm]

/-- **Interpolation in time.**  If a smooth function is at most `η²` on a unit interval and its
derivative of order `2 n` is at most `B` there, the derivative of order `n` at the left end is at
most a multiple of `η`. -/
theorem exists_norm_iteratedDeriv_time_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → V) (t η B : ℝ), ContDiff ℝ ∞ g → 0 < η →
      (∀ s ∈ Icc t (t + 1), ‖g s‖ ≤ η ^ 2) →
      (∀ s ∈ Icc t (t + 1), ‖iteratedDeriv (2 * n) g s‖ ≤ B) →
        ‖iteratedDeriv n g t‖ ≤ C * (1 + B) * η * (1 + η) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨1, zero_le_one, fun g t η B _ hη hg hB => ?_⟩
    have ht : t ∈ Icc t (t + 1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
    rw [iteratedDeriv_zero]
    nlinarith [hg t ht, mul_nonneg hB0 hη.le, mul_nonneg hB0 (sq_nonneg η)]
  obtain ⟨p, hp⟩ : ∃ p, 2 * n = p + 1 := ⟨2 * n - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_node_weights (m := 2 * n) (n := n) (by omega)
  set N : ℝ := 2 * (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 1 ≤ N := by simp only [N]; linarith
  refine ⟨(∑ i ∈ Finset.range (2 * n), |c i|) * N ^ n, by positivity,
    fun g t η B hg hη hgb hB => ?_⟩
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB t ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)
  -- the step
  set u := min 1 (η ^ (n : ℝ)⁻¹) with hu
  have hu0 : 0 < u := lt_min one_pos (Real.rpow_pos_of_pos hη _)
  have hun : u ^ n ≤ η :=
    (pow_le_pow_left₀ hu0.le (min_le_right _ _) n).trans_eq
      (Real.rpow_inv_natCast_pow hη.le hn.ne')
  have hlow : η ≤ (1 + η) * u ^ n := by
    rcases min_choice 1 (η ^ (n : ℝ)⁻¹) with h | h <;> rw [← hu] at h <;> rw [h]
    · simp
    · rw [Real.rpow_inv_natCast_pow hη.le hn.ne']
      nlinarith
  set h := u / N with hh
  have hh0 : 0 < h := by positivity
  -- Taylor's formula at the nodes
  have hd : ∀ k : ℕ, ContDiff ℝ k g := fun k => contDiff_infty.1 hg k
  have hwit : ∀ k, ∀ s ∈ Icc t (t + 1),
      iteratedDerivWithin k g (Icc t (t + 1)) s = iteratedDeriv k g s := fun k s hs =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (lt_add_one t)) (hd k).contDiffAt hs
  have hnode : ∀ i ∈ Finset.range (2 * n), t + i * h ∈ Icc t (t + 1) := fun i hi => by
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl ?_⟩
    have hiN : (i : ℝ) ≤ N := by
      have := (Finset.mem_range.1 hi).le
      calc (i : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
        _ = N := by simp [N]
    calc (i : ℝ) * h ≤ N * (u / N) := mul_le_mul_of_nonneg_right hiN hh0.le
      _ = u := by field_simp
      _ ≤ 1 := min_le_left _ _
  set T := fun i : ℕ => ∑ k ∈ Finset.range (p + 1),
    ((k.factorial : ℝ)⁻¹ * (i * h) ^ k) • iteratedDeriv k g t
  have hrem : ∀ i ∈ Finset.range (2 * n),
      ‖g (t + i * h) - T i‖ ≤ B * (i * h) ^ (2 * n) := fun i hi => by
    have h1 := taylor_mean_remainder_bound (f := g) (n := p) (C := B)
      (le_add_of_nonneg_right zero_le_one : t ≤ t + 1) (hd (p + 1)).contDiffOn (hnode i hi)
      fun s hs => by rw [hwit (p + 1) s hs, ← hp]; exact hB s hs
    rw [taylor_within_apply] at h1
    simp only [add_sub_cancel_left] at h1
    rw [Finset.sum_congr rfl fun k _ =>
      congrArg _ (hwit k t ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)] at h1
    refine h1.trans ((div_le_self ?_ ?_).trans_eq (by rw [hp]))
    · positivity
    · exact_mod_cast Nat.one_le_iff_ne_zero.2 p.factorial_ne_zero
  have hsum : ∑ i ∈ Finset.range (2 * n), c i • T i = h ^ n • iteratedDeriv n g t := by
    simp only [T, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single n]
    · rw [← Finset.sum_smul]
      congr 1
      calc ∑ i ∈ Finset.range (2 * n), c i * ((n.factorial : ℝ)⁻¹ * (i * h) ^ n) =
          (n.factorial : ℝ)⁻¹ * h ^ n * ∑ i ∈ Finset.range (2 * n), c i * (i : ℝ) ^ n := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = h ^ n := by
            rw [hc n (by omega), if_pos rfl]
            field_simp [Nat.cast_ne_zero.2 n.factorial_ne_zero]
    · intro k hk hne
      rw [← Finset.sum_smul]
      refine smul_eq_zero_of_left ?_ _
      calc ∑ i ∈ Finset.range (2 * n), c i * ((k.factorial : ℝ)⁻¹ * (i * h) ^ k) =
          (k.factorial : ℝ)⁻¹ * h ^ k * ∑ i ∈ Finset.range (2 * n), c i * (i : ℝ) ^ k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hc k (hp ▸ Finset.mem_range.1 hk), if_neg hne, mul_zero]
    · exact fun hnot => absurd (Finset.mem_range.2 (by omega)) hnot
  have hup : u ^ (2 * n) ≤ η * u ^ n := by
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hun (pow_nonneg hu0.le n)
  have hnorm : h ^ n * ‖iteratedDeriv n g t‖ ≤
      (∑ i ∈ Finset.range (2 * n), |c i|) * (η ^ 2 + B * u ^ (2 * n)) := by
    rw [← abs_of_pos (pow_pos hh0 n), ← Real.norm_eq_abs, ← norm_smul, ← hsum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : (i : ℝ) * h ≤ u := by
      have := Finset.mem_range.1 hi
      calc (i : ℝ) * h ≤ N * (u / N) := mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 this.le).trans_eq (by simp [N])) hh0.le
        _ = u := by field_simp
    calc ‖T i‖ = ‖g (t + i * h) - (g (t + i * h) - T i)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hgb _ (hnode i hi)) ((hrem i hi).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hB0)))
  have hη2 : η ^ 2 + B * u ^ (2 * n) ≤ (1 + B) * η * (1 + η) * u ^ n := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hη.le, mul_le_mul_of_nonneg_left hup hB0,
      mul_nonneg (mul_nonneg hB0 hη.le) (mul_nonneg hη.le (pow_nonneg hu0.le n))]
  have hS : 0 ≤ ∑ i ∈ Finset.range (2 * n), |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine le_of_mul_le_mul_left (a := h ^ n) ?_ (pow_pos hh0 n)
  refine hnorm.trans ((mul_le_mul_of_nonneg_left hη2 hS).trans_eq ?_)
  rw [hh, div_pow]
  field_simp

/-- An exponential of the rate `r` is the twenty-fourth power of one of the rate `r / 24`. -/
theorem exp_neg_eq_pow (r s : ℝ) : Real.exp (-r * s) = Real.exp (-(r / 24) * s) ^ 24 := by
  rw [← Real.exp_nat_mul]
  ring_nf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives along a word of a smooth family form a smooth family. -/
theorem contMDiff_iteratedDeriv_family (e : OrientedFrame o) {F : ℝ → M → ℍ[ℝ]}
    (hF : IsSmoothFamily F) (w : List (Fin 3)) :
    IsSmoothFamily fun t => e.iteratedDeriv w (F t) := by
  induction w with
  | nil => exact hF
  | cons a v ih => exact contMDiff_deriv_family e ih a

/-- The derivative in time commutes with the derivatives along a word. -/
theorem hasDerivAt_iteratedDeriv_family (e : OrientedFrame o) {F : ℝ → M → ℍ[ℝ]}
    (hF : IsSmoothFamily F) (w : List (Fin 3)) (t : ℝ) (x : M) :
    HasDerivAt (fun s => e.iteratedDeriv w (F s) x)
      (e.iteratedDeriv w (fun y => deriv (fun s => F s y) t) x) t := by
  induction w generalizing x with
  | nil => exact ((contDiff_time hF x).differentiable (by simp) t).hasDerivAt
  | cons a v ih =>
    refine (hasDerivAt_deriv_family e (contMDiff_iteratedDeriv_family e hF v) a t x).congr_deriv ?_
    exact congrArg (fun f => Manifold.frameDeriv e.toFun a f x) (funext fun y => (ih y).deriv)

/-- The iterated velocities of a smooth path are smooth. -/
theorem isSmoothPath_formVelocity_iterate {A : ℝ → Form M} (hA : IsSmoothPath A) (j : ℕ) :
    IsSmoothPath (formVelocity^[j] A) := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isSmoothPath_formVelocity ih

/-- The derivatives in time of a derivative along the frame are those of the iterated
velocities. -/
theorem iteratedDeriv_iteratedDeriv_velocity (e : OrientedFrame o) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (w : List (Fin 3)) (i : Fin 3) (x : M) (j : ℕ) :
    _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (A s i) x) =
      fun s => e.iteratedDeriv w (formVelocity^[j] A s i) x := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun s => (hasDerivAt_iteratedDeriv_family e
      (isSmoothPath_formVelocity_iterate hA j i) w s x).deriv

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The pairing of a derivative along a word with a function is bounded by the square mean of the
first and the jets of the second. -/
theorem exists_abs_integral_inner_iteratedDeriv_le (e : OrientedFrame o) (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h →
        |∫ x, ⟪e.iteratedDeriv w f x, h x⟫ ∂Manifold.frameVolume e.toFun| ≤
          C * meanNorm e.toFun f * jetNorm e.toFun w.length h := by
  induction w with
  | nil =>
    refine ⟨1, zero_le_one, fun f h hf hh => ?_⟩
    have mf := memLp_two_of_continuous e.isFrame hf.continuous
    have mh := memLp_two_of_continuous e.isFrame hh.continuous
    have key := abs_real_inner_le_norm (mf.toLp f) (mh.toLp h)
    rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at key
    rw [one_mul]
    refine (le_of_eq (congrArg abs (integral_congr_ae ?_))).trans key
    filter_upwards [mf.coeFn_toLp, mh.coeFn_toLp] with x h1 h2
    simp only [h1, h2]
    rfl
  | cons a v ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    set Z : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun x =>
      ContinuousLinearMap.lsmul ℝ ℝ (Manifold.frameDivergence e.isFrame a x)
    have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ Z :=
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).contMDiff.comp
        (contMDiff_finsetSum fun j _ => Manifold.contMDiff_structureFunction
          e.isFrame j a j)
    obtain ⟨D, hD, hD'⟩ := exists_jetNorm_clm_le e.isFrame v.length hZ
    refine ⟨C * (1 + D), by positivity, fun f h hf hh => ?_⟩
    set g := e.iteratedDeriv v f
    have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := e.contMDiff_iteratedDeriv v hf
    have hdh := contMDiff_frameDeriv' e.isFrame a hh
    have hdg := contMDiff_frameDeriv' e.isFrame a hg
    have hZh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => Z x (h x) := Manifold.contMDiff_bilin
      (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) hZ hh
    set h' : M → ℍ[ℝ] := Manifold.frameDeriv e.toFun a h + fun x => Z x (h x)
    have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h' := hdh.add hZh
    have hparts : ∫ x, ⟪e.iteratedDeriv (a :: v) f x, h x⟫ ∂Manifold.frameVolume e.toFun =
        -∫ x, ⟪g x, h' x⟫ ∂Manifold.frameVolume e.toFun := by
      rw [eq_neg_iff_add_eq_zero, ← integral_add
        (integrable_of_continuous e.isFrame (hdg.continuous.inner hh.continuous))
        (integrable_of_continuous e.isFrame (hg.continuous.inner hh'.continuous))]
      have h0 := Manifold.integral_frameDeriv_add_frameDivergence_smul e.isFrame a
        (h := fun x => ⟪g x, h x⟫)
        ((((contDiff_inner (𝕜 := ℝ) (n := ∞)).contMDiff).comp (hg.prodMk_space hh)).of_le
          (by simp)) (HasCompactSupport.of_compactSpace _)
      refine (integral_congr_ae (.of_forall fun x => ?_)).trans h0
      have hd : Manifold.frameDeriv e.toFun a (fun x => ⟪g x, h x⟫) x =
          ⟪Manifold.frameDeriv e.toFun a g x, h x⟫ + ⟪g x, Manifold.frameDeriv e.toFun a h x⟫ :=
        Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ) (hg.mdifferentiableAt (by simp))
          (hh.mdifferentiableAt (by simp))
      rw [hd]
      simp only [h', Z, Pi.add_apply, inner_add_right, ContinuousLinearMap.lsmul_apply,
        inner_smul_right, smul_eq_mul]
      rw [show e.iteratedDeriv (a :: v) f x = Manifold.frameDeriv e.toFun a g x from rfl]
      ring
    rw [hparts, abs_neg]
    refine (hC' f h' hf hh').trans ?_
    have hmono := jetNorm_mono (e := e.toFun) v.length.le_succ h
    have hj : jetNorm e.toFun v.length h' ≤ (1 + D) * jetNorm e.toFun (v.length + 1) h :=
      (jetNorm_add_le e.isFrame _ hdh hZh).trans
        ((add_le_add (jetNorm_frameDeriv_le _ _ _)
          ((hD' h hh).trans (mul_le_mul_of_nonneg_left hmono hD))).trans_eq
            (by rw [add_mul, one_mul]))
    have hf0 : 0 ≤ meanNorm e.toFun f := ENNReal.toReal_nonneg
    exact (mul_le_mul_of_nonneg_left hj (mul_nonneg hC hf0)).trans_eq
      (by simp only [List.length_cons]; ring)

omit [T2Space M] in
/-- Bounds of the derivatives along all words bound the jets of each derivative. -/
theorem exists_jetNorm_iteratedDeriv_le (e : OrientedFrame o) (B : List (Fin 3) → ℝ) :
    ∀ (m : ℕ) (w : List (Fin 3)), ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ u x, ‖e.iteratedDeriv u f x‖ ≤ B u) →
        jetNorm e.toFun m (e.iteratedDeriv w f) ≤ K := by
  have hzero : ∀ w, ∀ f : M → ℍ[ℝ], (∀ u x, ‖e.iteratedDeriv u f x‖ ≤ B u) →
      meanNorm e.toFun (e.iteratedDeriv w f) ≤
        |B w| * meanNorm e.toFun (fun _ : M => (1 : ℝ)) := fun w f hB =>
    meanNorm_le_mul e.isFrame continuous_const (abs_nonneg _) fun x => by
      simpa using (hB w x).trans (le_abs_self _)
  intro m
  induction m with
  | zero =>
    exact fun w => ⟨|B w| * meanNorm e.toFun (fun _ : M => (1 : ℝ)),
      mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, fun f _ hB => hzero w f hB⟩
  | succ m ih =>
    intro w
    choose K hK hK' using fun a => ih (a :: w)
    exact ⟨|B w| * meanNorm e.toFun (fun _ : M => (1 : ℝ)) + ∑ a, K a,
      add_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun a _ => hK a),
      fun f hf hB => add_le_add (hzero w f hB) (Finset.sum_le_sum fun a _ => hK' a f hf hB)⟩

variable [ConnectedSpace M]

/-- **The supremum of a derivative from the square mean of the function**, given bounds of all
derivatives along the frame. -/
theorem exists_norm_iteratedDeriv_pow_le (e : OrientedFrame o) (B : List (Fin 3) → ℝ)
    (w : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      (∀ u x, ‖e.iteratedDeriv u f x‖ ≤ B u) → ∀ x,
        ‖e.iteratedDeriv w f x‖ ^ 12 ≤
          K * ∫ y, ‖f y‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  obtain ⟨C, hC, hC'⟩ := exists_abs_integral_inner_iteratedDeriv_le e w
  obtain ⟨J, hJ, hJ'⟩ := exists_jetNorm_iteratedDeriv_le e B w.length w
  obtain ⟨S, hS, hS'⟩ := exists_norm_pow_six_le e
  set L := ∑ a, |B (a :: w)|
  refine ⟨(S * ((J ^ 2) ^ 2 + L ^ 4) * (C * J)) ^ 2, sq_nonneg _, fun f hf hB x => ?_⟩
  set g := e.iteratedDeriv w f
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := e.contMDiff_iteratedDeriv w hf
  have h6 := hS' g L hg (fun a y => (hB (a :: w) y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |B (a :: w)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)))) x
  rw [← meanNorm_sq e.isFrame hg.continuous] at h6
  rw [← meanNorm_sq e.isFrame hf.continuous]
  set G := meanNorm e.toFun g
  set F := meanNorm e.toFun f
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hGJ : G ≤ J := (meanNorm_le_jetNorm _ _).trans (hJ' f hf hB)
  have hGF : G ^ 2 ≤ C * F * J := by
    refine le_trans ?_ ((hC' f g hf hg).trans
      (mul_le_mul_of_nonneg_left (hJ' f hf hB) (mul_nonneg hC hF)))
    rw [meanNorm_sq e.isFrame hg.continuous]
    refine (le_of_eq (integral_congr_ae (.of_forall fun y => ?_))).trans (le_abs_self _)
    exact (real_inner_self_eq_norm_sq _).symm
  have h6' : ‖g x‖ ^ 6 ≤ S * ((J ^ 2) ^ 2 + L ^ 4) * (C * J) * F := by
    refine h6.trans ?_
    have hL4 : 0 ≤ L ^ 4 := by positivity
    have hG2 : (G ^ 2) ^ 2 ≤ (J ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ENNReal.toReal_nonneg hGJ 2) 2
    calc S * ((G ^ 2) ^ 3 + L ^ 4 * G ^ 2) = S * ((G ^ 2) ^ 2 + L ^ 4) * G ^ 2 := by ring
      _ ≤ S * ((J ^ 2) ^ 2 + L ^ 4) * (C * F * J) := by gcongr
      _ = _ := by ring
  calc ‖g x‖ ^ 12 = (‖g x‖ ^ 6) ^ 2 := by ring
    _ ≤ (S * ((J ^ 2) ^ 2 + L ^ 4) * (C * J) * F) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h6' 2
    _ = _ := by ring

/-- Where the square mean of the velocity decays, so does the supremum of each of its derivatives
along the frame, given bounds of all of them. -/
theorem exists_sup_jet_decay_of_mean (e : OrientedFrame o) (B : List (Fin 3) → ℝ)
    (w : List (Fin 3)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      (∀ u x, ‖e.iteratedDeriv u f x‖ ≤ B u) → ∀ E : ℝ, 0 ≤ E →
        (∫ y, ‖f y‖ ^ 2 ∂Manifold.frameVolume e.toFun) ≤ H * E ^ 24 →
          ∀ x, ‖e.iteratedDeriv w f x‖ ≤ (Q * E) ^ 2 := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_iteratedDeriv_pow_le e B w
  refine ⟨K * H + 1, by positivity, fun f hf hB E hE hmean x => ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (sq_nonneg _) (by norm_num : 12 ≠ 0)).1
    (((hK' f hf hB x).trans (mul_le_mul_of_nonneg_left hmean hK)).trans ?_)
  rw [← pow_mul, mul_pow (K * H + 1), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hE _)
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_left (mul_nonneg hK hH)) (by norm_num))

/-- **A derivative of the velocity from its square mean nearby**: where that decays, so does every
derivative, given bounds of all of them over a unit interval. -/
theorem exists_norm_iteratedDeriv_velocity_le (e : OrientedFrame o) (B : ℕ → List (Fin 3) → ℝ)
    (j : ℕ) (w : List (Fin 3)) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → ∀ t E : ℝ, 0 < E → E ≤ K →
      (∀ s ∈ Icc t (t + 1), ∀ k u i x,
        ‖e.iteratedDeriv u (formVelocity^[k + 1] A s i) x‖ ≤ B k u) →
      (∀ s ∈ Icc t (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ H * E ^ 24) →
        ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C * E := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_sup_jet_decay_of_mean e (B 0) w hH
  obtain ⟨T, hT, hT'⟩ := exists_norm_iteratedDeriv_time_le ℍ[ℝ] j
  refine ⟨T * (1 + |B (2 * j) w|) * Q * (1 + Q * K), by positivity,
    fun A hA t E hE hEK hB hmean i x => ?_⟩
  have hv := isSmoothPath_formVelocity hA
  set g := fun s => e.iteratedDeriv w (formVelocity A s i) x
  have hgj : ∀ k, _root_.iteratedDeriv k g =
      fun s => e.iteratedDeriv w (formVelocity^[k + 1] A s i) x :=
    fun k => iteratedDeriv_iteratedDeriv_velocity e hv w i x k
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hη : ∀ s ∈ Icc t (t + 1), ‖g s‖ ≤ (Q * E) ^ 2 := fun s hs => by
    have hc : ∀ k, Continuous (formVelocity A s k) := fun k =>
      (contMDiff_slice (hv k) s).continuous
    refine hQ' _ (contMDiff_slice (hv i) s) (fun u y => hB s hs 0 u i y) E hE.le
      (le_trans (integral_mono (((hc i).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_inner_forms e hc hc) fun y => ?_)
        (hmean s hs)) x
    rw [← real_inner_self_eq_norm_sq]
    exact Finset.single_le_sum (f := fun k => ⟪formVelocity A s k y, formVelocity A s k y⟫)
      (fun _ _ => real_inner_self_nonneg) (Finset.mem_univ i)
  have hmain := hT' g t (Q * E) |B (2 * j) w|
    (contDiff_time (contMDiff_iteratedDeriv_family e (hv i) w) x) (by positivity) hη
    fun s hs => by
      rw [hgj]
      exact (hB s hs _ _ i x).trans (le_abs_self _)
  rw [hgj] at hmain
  refine hmain.trans ?_
  calc T * (1 + |B (2 * j) w|) * (Q * E) * (1 + Q * E)
      = T * (1 + |B (2 * j) w|) * Q * E * (1 + Q * E) := by ring
    _ ≤ T * (1 + |B (2 * j) w|) * Q * E * (1 + Q * K) := by gcongr
    _ = _ := by ring

variable {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- **Decay of all derivatives near a connection with a gap.**  On an interval on which a solution
of the flow equation stays near the connection with small speed and with given bounds of all
derivatives of the velocity, each of these falls exponentially from the ends, at a rate that
does not depend on the derivative and with a constant that does not depend on the solution. -/
theorem exists_jet_decay_near {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ δ > 0, ∀ (B : ℕ → List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
        ∀ a b, (∀ q ∈ Ioo a b, formVelocity A q = vectorField P π (A q)) →
          (∀ q ∈ Icc a b, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          (∀ q ∈ Icc a b, ∀ k u i x,
            ‖e.iteratedDeriv u (formVelocity^[k + 1] A q i) x‖ ≤ B k u) →
            ∀ t ∈ Icc a b, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
              C * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - t))) := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_near hγ hC₀ hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨R, hR, r / 24, by positivity, fun B j w => ?_⟩
  set H := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  have hH : 0 ≤ H := by positivity
  set q := Real.exp (r / 24)
  obtain ⟨C, hC, hC'⟩ := exists_norm_iteratedDeriv_velocity_le e B j w
    (H := 2 * H) (K := q * 2) (by positivity) (by positivity)
  refine ⟨max (C * q) (|B j w| * q),
    le_max_of_le_right (by positivity), fun A hA hA' a b hflow hnear hB t ht i x => ?_⟩
  set E := fun s => Real.exp (-(r / 24) * (s - a)) + Real.exp (-(r / 24) * (b - s)) with hEdef
  have hEt : 0 < E t := add_pos (Real.exp_pos _) (Real.exp_pos _)
  change _ ≤ _ * E t
  rcases le_total b (t + 1) with h1 | h1
  · -- near the right end the bound of the derivative suffices
    refine ((hB t ht j w i x).trans (le_abs_self _)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hEt.le))
    rw [mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) (le_trans ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le))
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hend : ∀ p ∈ Icc a b, l2Inner e (formVelocity A p) (formVelocity A p) ≤ H := fun p hp =>
    (le_abs_self _).trans (abs_l2Inner_le hR.le (fun i x => (hnear p hp i x).2)
      fun i x => (hnear p hp i x).2)
  have hE2 : E t ≤ 2 := by
    have hle : ∀ s : ℝ, 0 ≤ s → Real.exp (-(r / 24) * s) ≤ 1 := fun s hs =>
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
    linarith [hle _ (sub_nonneg.2 ht.1), hle _ (sub_nonneg.2 ht.2)]
  refine (hC' A hA t (q * E t) (by positivity)
    (mul_le_mul_of_nonneg_left hE2 (Real.exp_pos _).le)
    (fun s hs => hB s ⟨ht.1.trans hs.1, hs.2.trans h1⟩) (fun s hs => ?_) i x).trans ?_
  · have hs' : s ∈ Icc a b := ⟨ht.1.trans hs.1, hs.2.trans h1⟩
    have hab : a ≤ b := hs'.1.trans hs'.2
    have hle : ∀ u p : ℝ, u ≤ p + 1 →
        Real.exp (-(r / 24) * p) ≤ q * Real.exp (-(r / 24) * u) := fun u p hup => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hEs : E s ≤ q * E t := by
      simp only [hEdef, mul_add]
      exact add_le_add (hle _ _ (by linarith [hs.1])) (hle _ _ (by linarith [hs.2]))
    calc l2Inner e (formVelocity A s) (formVelocity A s)
        ≤ H * Real.exp (-r * (s - a)) + H * Real.exp (-r * (b - s)) :=
          (hdec A hA hA' a b hflow hnear s hs').trans (add_le_add
            (mul_le_mul_of_nonneg_right (hend a ⟨le_rfl, hab⟩) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right (hend b ⟨hab, le_rfl⟩) (Real.exp_pos _).le))
      _ ≤ H * E s ^ 24 + H * E s ^ 24 := by
          rw [exp_neg_eq_pow, exp_neg_eq_pow r (b - s)]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hH) (mul_le_mul_of_nonneg_left ?_ hH)
          · exact pow_le_pow_left₀ (Real.exp_pos _).le
              (le_add_of_nonneg_right (Real.exp_pos _).le) _
          · exact pow_le_pow_left₀ (Real.exp_pos _).le
              (le_add_of_nonneg_left (Real.exp_pos _).le) _
      _ = 2 * H * E s ^ 24 := by ring
      _ ≤ 2 * H * (q * E t) ^ 24 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_pos (Real.exp_pos _) (Real.exp_pos _)).le hEs _) (by positivity)
  · rw [← mul_assoc C q (E t)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hEt.le

/-- **Decay of all derivatives at an end near a connection with a gap.** -/
theorem exists_jet_decay_atTop_near {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ δ > 0, ∀ (B : ℕ → List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
        ∀ a, (∀ q ∈ Ioi a, formVelocity A q = vectorField P π (A q)) →
          (∀ q ∈ Ici a, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          (∀ q ∈ Ici a, ∀ k u i x,
            ‖e.iteratedDeriv u (formVelocity^[k + 1] A q i) x‖ ≤ B k u) →
            ∀ t ∈ Ici a, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
              C * Real.exp (-δ * (t - a)) := by
  obtain ⟨R, hR, δ, hδ, hdec⟩ := exists_jet_decay_near hγ hC₀ hgap
  refine ⟨R, hR, δ, hδ, fun B j w => ?_⟩
  obtain ⟨C, hC, hC'⟩ := hdec B j w
  refine ⟨C, hC, fun A hA hA' a hflow hnear hB t ht i x => ?_⟩
  have hlim : Tendsto (fun b => C * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - t)))) atTop
      (𝓝 (C * Real.exp (-δ * (t - a)))) := by
    simpa [sub_eq_add_neg] using (((Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right
      atTop (-t) tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_add
        (Real.exp (-δ * (t - a)))).const_mul C)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop t] with b hb
  exact hC' A hA hA' a b (fun q hq => hflow q hq.1) (fun q hq => hnear q hq.1)
    (fun q hq => hB q hq.1) t ⟨ht, hb⟩ i x

/-- The same at the end at minus infinity. -/
theorem exists_jet_decay_atBot_near {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∃ δ > 0, ∀ (B : ℕ → List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
        ∀ b, (∀ q ∈ Iio b, formVelocity A q = vectorField P π (A q)) →
          (∀ q ∈ Iic b, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          (∀ q ∈ Iic b, ∀ k u i x,
            ‖e.iteratedDeriv u (formVelocity^[k + 1] A q i) x‖ ≤ B k u) →
            ∀ t ∈ Iic b, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
              C * Real.exp (-δ * (b - t)) := by
  obtain ⟨R, hR, δ, hδ, hdec⟩ := exists_jet_decay_near hγ hC₀ hgap
  refine ⟨R, hR, δ, hδ, fun B j w => ?_⟩
  obtain ⟨C, hC, hC'⟩ := hdec B j w
  refine ⟨C, hC, fun A hA hA' b hflow hnear hB t ht i x => ?_⟩
  have hlim : Tendsto (fun a => C * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - t)))) atBot
      (𝓝 (C * Real.exp (-δ * (b - t)))) := by
    have h : Tendsto (fun a => -δ * (t - a)) atBot atBot := by
      simpa [neg_mul, mul_sub, sub_eq_add_neg, add_comm, mul_add] using
        tendsto_atBot_add_const_right atBot (-(δ * t)) (tendsto_id.const_mul_atBot hδ)
    simpa using (((Real.tendsto_exp_atBot.comp h).add_const
      (Real.exp (-δ * (b - t)))).const_mul C)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot t] with a ha
  exact hC' A hA hA' a b (fun q hq => hflow q hq.2) (fun q hq => hnear q hq.2)
    (fun q hq => hB q hq.2) t ⟨ha, ht⟩ i x

end FarTopology.InstantonClosed
