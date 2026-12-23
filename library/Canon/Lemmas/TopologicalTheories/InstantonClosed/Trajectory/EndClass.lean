/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Energy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay

/-!
# The end of a path whose velocity decays

When all derivatives of the velocity of a path of connections decay exponentially on a half line,
those along the frame of the connections converge pointwise at that rate and stay bounded, so by
compactness in every order the limit is a smooth connection, approached exponentially with all
derivatives.  For a solution of the flow equation the limit is critical.

A solution with small energy density that is once near a critical point with a gap, in some
gauge, stays near it: where it is near, the velocity falls exponentially from the two ends of the
interval, so it moves little.  So a solution with bounded functional and with all derivatives
bounded near each time in some gauge has ends, as soon as connections with almost vanishing
vector field subconverge up to gauge.

## Main results

* `FarTopology.InstantonClosed.exists_end_atTop_of_decay`, `exists_end_atBot_of_decay`: the limit
  at an end.
* `FarTopology.InstantonClosed.exists_end_atTop`, `exists_end_atBot`: the ends of a solution.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives along a word of the zero function vanish. -/
theorem iteratedDeriv_zero_apply (e : OrientedFrame o) (w : List (Fin 3)) :
    e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    show e.deriv a (e.iteratedDeriv v 0) = 0
    rw [ih]
    funext x
    simp [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
    rfl

/-- A path exponentially close to a connection tends to it with all derivatives along the frame at
every point. -/
theorem tendsto_iteratedDeriv_of_isExpSmall {e : OrientedFrame o} {B : ℝ → Form M} {η : Form M}
    (hB : ∀ t i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B t i)) (hη : IsConnection η) {S : Set ℝ}
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : ∀ᶠ m in l, s m ∈ S)
    (habs : Tendsto (fun m => |s m|) l atTop)
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), B t - η)) (w : List (Fin 3)) (i : Fin 3) (x : M) :
    Tendsto (fun m => e.iteratedDeriv w (B (s m) i) x) l (𝓝 (e.iteratedDeriv w (η i) x)) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨D, hD⟩ := h 0 w
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun m => norm_nonneg _) (hs.mono fun m hm => ?_) (by
      simpa using (Real.tendsto_exp_atBot.comp
        (habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul D))
  rw [← iteratedDeriv_sub_apply e w (hB _ i) (hη i).1]
  simpa using (hD (s m) hm x).2 i

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The time derivatives of the difference to a connection are the velocities. -/
theorem timeDeriv_iterate_sub (A : ℝ → Form M) (β : Form M) (j : ℕ) :
    timeDeriv^[j + 1] (fun t => ((0 : M → ℍ[ℝ]), A t - β)) =
      fun t => ((0 : M → ℍ[ℝ]), formVelocity^[j + 1] A t) := by
  induction j with
  | zero =>
    funext t
    exact Prod.ext (funext fun _ => deriv_const _ _)
      (funext fun a => funext fun x => deriv_sub_const (β a x))
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    refine Prod.ext (funext fun _ => deriv_const _ _) ?_
    simp only [Function.iterate_succ_apply']
    rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {e : OrientedFrame o}

omit [CompactSpace M] in
/-- The jets of a derivative along a word are among those of the function. -/
theorem jetNorm_iteratedDeriv_le_add (w : List (Fin 3)) (m : ℕ) (f : M → ℍ[ℝ]) :
    jetNorm e.toFun m (e.iteratedDeriv w f) ≤ jetNorm e.toFun (m + w.length) f := by
  induction w generalizing m with
  | nil => exact le_rfl
  | cons a v ih =>
    refine le_trans (jetNorm_frameDeriv_le m _ a) ((ih (m + 1)).trans_eq ?_)
    rw [List.length_cons, add_right_comm, add_assoc]

variable [T2Space M] [ConnectedSpace M]

/-- **The limit of a path with converging derivatives.**  If on a set of times that reaches
infinity all derivatives along the frame converge at an exponential rate, and all derivatives of
the velocity decay at that rate, the path approaches a smooth connection exponentially with all
derivatives. -/
theorem exists_isExpSmall_of_limits {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ S) (habs : Tendsto (fun n => |s n|) atTop atTop) {C : List (Fin 3) → ℝ}
    (hlim : ∀ w i x, ∃ l, ∀ t ∈ S,
      ‖e.iteratedDeriv w (A t i) x - l‖ ≤ C w * Real.exp (-δ * |t|))
    (hvel : ∀ j w, ∃ D, ∀ t ∈ S, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ D * Real.exp (-δ * |t|)) :
    ∃ β : Form M, IsConnection β ∧ IsExpSmall e S (fun t => ((0 : M → ℍ[ℝ]), A t - β)) ∧
      ∀ w i x, Tendsto (fun n => e.iteratedDeriv w (A (s n) i) x) atTop
        (𝓝 (e.iteratedDeriv w (β i) x)) := by
  choose l hl using hlim
  have hsm : ∀ t i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A t i) := fun t i => contMDiff_slice (hA i) t
  -- the pointwise limit along the sequence
  have hl' : ∀ w i x,
      Tendsto (fun n => e.iteratedDeriv w (A (s n) i) x) atTop (𝓝 (l w i x)) := fun w i x =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hl w i x _ (hs n)) (by
        simpa using (Real.tendsto_exp_atBot.comp
          (habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C w)))
  -- bounds of all derivatives
  have hexp : ∀ t : ℝ, Real.exp (-δ * |t|) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg t))
  have hbd : ∀ i w, ∃ B, ∀ n x, ‖e.iteratedDeriv w (A (s n) i) x‖ ≤ B := fun i w => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (e.contMDiff_iteratedDeriv w (hsm (s 0) i)).continuous.continuousOn
    refine ⟨B + 2 * |C w|, fun n x => ?_⟩
    have h1 : ∀ m, ‖e.iteratedDeriv w (A (s m) i) x - l w i x‖ ≤ |C w| := fun m =>
      (hl w i x _ (hs m)).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hexp _)))
    have h2 := norm_le_norm_add_norm_sub' (e.iteratedDeriv w (A (s n) i) x) (l w i x)
    have h3 := norm_le_norm_add_norm_sub' (l w i x) (e.iteratedDeriv w (A (s 0) i) x)
    rw [norm_sub_rev (l w i x)] at h3
    linarith [h1 n, h1 0, hB x trivial]
  choose B hB using hbd
  have hjet : ∀ i k, ∃ R, ∀ n, jetNorm e.toFun k (A (s n) i) ≤ R := fun i k => by
    obtain ⟨K, -, hK⟩ := exists_jetNorm_iteratedDeriv_le e (B i) k []
    exact ⟨K, fun n => hK _ (hsm _ i) fun w x => hB i w n x⟩
  choose φ F hφ hF hconv using fun i =>
    exists_subseq_tendsto_jetNorm e.isFrame (fun n => hsm (s n) i) (hjet i)
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  have hkey : ∀ w i x, e.iteratedDeriv w (F i) x = l w i x := fun w i x => by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (g := fun n => K * jetNorm e.toFun (2 + w.length) (A (s (φ i n)) i - F i))
      (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (hconv i _).const_mul K)))
      ((hl' w i x).comp (hφ i).tendsto_atTop)
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A (s (φ i n)) i - F i) := (hsm _ i).sub (hF i)
    rw [Function.comp_apply, ← iteratedDeriv_sub_apply e w (hsm _ i) (hF i)]
    exact (hK _ (e.contMDiff_iteratedDeriv w hd) x).trans
      (mul_le_mul_of_nonneg_left (jetNorm_iteratedDeriv_le_add w 2 _) hK0)
  refine ⟨F, fun i => ⟨hF i, fun x => ?_⟩, ⟨δ, hδ, fun j w => ?_⟩,
    fun w i x => hkey w i x ▸ hl' w i x⟩
  · have h := ((Quaternion.continuous_re.tendsto _).comp (hl' [] i x)).congr
      fun n => (hA' (s n) i).2 x
    rw [show F i x = l [] i x from hkey [] i x]
    exact tendsto_nhds_unique h tendsto_const_nhds
  cases j with
  | zero =>
    refine ⟨max (C w) 0, fun t ht x => ⟨?_, fun a => ?_⟩⟩
    · rw [Function.iterate_zero_apply, iteratedDeriv_zero_apply]
      simpa using mul_nonneg (le_max_right (C w) 0) (Real.exp_pos (-δ * |t|)).le
    · show ‖e.iteratedDeriv w (A t a - F a) x‖ ≤ _
      rw [iteratedDeriv_sub_apply e w (hsm t a) (hF a), hkey]
      exact (hl w a x t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  | succ j =>
    obtain ⟨D, hD⟩ := hvel j w
    refine ⟨max D 0, fun t ht x => ?_⟩
    rw [timeDeriv_iterate_sub]
    refine ⟨?_, fun a => (hD t ht a x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
    rw [iteratedDeriv_zero_apply]
    simpa using mul_nonneg (le_max_right D 0) (Real.exp_pos (-δ * |t|)).le

variable {P : PerturbationFamily e} {π : P.Element}

omit [T2Space M] [ConnectedSpace M] in
/-- The vector field converges at each point along connections that converge uniformly and, with
their derivatives along the frame, at each point. -/
theorem tendsto_vectorField {X : ℕ → Form M} (hX : ∀ n, IsConnection (X n)) {β : Form M}
    (hβ : IsConnection β) (x : M)
    (hd : ∀ i j, Tendsto (fun n => e.deriv i (X n j) x) atTop (𝓝 (e.deriv i (β j) x)))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖X n i x - β i x‖ ≤ ε) (a : Fin 3) :
    Tendsto (fun n => vectorField P π (X n) a x) atTop (𝓝 (vectorField P π β a x)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_taylor_le P
  obtain ⟨K', hK'0, hK'⟩ := norm_gradientDeriv_le P π
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have h0 : ∀ j, Tendsto (fun n => X n j x) atTop (𝓝 (β j x)) := fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (hn j x).trans_lt (half_lt_self hε))
  have hgrad : Tendsto (fun n => P.gradient π (X n) a x) atTop (𝓝 (P.gradient π β a x)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set η := min 1 (ε / (2 * (K * P.norm π + K' + 1))) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    filter_upwards [hunif η hη0] with n hn'
    obtain ⟨b, hb, hbe⟩ : ∃ b, IsConnection b ∧ X n = β + b :=
      ⟨X n + (-1 : ℝ) • β, (hX _).add (hβ.smul _), by module⟩
    have hbη : ∀ i y, ‖b i y‖ ≤ η := fun i y => by simpa [hbe] using hn' i y
    have h1 := hK π β b η hβ hb hη0 hbη a x
    have h2 := hK' β b η hβ hb hη0.le hbη a x
    rw [dist_eq_norm, hbe]
    refine lt_of_le_of_lt ((norm_le_norm_add_norm_sub' _ (P.gradientDeriv π β b a x)).trans
      (add_le_add h2 h1)) ?_
    have h3 : η * η ≤ η := mul_le_of_le_one_left hη0.le (min_le_left _ _)
    have h4 : η * (2 * (K * P.norm π + K' + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hK0 hn)]
  refine Tendsto.add ?_ hgrad
  simp only [starCurvature, Ring.lie_def]
  exact (((hd _ _).sub (hd _ _)).sub (tendsto_finsetSum _ fun k _ => (h0 k).const_smul _)).add
    (((h0 _).mul (h0 _)).sub ((h0 _).mul (h0 _)))

omit [T2Space M] [ConnectedSpace M] in
/-- The limit of a solution of the flow equation whose velocity dies out is critical. -/
theorem mem_criticalSet_of_tendsto {A : ℝ → Form M} (hA' : ∀ t, IsConnection (A t)) {β : Form M}
    (hβ : IsConnection β) {s : ℕ → ℝ}
    (hflow : ∀ n, formVelocity A (s n) = vectorField P π (A (s n)))
    (hA : ∀ w i x, Tendsto (fun n => e.iteratedDeriv w (A (s n) i) x) atTop
      (𝓝 (e.iteratedDeriv w (β i) x)))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖A (s n) i x - β i x‖ ≤ ε)
    (hv : ∀ i x, Tendsto (fun n => formVelocity A (s n) i x) atTop (𝓝 0)) :
    β ∈ criticalSet P π := by
  refine ⟨hβ, funext fun a => funext fun x => ?_⟩
  exact tendsto_nhds_unique (tendsto_vectorField (fun n => hA' (s n)) hβ x
    (fun i j => hA [i] j x) hunif a) ((hv a x).congr fun n => by rw [hflow n])

/-- **The end at plus infinity** of a solution whose velocity decays exponentially with all
derivatives. -/
theorem exists_end_atTop_of_decay {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {a δ : ℝ} (hδ : 0 < δ)
    (hflow : ∀ t ≥ a, formVelocity A t = vectorField P π (A t))
    (hdec : ∀ j w, ∃ C, ∀ t ≥ a, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C * Real.exp (-δ * (t - a))) :
    ∃ β ∈ criticalSet P π, IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), A t - β)) := by
  choose C hC using hdec
  set T := max a 0 with hT
  have hexp : ∀ j w, ∀ t ≥ T, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
      C j w * Real.exp (δ * a) * Real.exp (-δ * t) := fun j w t ht i x =>
    (hC j w t ((le_max_left a 0).trans ht) i x).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; ring_nf)
  have habs : ∀ t ≥ T, |t| = t := fun t ht => abs_of_nonneg ((le_max_right a 0).trans ht)
  have hs : ∀ n : ℕ, T + n ∈ Ici T := fun n =>
    mem_Ici.2 (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hatTop : Tendsto (fun n : ℕ => T + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hl : ∀ w i x, ∃ l, ∀ t ∈ Ici T, ‖e.iteratedDeriv w (A t i) x - l‖ ≤
      C 0 w * Real.exp (δ * a) / δ * Real.exp (-δ * |t|) := fun w i x => by
    obtain ⟨l, -, hl⟩ := DecayInequality.exists_limit_of_deriv_exp_bound
      (c := fun t => e.iteratedDeriv w (A t i) x)
      (c' := fun t => e.iteratedDeriv w (formVelocity A t i) x) (T := T) hδ
      (fun t _ => (hasDerivAt_iteratedDeriv_family e (hA i) w t x).hasDerivWithinAt)
      (fun t _ => (hasDerivAt_iteratedDeriv_family e (hA i) w t x).continuousAt.continuousWithinAt)
      fun t ht => hexp 0 w t ht i x
    exact ⟨l, fun t ht => (hl t ht).trans_eq (by rw [habs t ht])⟩
  obtain ⟨β, hβ, hsmall, hlim⟩ := exists_isExpSmall_of_limits (e := e) hA hA' (S := Ici T) hδ hs
    (tendsto_abs_atTop_atTop.comp hatTop) hl
    fun j w => ⟨_, fun t ht i x => (hexp j w t ht i x).trans_eq (by rw [habs t ht])⟩
  refine ⟨β, mem_criticalSet_of_tendsto hA' hβ
    (fun n => hflow _ ((le_max_left a 0).trans (hs n))) hlim (fun ε hε => ?_) fun i x => ?_, ?_⟩
  · obtain ⟨δ', hδ', hb⟩ := hsmall
    obtain ⟨D, hD⟩ := hb 0 []
    have h := (Real.tendsto_exp_atBot.comp ((tendsto_abs_atTop_atTop.comp
      hatTop).const_mul_atTop_of_neg (neg_neg_of_pos hδ'))).const_mul D
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds hε)] with n hn i x
    exact ((hD _ (hs n) x).2 i).trans hn
  · refine squeeze_zero_norm (fun n => (hexp 0 [] _ (hs n) i x)) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (hatTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C 0 [] * Real.exp (δ * a))
  · have h := isExpSmall_translate (S' := Ici (0 : ℝ)) (isSmoothPairPath_sub hA hβ)
      (isCompact_Icc (a := 0) (b := T)) (c := 0) (fun t ht => ?_) hsmall
    · simpa only [add_zero] using h
    rw [add_zero]
    rcases le_total T t with h' | h'
    exacts [Or.inl h', Or.inr ⟨ht, h'⟩]

/-- **The end at minus infinity** of a solution whose velocity decays exponentially with all
derivatives. -/
theorem exists_end_atBot_of_decay {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {b δ : ℝ} (hδ : 0 < δ)
    (hflow : ∀ t ≤ b, formVelocity A t = vectorField P π (A t))
    (hdec : ∀ j w, ∃ C, ∀ t ≤ b, ∀ i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C * Real.exp (-δ * (b - t))) :
    ∃ α ∈ criticalSet P π, IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A t - α)) := by
  choose C hC using hdec
  set T := max (-b) 0 with hT
  have hexp : ∀ j w, ∀ t ≥ T, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A (-t) i) x‖ ≤
      C j w * Real.exp (-(δ * b)) * Real.exp (-δ * t) := fun j w t ht i x =>
    (hC j w (-t) (neg_le.1 ((le_max_left (-b) 0).trans ht)) i x).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; ring_nf)
  have habs : ∀ t ∈ Iic (-T), |t| = -t := fun t ht =>
    abs_of_nonpos (le_trans ht (neg_nonpos.2 (le_max_right _ 0)))
  have hs : ∀ n : ℕ, -(T + n) ∈ Iic (-T) := fun n =>
    mem_Iic.2 (neg_le_neg (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have hatTop : Tendsto (fun n : ℕ => T + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hatBot := tendsto_abs_atBot_atTop.comp (tendsto_neg_atTop_atBot.comp hatTop)
  have hl : ∀ w i x, ∃ l, ∀ t ∈ Iic (-T), ‖e.iteratedDeriv w (A t i) x - l‖ ≤
      C 0 w * Real.exp (-(δ * b)) / δ * Real.exp (-δ * |t|) := fun w i x => by
    obtain ⟨l, -, hl⟩ := DecayInequality.exists_limit_of_deriv_exp_bound
      (c := fun t => e.iteratedDeriv w (A (-t) i) x)
      (c' := fun t => -e.iteratedDeriv w (formVelocity A (-t) i) x) (T := T) hδ
      (fun t _ => HasDerivAt.hasDerivWithinAt (((hasDerivAt_iteratedDeriv_family e (hA i) w (-t)
        x).scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul ℝ _)))
      (((contDiff_time (contMDiff_iteratedDeriv_family e (hA i) w) x).continuous.comp
        continuous_neg).continuousOn)
      fun t ht => by rw [norm_neg]; exact hexp 0 w t ht i x
    refine ⟨l, fun t ht => ?_⟩
    have h := hl (-t) (le_neg.1 ht)
    rw [neg_neg] at h
    rwa [habs t ht]
  obtain ⟨α, hα, hsmall, hlim⟩ := exists_isExpSmall_of_limits (e := e) hA hA' (S := Iic (-T)) hδ hs
    hatBot hl fun j w => ⟨_, fun t ht i x => by
      have h := hexp j w (-t) (le_neg.1 ht) i x
      rw [neg_neg] at h
      rwa [habs t ht]⟩
  refine ⟨α, mem_criticalSet_of_tendsto hA' hα
    (fun n => hflow _ (neg_le.1 ((le_max_left (-b) 0).trans (le_add_of_nonneg_right
      (Nat.cast_nonneg n))))) hlim (fun ε hε => ?_) fun i x => ?_, ?_⟩
  · obtain ⟨δ', hδ', hb⟩ := hsmall
    obtain ⟨D, hD⟩ := hb 0 []
    have h := (Real.tendsto_exp_atBot.comp
      (hatBot.const_mul_atTop_of_neg (neg_neg_of_pos hδ'))).const_mul D
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds hε)] with n hn i x
    exact ((hD _ (hs n) x).2 i).trans hn
  · refine squeeze_zero_norm (fun n => hexp 0 [] (T + n)
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) i x) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (hatTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C 0 [] * Real.exp (-(δ * b)))
  · have h := isExpSmall_translate (S' := Iic (0 : ℝ)) (isSmoothPairPath_sub hA hα)
      (isCompact_Icc (a := -T) (b := 0)) (c := 0) (fun t ht => ?_) hsmall
    · simpa only [add_zero] using h
    rw [add_zero]
    rcases le_total t (-T) with h' | h'
    exacts [Or.inl h', Or.inr ⟨h', ht⟩]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A curve whose speed falls exponentially from both ends of an interval moves little. -/
theorem norm_sub_le_of_decay {f f' : ℝ → ℍ[ℝ]} {c d k η : ℝ} (hk : 0 < k) (hη : 0 ≤ η)
    (hf : ∀ t ∈ Icc c d, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc c d, ‖f' t‖ ^ 12 ≤
      η ^ 12 * (Real.exp (-k * (t - c)) ^ 12 + Real.exp (-k * (d - t)) ^ 12))
    {p q : ℝ} (hp : p ∈ Icc c d) (hq : q ∈ Icc c d) : ‖f q - f p‖ ≤ 2 * η / k := by
  wlog hpq : p ≤ q generalizing p q
  · rw [norm_sub_rev]
    exact this hq hp (le_of_not_ge hpq)
  have hsub : Icc p q ⊆ Icc c d := Icc_subset_Icc hp.1 hq.2
  have hb' : ∀ t ∈ Icc c d,
      ‖f' t‖ ≤ η * (Real.exp (-k * (t - c)) + Real.exp (-k * (d - t))) := fun t ht => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 12 ≠ 0)).1 ?_
    rw [mul_pow]
    exact (hb t ht).trans (mul_le_mul_of_nonneg_left
      (pow_add_pow_le (Real.exp_pos _).le (Real.exp_pos _).le (by norm_num)) (by positivity))
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f p)
    (f' := f') (a := p) (b := q)
    (B := fun t => η / k * ((Real.exp (-k * (p - c)) - Real.exp (-k * (t - c))) +
      (Real.exp (-k * (d - t)) - Real.exp (-k * (d - p)))))
    (B' := fun t => η * (Real.exp (-k * (t - c)) + Real.exp (-k * (d - t))))
    (fun t ht => ((hf t (hsub ht)).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hf t (hsub (Ico_subset_Icc_self ht))).sub_const _).hasDerivWithinAt)
    (by simp) (fun t => ?_) (fun t ht => hb' t (hsub (Ico_subset_Icc_self ht)))
    (right_mem_Icc.2 hpq)
  · refine h.trans ?_
    have h1 : Real.exp (-k * (p - c)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hp.1])
    have h2 : Real.exp (-k * (d - q)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hq.2])
    calc _ ≤ η / k * 2 := mul_le_mul_of_nonneg_left (by
          linarith [Real.exp_pos (-k * (q - c)), Real.exp_pos (-k * (d - p))]) (by positivity)
      _ = _ := by ring
  · have e1 : HasDerivAt (fun t => Real.exp (-k * (t - c))) (Real.exp (-k * (t - c)) * -k) t := by
      simpa using (((hasDerivAt_id t).sub_const c).const_mul (-k)).exp
    have e2 : HasDerivAt (fun t => Real.exp (-k * (d - t))) (Real.exp (-k * (d - t)) * k) t := by
      simpa using (((hasDerivAt_id t).const_sub d).const_mul (-k)).exp
    refine (((e1.const_sub _).add (e2.sub_const _)).const_mul (η / k)).congr_deriv ?_
    field_simp

omit [T2Space M] in
variable (e) in
/-- **The supremum of the velocity from the square mean**, given a bound of the values and of the
covariant derivatives along the frame: none of the three changes with the gauge. -/
theorem exists_norm_pow_twelve_le (L : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ A b : Form M, IsConnection A → IsConnection b → (∀ i x, ‖b i x‖ ≤ L) →
      (∀ i j x, ‖covDeriv e A (b i) j x‖ ≤ L) → ∀ i x, ‖b i x‖ ^ 12 ≤ K * l2Inner e b b := by
  obtain ⟨S, hS, hS'⟩ := exists_norm_pow_six_le e
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set H := 3 * L * L * (Manifold.frameVolume e.toFun).real univ
  refine ⟨S * ((L ^ 2) ^ 3 * H ^ 2 + (2 * (L * L)) ^ 4 * L ^ 2),
    mul_nonneg hS (by positivity), fun A b hA hb hL hD i x => ?_⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL i x)
  set f := b i
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f := (hb i).1
  set g : M → ℝ := fun y => ⟪f y, f y⟫
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    (contDiff_inner (𝕜 := ℝ) (n := ∞)).contMDiff.comp (hf.prodMk_space hf)
  let ι : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ι (g y) := ι.contMDiff.comp hg
  have hι : ∀ r, ‖ι r‖ = |r| := fun r => by simp [ι, norm_smul]
  have hud : ∀ a y, ‖e.deriv a (fun y => ι (g y)) y‖ ≤ 2 * (L * L) := fun a y => by
    show ‖Manifold.frameDeriv e.toFun a (fun y => ι (g y)) y‖ ≤ _
    rw [Manifold.frameDeriv_clm_apply e.toFun a ι (hg.mdifferentiableAt (by simp)), hι,
      frameDeriv_inner e a ((hA a).2 y) (hf.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)), two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hL0) <;>
      first | exact hL i y | exact hD i a y
  have h6 := hS' _ (2 * (L * L)) hu hud x
  simp only [hι, g, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖_‖)] at h6
  have hc : ∀ k, Continuous (b k) := fun k => (hb k).1.continuous
  set h := l2Inner e b b
  have hle : ∫ y, (‖f y‖ ^ 2) ^ 2 ∂Manifold.frameVolume e.toFun ≤ L ^ 2 * h := by
    rw [show h = ∫ y, ∑ k, ⟪b k y, b k y⟫ ∂Manifold.frameVolume e.toFun from rfl,
      ← integral_const_mul]
    refine integral_mono (((hc i).norm.pow 2).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_inner_forms e hc hc).const_mul _)
      fun y => ?_
    rw [sq (‖f y‖ ^ 2)]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hL i y) 2) ?_ (sq_nonneg _) (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq]
    exact Finset.single_le_sum (f := fun k => ⟪b k y, b k y⟫)
      (fun _ _ => real_inner_self_nonneg) (Finset.mem_univ i)
  set J := ∫ y, (‖f y‖ ^ 2) ^ 2 ∂Manifold.frameVolume e.toFun
  have hJ : 0 ≤ J := integral_nonneg fun y => sq_nonneg _
  have hh : h ≤ H := (le_abs_self _).trans (abs_l2Inner_le hL0 hL hL)
  have h0 : 0 ≤ h := l2Inner_self_nonneg _
  calc ‖f x‖ ^ 12 = (‖f x‖ ^ 2) ^ 6 := by ring
    _ ≤ S * (J ^ 3 + (2 * (L * L)) ^ 4 * J) := h6
    _ ≤ S * ((L ^ 2 * h) ^ 3 + (2 * (L * L)) ^ 4 * (L ^ 2 * h)) := by gcongr
    _ = S * ((L ^ 2) ^ 3 * h ^ 2 + (2 * (L * L)) ^ 4 * L ^ 2) * h := by ring
    _ ≤ _ := by gcongr

omit [ConnectedSpace M] in
/-- A solution that goes through an interval near a connection whose Hessian has a gap with small
energy density moves less than a given radius there. -/
theorem exists_radius_moves_little {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (K : ℝ) :
    ∃ R > 0, ∀ θ > 0, ∃ ε > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ c d, (∀ q ∈ Icc c d, formVelocity A q = vectorField P π (A q)) →
        (∀ t ∈ Icc c d, ∀ i x, ‖A t i x - γ i x‖ ≤ R ∧ ‖formVelocity A t i x‖ ≤ R) →
        (∀ t ∈ Icc c d, ∀ i x, ‖formVelocity A t i x‖ ^ 12 ≤
          K * l2Inner e (formVelocity A t) (formVelocity A t)) →
        (∀ t ∈ Icc c d, l2Inner e (formVelocity A t) (formVelocity A t) ≤ ε) →
          ∀ p ∈ Icc c d, ∀ q ∈ Icc c d, ∀ i x, ‖A q i x - A p i x‖ ≤ θ := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_near hγ hC₀ hgap
  refine ⟨R, hR, fun θ hθ => ?_⟩
  set k := r / 12 with hk
  have hk0 : 0 < k := by positivity
  set η := θ * k / 2 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η ^ 12 / (|K| + 1), by positivity,
    fun A hA hA' c d hflow hnear hsup hsmall p hp q hq i x => ?_⟩
  have hcd : c ≤ d := hp.1.trans hp.2
  refine (norm_sub_le_of_decay hk0 hη0.le (fun t _ => hasDerivAt_formVelocity hA t i x)
    (fun t ht => ?_) hp hq).trans_eq (by rw [hη]; field_simp)
  refine (hsup t ht i x).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
    (l2Inner_self_nonneg _)).trans ?_)
  have hexp : ∀ s, Real.exp (-r * s) = Real.exp (-k * s) ^ 12 := fun s => by
    rw [← Real.exp_nat_mul, hk]
    ring_nf
  calc |K| * l2Inner e (formVelocity A t) (formVelocity A t)
      ≤ |K| * (η ^ 12 / (|K| + 1) * Real.exp (-r * (t - c)) +
          η ^ 12 / (|K| + 1) * Real.exp (-r * (d - t))) :=
        mul_le_mul_of_nonneg_left
          ((hdec A hA hA' c d (fun q hq => hflow q (Ioo_subset_Icc_self hq)) hnear t ht).trans
            (add_le_add
          (mul_le_mul_of_nonneg_right (hsmall c ⟨le_rfl, hcd⟩) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right (hsmall d ⟨hcd, le_rfl⟩) (Real.exp_pos _).le)))
          (abs_nonneg _)
    _ = |K| / (|K| + 1) * (η ^ 12 *
          (Real.exp (-k * (t - c)) ^ 12 + Real.exp (-k * (d - t)) ^ 12)) := by
        rw [← hexp, ← hexp]
        ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
        ((div_le_one (by positivity)).2 (lt_add_one _).le)

omit [T2Space M] [ConnectedSpace M] in
/-- An exponential limit in a gauge gives one of the solution itself. -/
theorem exists_end_of_gauge {A : ℝ → Form M} (hA : IsSmoothPath A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {S : Set ℝ} {β : Form M} (hβ : β ∈ criticalSet P π)
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), gaugeTransform e g (A t) - β)) :
    ∃ β' ∈ criticalSet P π, IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - β') := by
  have hsg := star_mem_gaugeGroup hg
  refine ⟨gaugeTransform e (fun x => star (g x)) β,
    ⟨isConnection_gaugeTransform e hsg hβ.1, funext fun i => funext fun x => norm_eq_zero.1 ?_⟩, ?_⟩
  · rw [norm_vectorField_gaugeTransform P π hβ.1 hsg, hβ.2]
    exact norm_zero
  · have hm := isExpSmall_mul e (isSmoothPairPath_sub (isSmoothPath_gaugeTransform (e := e) hA hg).1
      hβ.1) hg.1 hsg.1 h
    refine (funext fun t => Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) :
      (fun t => ((0 : M → ℍ[ℝ]), A t - gaugeTransform e (fun x => star (g x)) β)) = _) ▸ hm
    · simp
    · conv_lhs => rw [← gaugeTransform_star_gaugeTransform (e := e) hg (A t)]
      simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, inv_eq_star_of_mem_gaugeGroup hsg,
        mul_sub, sub_mul]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A path moves at most the bound of its speed times the time. -/
theorem norm_sub_le_of_speed {A : ℝ → Form M} (hA : IsSmoothPath A) {p q R : ℝ} (hpq : p ≤ q)
    {i : Fin 3} {x : M} (hR : ∀ t ∈ Icc p q, ‖formVelocity A t i x‖ ≤ R) :
    ‖A q i x - A p i x‖ ≤ R * (q - p) := by
  have h := (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_formVelocity hA t i x).hasDerivWithinAt) hR
    (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hpq)] at h

/-- **The end at plus infinity of a solution.**  If the functional is bounded below on a half line
and near each of its times all derivatives are bounded in some gauge, if where the vector field
almost vanishes the solution subconverges up to gauge to critical points and their Hessians have
gaps, then the solution converges exponentially with all derivatives to a critical point. -/
theorem exists_end_atTop {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    {a m : ℝ} (hflow : ∀ t ≥ a, formVelocity A t = vectorField P π (A t))
    {Bj : ℕ → List (Fin 3) → ℝ} (hjets : ∀ t ≥ a, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ Bj k u)
    (hm : ∀ t ≥ a, m ≤ perturbedChernSimons P π (A t))
    (hcompact : ∀ s : ℕ → ℝ, (∀ n, a ≤ s n) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A (s n)) i x‖ ≤ ε) →
        ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ γ ∈ criticalSet P π,
          ∀ ε > 0, ∃ᶠ n in atTop, ∀ i x, ‖gaugeTransform e (g n) (A (s n)) i x - γ i x‖ ≤ ε)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ β ∈ criticalSet P π, IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), A t - β)) := by
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) Bj
  have hb : ∀ t ≥ a, (∀ i x, ‖formVelocity A t i x‖ ≤ L) ∧
      (∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L) ∧
        ∀ i j x, ‖covDeriv e (A t) (formVelocity A t i) j x‖ ≤ L := fun t ht => by
    obtain ⟨h, hh, hB⟩ := hjets t ht
    exact hL A hA h hh t (hB t ⟨le_rfl, (lt_add_one t).le⟩)
  have hv := fun t ht => (hb t ht).1
  have hv' := fun t ht => (hb t ht).2.1
  have hD := fun t ht => (hb t ht).2.2
  obtain ⟨K, hK0, hK⟩ := exists_norm_pow_twelve_le e L
  have hsup : ∀ t ≥ a, ∀ i x, ‖formVelocity A t i x‖ ^ 12 ≤
      K * l2Inner e (formVelocity A t) (formVelocity A t) := fun t ht =>
    hK (A t) _ (hA' t) (isConnection_formVelocity hA hA' t) (hv t ht) (hD t ht)
  have hlim := tendsto_energy_atTop hA hA' hflow hv hv' hm
  have hsmall : ∀ ε > 0, ∀ᶠ t in atTop, ∀ i x, ‖formVelocity A t i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_ge_atTop a,
      hlim.eventually (ge_mem_nhds (show 0 < ε ^ 12 / (K + 1) by positivity))] with t ht hh i x
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 12 ≠ 0)).1
      ((hsup t ht i x).trans ((mul_le_mul_of_nonneg_left hh hK0).trans ?_))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hε 12]
  obtain ⟨g, hg, γ, hγ, hfreq⟩ := hcompact (fun n : ℕ => a + n)
    (fun n => le_add_of_nonneg_right n.cast_nonneg) fun ε hε => by
    filter_upwards [(tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop).eventually
      (hsmall ε hε)] with n hn i x
    rw [← hflow _ (le_add_of_nonneg_right n.cast_nonneg)]
    exact hn i x
  obtain ⟨C₀, hC₀, hgap⟩ := hgap γ hγ
  obtain ⟨R₁, hR₁, hmove⟩ := exists_radius_moves_little (P := P) hγ.1 hC₀ hgap K
  obtain ⟨R₂, hR₂, δ, hδ, hdec⟩ := exists_velocity_decay_atTop hγ.1 hC₀ hgap
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  obtain ⟨ε, hε, hmove⟩ := hmove (R / 4) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hlim.eventually (ge_mem_nhds hε)).and (hsmall R hR))
  obtain ⟨n, hn, hTn⟩ := ((hfreq (R / 4) (by positivity)).and_eventually
    ((tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop T))).exists
  set q₀ := a + n
  have haq : a ≤ q₀ := le_add_of_nonneg_right (Nat.cast_nonneg n)
  set B := fun t => gaugeTransform e (g n) (A t)
  have hB : IsSmoothPath B := (isSmoothPath_gaugeTransform hA (hg n)).1
  have hB' : ∀ t, IsConnection (B t) := fun t => isConnection_gaugeTransform e (hg n) (hA' t)
  have hBflow := fun t (ht : a ≤ t) => formVelocity_gaugeTransform hA hA' (hg n) (hflow t ht)
  have hBv : ∀ t i x, ‖formVelocity B t i x‖ = ‖formVelocity A t i x‖ := fun t i x => by
    rw [(isSmoothPath_gaugeTransform hA (hg n)).2, norm_star_mul_mul (hg n)]
  have hspeed : ∀ t ≥ q₀, ∀ i x, ‖formVelocity B t i x‖ ≤ R := fun t ht i x =>
    (hBv t i x).trans_le ((hT t (hTn.trans ht)).2 i x)
  -- the solution stays near the critical point
  have hstay : ∀ (m : ℕ), ∀ q ∈ Icc q₀ (q₀ + m / 2), ∀ i x, ‖B q i x - γ i x‖ ≤ R / 2 := by
    intro m
    induction m with
    | zero =>
      intro q hq i x
      obtain rfl : q = q₀ := le_antisymm (by simpa using hq.2) hq.1
      exact (hn i x).trans (by linarith)
    | succ m ih =>
      intro q hq i x
      have hnear : ∀ t ∈ Icc q₀ (q₀ + ((m + 1 : ℕ) : ℝ) / 2), ∀ i x, ‖B t i x - γ i x‖ ≤ R := by
        intro t ht i x
        rcases le_total t (q₀ + m / 2) with h | h
        · exact (ih t ⟨ht.1, h⟩ i x).trans (by linarith)
        have hm0 : q₀ ≤ q₀ + m / 2 := le_add_of_nonneg_right (by positivity)
        have h1 := norm_sub_le_of_speed hB h (i := i) (x := x)
          fun s hs => hspeed s (hm0.trans hs.1) i x
        have h2 := ih (q₀ + m / 2) ⟨hm0, le_rfl⟩ i x
        have h3 := norm_sub_le_norm_sub_add_norm_sub (B t i x) (B (q₀ + m / 2) i x) (γ i x)
        have h4 : R * (t - (q₀ + m / 2)) ≤ R / 2 := by
          have := ht.2
          push_cast at this
          nlinarith
        linarith
      have h := hmove B hB hB' q₀ _ (fun t ht => (hBflow t (haq.trans ht.1)).1) (fun t ht i x =>
          ⟨(hnear t ht i x).trans (min_le_left _ _),
            (hspeed t ht.1 i x).trans (min_le_left _ _)⟩)
        (fun t ht i x => by
          rw [hBv, (hBflow t (haq.trans ht.1)).2]
          exact hsup t (haq.trans ht.1) i x)
        (fun t ht => (hBflow t (haq.trans ht.1)).2.trans_le (hT t (hTn.trans ht.1)).1) q₀
        ⟨le_rfl, hq.1.trans hq.2⟩ q hq i x
      linarith [norm_sub_le_norm_sub_add_norm_sub (B q i x) (B q₀ i x) (γ i x), hn i x]
  have hall : ∀ q ≥ q₀, ∀ i x, ‖B q i x - γ i x‖ ≤ R := fun q hq i x =>
    (hstay ⌈2 * (q - q₀)⌉₊ q ⟨hq, by linarith [Nat.le_ceil (2 * (q - q₀))]⟩ i x).trans (by linarith)
  obtain ⟨β, hβ, hβsmall⟩ := exists_end_atTop_of_decay hB hB' hδ (a := q₀)
    (fun t ht => (hBflow t (haq.trans ht)).1) (hdec A hA hA' (g n) (hg n) q₀
      (fun q hq => hflow q (haq.trans hq)) (fun q hq i x =>
      ⟨(hall q hq i x).trans (min_le_right _ _),
        ((hT q (hTn.trans hq)).2 i x).trans (min_le_right _ _)⟩)
      _ fun t ht => hjets t (haq.trans ht))
  exact exists_end_of_gauge hA (hg n) hβ hβsmall

/-- **The end at minus infinity of a solution**, under the same hypotheses. -/
theorem exists_end_atBot {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    {b m : ℝ} (hflow : ∀ t ≤ b, formVelocity A t = vectorField P π (A t))
    {Bj : ℕ → List (Fin 3) → ℝ} (hjets : ∀ t ≤ b, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1),
      ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ Bj k u)
    (hm : ∀ t ≤ b, perturbedChernSimons P π (A t) ≤ m)
    (hcompact : ∀ s : ℕ → ℝ, (∀ n, s n ≤ b) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A (s n)) i x‖ ≤ ε) →
        ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ γ ∈ criticalSet P π,
          ∀ ε > 0, ∃ᶠ n in atTop, ∀ i x, ‖gaugeTransform e (g n) (A (s n)) i x - γ i x‖ ≤ ε)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ α ∈ criticalSet P π, IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A t - α)) := by
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) Bj
  have hb' : ∀ t ≤ b, (∀ i x, ‖formVelocity A t i x‖ ≤ L) ∧
      (∀ i x, ‖formVelocity (formVelocity A) t i x‖ ≤ L) ∧
        ∀ i j x, ‖covDeriv e (A t) (formVelocity A t i) j x‖ ≤ L := fun t ht => by
    obtain ⟨h, hh, hB⟩ := hjets t ht
    exact hL A hA h hh t (hB t ⟨le_rfl, (lt_add_one t).le⟩)
  have hv := fun t ht => (hb' t ht).1
  have hv' := fun t ht => (hb' t ht).2.1
  have hD := fun t ht => (hb' t ht).2.2
  obtain ⟨K, hK0, hK⟩ := exists_norm_pow_twelve_le e L
  have hsup : ∀ t ≤ b, ∀ i x, ‖formVelocity A t i x‖ ^ 12 ≤
      K * l2Inner e (formVelocity A t) (formVelocity A t) := fun t ht =>
    hK (A t) _ (hA' t) (isConnection_formVelocity hA hA' t) (hv t ht) (hD t ht)
  have hlim := tendsto_energy_atBot hA hA' hflow hv hv' hm
  have hsmall : ∀ ε > 0, ∀ᶠ t in atBot, ∀ i x, ‖formVelocity A t i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_le_atBot b,
      hlim.eventually (ge_mem_nhds (show 0 < ε ^ 12 / (K + 1) by positivity))] with t ht hh i x
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 12 ≠ 0)).1
      ((hsup t ht i x).trans ((mul_le_mul_of_nonneg_left hh hK0).trans ?_))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hε 12]
  have htend : Tendsto (fun n : ℕ => b - n) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop b
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨g, hg, γ, hγ, hfreq⟩ := hcompact (fun n : ℕ => b - n)
    (fun n => sub_le_self b n.cast_nonneg) fun ε hε => by
    filter_upwards [htend.eventually (hsmall ε hε)] with n hn i x
    rw [← hflow _ (sub_le_self b n.cast_nonneg)]
    exact hn i x
  obtain ⟨C₀, hC₀, hgap⟩ := hgap γ hγ
  obtain ⟨R₁, hR₁, hmove⟩ := exists_radius_moves_little (P := P) hγ.1 hC₀ hgap K
  obtain ⟨R₂, hR₂, δ, hδ, hdec⟩ := exists_velocity_decay_atBot hγ.1 hC₀ hgap
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  obtain ⟨ε, hε, hmove⟩ := hmove (R / 4) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((hlim.eventually (ge_mem_nhds hε)).and (hsmall R hR))
  obtain ⟨n, hn, hTn⟩ := ((hfreq (R / 4) (by positivity)).and_eventually
    (htend.eventually (eventually_le_atBot T))).exists
  set q₀ := b - n
  have hqb : q₀ ≤ b := sub_le_self _ (Nat.cast_nonneg n)
  set B := fun t => gaugeTransform e (g n) (A t)
  have hB : IsSmoothPath B := (isSmoothPath_gaugeTransform hA (hg n)).1
  have hB' : ∀ t, IsConnection (B t) := fun t => isConnection_gaugeTransform e (hg n) (hA' t)
  have hBflow := fun t (ht : t ≤ b) => formVelocity_gaugeTransform hA hA' (hg n) (hflow t ht)
  have hBv : ∀ t i x, ‖formVelocity B t i x‖ = ‖formVelocity A t i x‖ := fun t i x => by
    rw [(isSmoothPath_gaugeTransform hA (hg n)).2, norm_star_mul_mul (hg n)]
  have hspeed : ∀ t ≤ q₀, ∀ i x, ‖formVelocity B t i x‖ ≤ R := fun t ht i x =>
    (hBv t i x).trans_le ((hT t (ht.trans hTn)).2 i x)
  have hstay : ∀ (m : ℕ), ∀ q ∈ Icc (q₀ - m / 2) q₀, ∀ i x, ‖B q i x - γ i x‖ ≤ R / 2 := by
    intro m
    induction m with
    | zero =>
      intro q hq i x
      obtain rfl : q = q₀ := le_antisymm hq.2 (by simpa using hq.1)
      exact (hn i x).trans (by linarith)
    | succ m ih =>
      intro q hq i x
      have hnear : ∀ t ∈ Icc (q₀ - ((m + 1 : ℕ) : ℝ) / 2) q₀, ∀ i x, ‖B t i x - γ i x‖ ≤ R := by
        intro t ht i x
        rcases le_total (q₀ - m / 2) t with h | h
        · exact (ih t ⟨h, ht.2⟩ i x).trans (by linarith)
        have hm0 : q₀ - m / 2 ≤ q₀ := sub_le_self _ (by positivity)
        have h1 := norm_sub_le_of_speed hB h (i := i) (x := x)
          fun s hs => hspeed s (hs.2.trans hm0) i x
        have h2 := ih (q₀ - m / 2) ⟨le_rfl, hm0⟩ i x
        have h3 := norm_sub_le_norm_sub_add_norm_sub (B t i x) (B (q₀ - m / 2) i x) (γ i x)
        rw [norm_sub_rev (B t i x) (B (q₀ - m / 2) i x)] at h3
        have h4 : R * (q₀ - m / 2 - t) ≤ R / 2 := by
          have := ht.1
          push_cast at this
          nlinarith
        linarith
      have h := hmove B hB hB' _ q₀ (fun t ht => (hBflow t (ht.2.trans hqb)).1) (fun t ht i x =>
          ⟨(hnear t ht i x).trans (min_le_left _ _),
            (hspeed t ht.2 i x).trans (min_le_left _ _)⟩)
        (fun t ht i x => by
          rw [hBv, (hBflow t (ht.2.trans hqb)).2]
          exact hsup t (ht.2.trans hqb) i x)
        (fun t ht => (hBflow t (ht.2.trans hqb)).2.trans_le (hT t (ht.2.trans hTn)).1) q₀
        ⟨hq.1.trans hq.2, le_rfl⟩ q hq i x
      linarith [norm_sub_le_norm_sub_add_norm_sub (B q i x) (B q₀ i x) (γ i x), hn i x]
  have hall : ∀ q ≤ q₀, ∀ i x, ‖B q i x - γ i x‖ ≤ R := fun q hq i x =>
    (hstay ⌈2 * (q₀ - q)⌉₊ q ⟨by linarith [Nat.le_ceil (2 * (q₀ - q))], hq⟩ i x).trans (by linarith)
  obtain ⟨α, hα, hαsmall⟩ := exists_end_atBot_of_decay hB hB' hδ (b := q₀ - 1)
    (fun t ht => (hBflow t ((le_trans ht (sub_le_self q₀ zero_le_one)).trans hqb)).1)
    (hdec A hA hA' (g n) (hg n) q₀ (fun q hq => hflow q (le_trans hq hqb)) (fun q hq i x =>
      ⟨(hall q hq i x).trans (min_le_right _ _),
        ((hT q (le_trans hq hTn)).2 i x).trans (min_le_right _ _)⟩)
      _ fun t ht => hjets t ((le_trans ht (sub_le_self q₀ zero_le_one)).trans hqb))
  exact exists_end_of_gauge hA (hg n) hα hαsmall

end FarTopology.InstantonClosed
