/-
Derivatives of a form along the fields of two frames of a closed manifold bound each other.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedOperators
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces

/-!
# Derivatives in another frame

On a closed manifold the derivatives up to a given order along one frame of a form multiplied by
a smooth field of matrices are bounded, point by point, by those of the form along another frame.
So the `C^m` and Sobolev sizes and the exponential smallness of paths pass to another frame.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedDeriv_matForm_le`: the pointwise bound.
* `FarTopology.InstantonClosed.exists_sobolevNorm_matForm_le`: the Sobolev norms.
* `FarTopology.InstantonClosed.isExpSmall_turnPair`: exponential smallness.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- Iterated derivatives along a frame are additive on sums of smooth functions. -/
theorem iteratedDeriv_sum (e : OrientedFrame o) {κ : Type*} [Fintype κ] {f : κ → M → ℍ[ℝ]}
    (hf : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f k)) (w : List (Fin 3)) (x : M) :
    e.iteratedDeriv w (fun y => ∑ k, f k y) x = ∑ k, e.iteratedDeriv w (f k) x :=
  Manifold.foldr_frameDeriv_sum e.isFrame Finset.univ (fun k _ => hf k) w x

variable [CompactSpace M]

/-- The derivatives along a word of one frame of `c • f` are bounded by those of `f` of at most
that order along another frame. -/
theorem exists_norm_iteratedDeriv_smul_word_le (e e' : OrientedFrame o) (w : List (Fin 3)) :
    ∀ c : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c → ∃ K, 0 ≤ K ∧
      ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ (x : M) (R : ℝ),
        (∀ v : List (Fin 3), v.length ≤ w.length → ‖e.iteratedDeriv v f x‖ ≤ R) →
          ‖e'.iteratedDeriv w (fun y => c y • f y) x‖ ≤ K * R := by
  induction w using List.reverseRecOn with
  | nil =>
    intro c hc
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨|K|, abs_nonneg _, fun f _ x R hR => ?_⟩
    show ‖c x • f x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ((hK x (mem_univ x)).trans (le_abs_self K)) (hR [] le_rfl) (norm_nonneg _)
      (abs_nonneg _)
  | append_singleton w a ih =>
    intro c hc
    have hea := Manifold.contMDiff_totalSpace_of_isLocalFrameOn e'.isFrame a
    obtain ⟨K₀, hK₀, hK₀'⟩ := ih _ (Manifold.contMDiff_frameDeriv hea hc)
    choose K hK hK' using fun b => ih (fun y => c y * e.transition e' y a b)
      (hc.mul (contMDiff_transition e e' a b))
    refine ⟨K₀ + ∑ b, K b, add_nonneg hK₀ (Finset.sum_nonneg fun b _ => hK b),
      fun f hf x R hR => ?_⟩
    have hd : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (e.deriv b f) := fun b => e.contMDiff_deriv b hf
    let F : Option (Fin 3) → M → ℍ[ℝ] := fun o => o.elim
      (fun y => Manifold.frameDeriv e'.toFun a c y • f y)
      fun b y => (c y * e.transition e' y a b) • e.deriv b f y
    have hF : ∀ o, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (F o) := by
      rintro (_ | b)
      · exact (Manifold.contMDiff_frameDeriv hea hc).smul hf
      · exact (hc.mul (contMDiff_transition e e' a b)).smul (hd b)
    have hderiv : e'.deriv a (fun y => c y • f y) = fun y => ∑ o, F o y := by
      funext y
      show Manifold.frameDeriv e'.toFun a (fun y => c y • f y) y = _
      rw [Manifold.frameDeriv_fun_smul e'.toFun a (f := f) ((hc y).mdifferentiableAt (by simp))
        ((hf y).mdifferentiableAt (by simp)), Fintype.sum_option, add_comm]
      congr 1
      show c y • e'.deriv a f y = _
      rw [deriv_eq_sum_transition e e', Finset.smul_sum]
      simp only [F, Option.elim, smul_smul]
    rw [OrientedFrame.iteratedDeriv, List.foldr_append]
    show ‖e'.iteratedDeriv w (e'.deriv a fun y => c y • f y) x‖ ≤ _
    rw [hderiv, iteratedDeriv_sum e' hF, Fintype.sum_option, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => ?_)))
    · exact hK₀' f hf x R fun v hv => hR v (by simp; omega)
    · refine hK' b _ (hd b) x R fun v hv => ?_
      have := hR (v ++ [b]) (by simp; omega)
      rwa [OrientedFrame.iteratedDeriv, List.foldr_append] at this

/-- The derivatives up to the order `m` along one frame of `c • f` are bounded by those of `f`
along another. -/
theorem exists_norm_iteratedDeriv_smul_le (e e' : OrientedFrame o) {c : M → ℝ}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ (x : M) (R : ℝ),
      (∀ v : List (Fin 3), v.length ≤ m → ‖e.iteratedDeriv v f x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ m → ‖e'.iteratedDeriv w (fun y => c y • f y) x‖ ≤ K * R := by
  choose K hK hK' using fun w : Σ j : Fin (m + 1), Fin (j : ℕ) → Fin 3 =>
    exists_norm_iteratedDeriv_smul_word_le e e' (List.ofFn w.2) c hc
  refine ⟨∑ w, K w, Finset.sum_nonneg fun w _ => hK w, fun f hf x R hR w hw => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR [] (Nat.zero_le m))
  have h := hK' ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩ f hf x R fun v hv =>
    hR v (hv.trans (by simpa using hw))
  rw [List.ofFn_get] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun w _ => hK w)
    (Finset.mem_univ (⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩ :
      Σ j : Fin (m + 1), Fin (j : ℕ) → Fin 3))) hR0)

/-- **The derivatives of `T b` along one frame are bounded by those of `b` along another.** -/
theorem exists_norm_iteratedDeriv_matForm_le (e e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
    (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ b : Form M, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k)) → ∀ (x : M) (R : ℝ),
      (∀ v : List (Fin 3), v.length ≤ m → ∀ k, ‖e.iteratedDeriv v (b k) x‖ ≤ R) →
        ∀ w : List (Fin 3), w.length ≤ m → ∀ a,
          ‖e'.iteratedDeriv w (matForm T b a) x‖ ≤ K * R := by
  choose K hK hK' using fun p : Fin 3 × Fin 3 =>
    exists_norm_iteratedDeriv_smul_le e e' (hT p.1 p.2) m
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK p, fun b hb x R hR w hw a => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR [] (Nat.zero_le m) 0)
  show ‖e'.iteratedDeriv w (fun y => ∑ k, T y a k • b k y) x‖ ≤ _
  rw [iteratedDeriv_sum e' (f := fun k y => T y a k • b k y) (fun k => (hT a k).smul (hb k))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ =>
    hK' (a, k) (b k) (hb k) x R (fun v hv => hR v hv k) w hw).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR0
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i => ∑ k, K (i, k))
    (fun i _ => Finset.sum_nonneg fun k _ => hK _) (Finset.mem_univ a)

/-- The `C^m` sizes of `T b` in one frame and of `b` in another. -/
theorem exists_hasCBound_matForm (e e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
    (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ b : Form M, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k)) → ∀ R : ℝ,
      HasCBound e m R b → HasCBound e' m (K * R) (matForm T b) := by
  obtain ⟨K, hK, h⟩ := exists_norm_iteratedDeriv_matForm_le e e' hT m
  exact ⟨K, hK, fun b hb R hR w hw a x => h b hb x R (fun v hv k => hR v hv k x) w hw a⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- The Sobolev norms of `T b` in one frame are bounded by those of `b` in another, by a constant
that does not depend on the exponent. -/
theorem exists_sobolevNorm_matForm_le (e e' : OrientedFrame o)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b)
    (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (b : Form M), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k)) → ∀ p : ℝ, 1 ≤ p →
      sobolevNorm e' m p (matForm T b) ≤ K * sobolevNorm e m p b := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_iteratedDeriv_matForm_le e e' hT m
  have hρ : Continuous (Manifold.frameRatio e.isFrame e'.toFun) :=
    (Manifold.contMDiff_frameRatio e.isFrame e'.isFrame).continuous
  obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ _a : Fin 3, 1 :=
    ⟨_, rfl⟩
  refine ⟨max (|U| * N) 1 * K, mul_nonneg (le_max_of_le_right zero_le_one) hK, fun b hb p hp => ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let S : M → ℝ := fun x => ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
    ‖e.iteratedDeriv (List.ofFn w) (b a) x‖ ^ p
  let S' : M → ℝ := fun x => ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
    ‖e'.iteratedDeriv (List.ofFn w) (matForm T b a) x‖ ^ p
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hS'0 : ∀ x, 0 ≤ S' x := fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hle : ∀ x, S' x ≤ (N : ℝ) * K ^ p * S x := by
    intro x
    have hR : ∀ v : List (Fin 3), v.length ≤ m → ∀ k,
        ‖e.iteratedDeriv v (b k) x‖ ≤ S x ^ (1 / p) := by
      intro v hv k
      rw [one_div, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (hS0 x) hp0]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => ∑ w : Fin j → Fin 3, ∑ a, ‖e.iteratedDeriv (List.ofFn w) (b a) x‖ ^ p)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_range.2 (Nat.lt_succ_of_le hv)))
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun w : Fin v.length → Fin 3 => ∑ a, ‖e.iteratedDeriv (List.ofFn w) (b a) x‖ ^ p)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.mem_univ v.get))
      simp only [List.ofFn_get]
      exact Finset.single_le_sum (f := fun a => ‖e.iteratedDeriv v (b a) x‖ ^ p)
        (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ k)
    have hterm : ∀ j ∈ Finset.range (m + 1), ∀ (w : Fin j → Fin 3) (a : Fin 3),
        ‖e'.iteratedDeriv (List.ofFn w) (matForm T b a) x‖ ^ p ≤ K ^ p * S x := by
      intro j hj w a
      refine (Real.rpow_le_rpow (norm_nonneg _) (hKb b hb x _ hR (List.ofFn w)
        (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)) a) hp0.le).trans_eq ?_
      rw [Real.mul_rpow hK (Real.rpow_nonneg (hS0 x) _), ← Real.rpow_mul (hS0 x), one_div,
        inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
      Finset.sum_le_sum fun a _ => hterm j hj w a).trans_eq ?_
    rw [hN, mul_assoc]
    simp [Finset.sum_mul, mul_assoc]
  have hcont : Continuous S := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun w _ =>
    continuous_finsetSum _ fun a _ => ((Manifold.contMDiff_foldr_frameDeriv e.isFrame (hb a)
      (List.ofFn w)).continuous.norm).rpow_const fun _ => Or.inr hp0.le
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  have hint : Integrable S (Manifold.frameVolume e.toFun) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : ∫ x, S' x ∂Manifold.frameVolume e'.toFun ≤
      |U| * N * K ^ p * ∫ x, S x ∂Manifold.frameVolume e.toFun := by
    rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      smul_nonneg (by simp [Manifold.frameRatio]) (hS'0 x)) (hint.const_mul _) (Filter.Eventually.of_forall fun x =>
        ?_)
    refine (mul_le_mul ((le_abs_self _).trans ((hU x (mem_univ x)).trans (le_abs_self U)))
      (hle x) (hS'0 x) (abs_nonneg U)).trans_eq ?_
    ring
  simp only [sobolevNorm]
  refine (Real.rpow_le_rpow (z := 1 / p) (integral_nonneg hS'0) hI (by positivity)).trans ?_
  have hc : 0 ≤ |U| * (N : ℝ) := by positivity
  rw [Real.mul_rpow (mul_nonneg hc (Real.rpow_nonneg hK _)) (integral_nonneg hS0),
    Real.mul_rpow hc (Real.rpow_nonneg hK _), ← Real.rpow_mul hK, mul_one_div,
    div_self hp0.ne', Real.rpow_one]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK)
    (Real.rpow_nonneg (integral_nonneg hS0) _)
  calc (|U| * N) ^ (1 / p) ≤ max (|U| * N) 1 ^ (1 / p) :=
        Real.rpow_le_rpow hc (le_max_left _ _) (by positivity)
    _ ≤ max (|U| * N) 1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
        (by rw [div_le_one hp0]; exact hp)
    _ = max (|U| * N) 1 := Real.rpow_one _

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Time derivatives commute with a field of matrices on smooth paths. -/
theorem timeDeriv_iterate_turnPair (T : M → Matrix (Fin 3) (Fin 3) ℝ) {u : PairPath M}
    (hu : IsSmoothPairPath u) (j : ℕ) :
    timeDeriv^[j] (fun t => turnPair T (u t)) = fun t => turnPair T (timeDeriv^[j] u t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t
    refine Prod.ext rfl (funext fun a => funext fun x => ?_)
    have hd : ∀ k, DifferentiableAt ℝ (fun s => (timeDeriv^[j] u s).2 k x) t := fun k =>
      (contDiff_time ((isSmoothPairPath_iterate_timeDeriv hu j).2 k) x).differentiable (by simp) t
    show deriv (fun s => ∑ k, T x a k • (timeDeriv^[j] u s).2 k x) t =
      ∑ k, T x a k • deriv (fun s => (timeDeriv^[j] u s).2 k x) t
    rw [deriv_fun_sum (A := fun k s => T x a k • (timeDeriv^[j] u s).2 k x)
      fun k _ => (hd k).fun_const_smul _]
    exact Finset.sum_congr rfl fun k _ => deriv_fun_const_smul _ (hd k)

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Bounds by a weight pass to another frame.** -/
theorem exists_bound_turnPair {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) {u : PairPath M}
    (hu : IsSmoothPairPath u) {S : Set ℝ} {φ : ℝ → ℝ} (hφ : ∀ t ∈ S, 0 ≤ φ t) (j : ℕ)
    (w : List (Fin 3))
    (h : ∀ v : List (Fin 3), ∃ C : ℝ, ∀ t ∈ S, ∀ x,
      ‖e.iteratedDeriv v (timeDeriv^[j] u t).1 x‖ ≤ C * φ t ∧
        ∀ a, ‖e.iteratedDeriv v ((timeDeriv^[j] u t).2 a) x‖ ≤ C * φ t) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ x,
      ‖e'.iteratedDeriv w (timeDeriv^[j] (fun t => turnPair T (u t)) t).1 x‖ ≤ C * φ t ∧
        ∀ a, ‖e'.iteratedDeriv w ((timeDeriv^[j] (fun t => turnPair T (u t)) t).2 a) x‖ ≤
          C * φ t := by
  obtain ⟨K, -, hKb⟩ := exists_norm_iteratedDeriv_matForm_le e e' hT w.length
  obtain ⟨K₁, -, hK₁⟩ := exists_norm_iteratedDeriv_smul_le e e'
    (contMDiff_const (c := (1 : ℝ))) w.length
  choose C hC using fun v : Σ i : Fin (w.length + 1), Fin (i : ℕ) → Fin 3 => h (List.ofFn v.2)
  refine ⟨(|K| + |K₁|) * ∑ v, |C v|, fun t ht x => ?_⟩
  rw [timeDeriv_iterate_turnPair T hu j]
  have hsm := isSmoothPairPath_iterate_timeDeriv hu j
  set R := (∑ v, |C v|) * φ t with hR
  have hR0 : 0 ≤ R := mul_nonneg (Finset.sum_nonneg fun v _ => abs_nonneg _) (hφ t ht)
  have hb : ∀ v : List (Fin 3), v.length ≤ w.length →
      ‖e.iteratedDeriv v (timeDeriv^[j] u t).1 x‖ ≤ R ∧
        ∀ k, ‖e.iteratedDeriv v ((timeDeriv^[j] u t).2 k) x‖ ≤ R := by
    intro v hv
    have h1 := hC ⟨⟨v.length, Nat.lt_succ_of_le hv⟩, v.get⟩ t ht x
    simp only [List.ofFn_get] at h1
    have hle : C ⟨⟨v.length, Nat.lt_succ_of_le hv⟩, v.get⟩ * φ t ≤ R :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun v => |C v|) (fun v _ => abs_nonneg _) (Finset.mem_univ _))) (hφ t ht)
    exact ⟨h1.1.trans hle, fun k => (h1.2 k).trans hle⟩
  have hfin : ∀ r : ℝ, |r| ≤ |K| + |K₁| →
      r * R ≤ (|K| + |K₁|) * (∑ v, |C v|) * φ t := fun r hr => by
    rw [mul_assoc, ← hR]
    exact mul_le_mul_of_nonneg_right ((le_abs_self r).trans hr) hR0
  refine ⟨?_, fun a => ?_⟩
  · refine le_trans ?_ (hfin K₁ (le_add_of_nonneg_left (abs_nonneg _)))
    simpa [turnPair] using hK₁ _ (contMDiff_slice hsm.1 t) x R (fun v hv => (hb v hv).1) w le_rfl
  · exact (hKb _ (fun k => contMDiff_slice (hsm.2 k) t) x R (fun v hv => (hb v hv).2) w le_rfl
      a).trans (hfin K (le_add_of_nonneg_right (abs_nonneg _)))

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Exponential smallness passes to another frame.** -/
theorem isExpSmall_turnPair {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) {u : PairPath M}
    (hu : IsSmoothPairPath u) {S : Set ℝ} (h : IsExpSmall e S u) :
    IsExpSmall e' S fun t => turnPair T (u t) := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun j w => exists_bound_turnPair hT hu (fun _ _ => (Real.exp_pos _).le) j w (h j)⟩

end FarTopology.InstantonClosed
