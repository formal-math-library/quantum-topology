/-
Normal coordinates of the zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Normal coordinates exist

Let `σ` be a section of the line bundle `v σ = σ n` with uniformly transverse zeros, which are a
holomorphic curve on a part of `ℝ × Y`. A positive multiple of `σ`, with a correction near the
zeros, is a normal coordinate of the curve there, up to terms of third order.

## Main results

* `SeibergWitten.VortexSurface.IsTransverseSection.exists_isNormalZero`: the multiple and its
  correction.
* `SeibergWitten.VortexSurface.IsTransverseSection.exists_isNormalSection`: normal coordinates.
-/

open Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

/-- Complex linear maps to a line are multiples of isometries on the normal vectors. -/
theorem sum_inner_smul_eq {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {φ : Fin 4 → ℍ[ℝ]}
    (hφ : ∀ k, imQ v * φ k = φ k * imQ n)
    (h : ∀ w, ∑ k, ⟪φ k, imQ v * w⟫ • unit k = -(imQ v * ∑ k, ⟪φ k, w⟫ • unit k)) {w : ℍ[ℝ]}
    (hv : v ⬝ᵥ v = 1) (hw : imQ v * w = w * imQ n) :
    ∑ k, ⟪φ k, w⟫ • φ k = (1 / 2 * ∑ k, ‖φ k‖ ^ 2) • w := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  wlog h1 : ‖w‖ = 1 generalizing w
  · have h2 := congrArg (‖w‖ • ·) (this (w := ‖w‖⁻¹ • w)
      (by rw [mul_smul_comm, hw, smul_mul_assoc])
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0) (norm_smul_inv_norm h0))
    simp only [real_inner_smul_right, ← smul_smul, ← Finset.smul_sum] at h2
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0), smul_comm, smul_comm ‖w‖, smul_comm ‖w‖,
      inv_smul_smul₀ (norm_ne_zero_iff.2 h0)] at h2
    rw [h2, smul_smul]
  have h2 (a b : Fin 4 → ℝ) : ⟪∑ k, a k • unit k, ∑ k, b k • unit k⟫ = ∑ k, a k * b k := by
    simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left, ← unitBasis_apply,
      unitBasis.inner_eq_ite]
    simp [mul_comm]
  have h3 := h2 (fun k => ⟪φ k, w⟫) fun k => ⟪φ k, w⟫
  have h4 := h2 (fun k => ⟪φ k, w⟫) fun k => ⟪φ k, imQ v * w⟫
  have h5 := h2 (fun k => ⟪φ k, imQ v * w⟫) fun k => ⟪φ k, imQ v * w⟫
  simp only [h] at h4 h5
  set N := ∑ k, ⟪φ k, w⟫ • unit k
  have h6 : ⟪N, imQ v * N⟫ = 0 := by
    have h7 := LargeField.inner_imQ_mul v N N
    rw [real_inner_comm] at h7
    linarith
  rw [inner_neg_right, h6, neg_zero] at h4
  rw [inner_neg_neg, LargeField.inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv,
    neg_one_mul, inner_neg_right, neg_neg, h3] at h5
  have h7 (k : Fin 4) : φ k = ⟪φ k, w⟫ • w + ⟪φ k, imQ v * w⟫ • (imQ v * w) := by
    rw [real_inner_comm w, real_inner_comm (imQ v * w)]
    exact eq_inner_smul_add hn hw (hφ k) h1
  have h8 (k : Fin 4) : ‖φ k‖ ^ 2 = ⟪φ k, w⟫ * ⟪φ k, w⟫ + ⟪φ k, imQ v * w⟫ * ⟪φ k, imQ v * w⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => enter [3]; rw [h7 k]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [h8, Finset.sum_add_distrib, ← h5]
  have h9 : ∑ k, ⟪φ k, w⟫ • φ k = ∑ k, (⟪φ k, w⟫ * ⟪φ k, w⟫) • w +
      ∑ k, (⟪φ k, w⟫ * ⟪φ k, imQ v * w⟫) • (imQ v * w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => enter [2]; rw [h7 k]
    rw [smul_add, smul_smul, smul_smul]
  rw [h9, ← Finset.sum_smul, ← Finset.sum_smul, ← h4, zero_smul, add_zero]
  congr 1
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} [CompactSpace Y]
  [T2Space Y] {t : ℝ} {y : Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn1 hv1

omit [CompactSpace Y] [T2Space Y] in
/-- Near the zeros the derivatives of a transverse section are bounded from below. -/
theorem IsTransverseSection.exists_le_sum (hσ : IsTransverseSection he u v σ) : ∃ c > 0, ∀ t y,
    c ≤ 1 / 2 * ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 + ‖σ t y‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := hσ.exists_le
  refine ⟨1 / 2 * c ^ 2, by positivity, fun t y => ?_⟩
  have h0 : 0 ≤ ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 := by positivity
  rcases lt_or_ge ‖σ t y‖ c with h1 | h1
  · obtain ⟨q, hq⟩ := VortexSurface.exists_alphaPart_ne_zero (v t y) (direction he u y)
    set w := ‖alphaPart (v t y) (direction he u y) q‖⁻¹ • alphaPart (v t y) (direction he u y) q
    have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hq
    have hw : imQ (v t y) * w = w * imQ (direction he u y) := by
      rw [mul_smul_comm, imQ_mul_alphaPart (hv1 t y) (hn1 y), smul_mul_assoc]
    have h2 := h t y h1 w hw
    rw [hw1, mul_one] at h2
    have h3 : ‖normalVector e σ t y w‖ ^ 2 ≤ ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_normalVector_normalVector]
      refine Finset.sum_le_sum fun k _ => ?_
      have h4 := abs_real_inner_le_norm (pathDeriv e σ t y (unit k)) w
      rw [hw1, mul_one] at h4
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h4 := pow_le_pow_left₀ hc.le h2 2
    nlinarith [sq_nonneg ‖σ t y‖]
  · have h4 := pow_le_pow_left₀ hc.le h1 2
    nlinarith [sq_nonneg c]

/-- **A multiple of the section** whose derivative is an isometry on the normal vectors of complex
curves. -/
theorem IsTransverseSection.exists_factor (hσ : IsTransverseSection he u v σ) (hs : IsSteady e σ) :
    ∃ f : ℝ → Y → ℝ, IsSteady e f ∧ (∃ d > 0, ∀ t y, d ≤ f t y) ∧
      ∀ t y, σ t y = 0 → f t y ^ 2 * (1 / 2 * ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2) = 1 := by
  obtain ⟨c, hc, h⟩ := hσ.exists_le_sum hn1 hv1
  set g : ℝ → Y → ℝ := fun t y => 1 / 2 * ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 + ‖σ t y‖ ^ 2
  have hg : IsSteady e g := by
    have h1 := ((IsSteady.sum he Finset.univ fun k => (hs.pathDeriv he k).inner he
      (hs.pathDeriv he k)).const_mul he (1 / 2)).add he (hs.inner he hs)
    simpa only [real_inner_self_eq_norm_sq] using h1
  obtain ⟨M, hM⟩ := hg.exists_norm_le []
  have hgM (t : ℝ) (y : Y) : g t y ≤ M := (le_abs_self _).trans (hM t y)
  have hΦ : ContDiffOn ℝ ∞ (fun x : ℝ => (√x)⁻¹) (Ioi 0) := fun x hx =>
    ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv (Real.sqrt_ne_zero'.2 hx)).contDiffWithinAt
  refine ⟨fun t y => (√(g t y))⁻¹, hg.comp he isOpen_Ioi hΦ (isCompact_Icc (a := c) (b := M))
    (fun x hx => hc.trans_le hx.1) fun t y => ⟨h t y, hgM t y⟩, ?_, fun t y h0 => ?_⟩
  · rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
    · exact ⟨1, one_pos, fun _ y => hY.elim y⟩
    have hM0 : 0 < M := hc.trans_le ((h 0 y₀).trans (hgM 0 y₀))
    refine ⟨(√M)⁻¹, by positivity, fun t y => ?_⟩
    exact inv_anti₀ (Real.sqrt_pos.2 (hc.trans_le (h t y))) (Real.sqrt_le_sqrt (hgM t y))
  · have h1 : g t y = 1 / 2 * ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2 := by
      simp only [g, h0, norm_zero]
      ring
    have h2 : 0 < g t y := hc.trans_le (h t y)
    rw [← h1, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

include hn hv

/-- At the zeros of a section the derivatives of its multiples are multiples. -/
theorem metricDefect_smul_eq_zero (hs : IsSteady e σ) {f : ℝ → Y → ℝ} (hf : IsSteady e f)
    (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (h0 : σ t y = 0)
    (hd : ∀ a, defect e (v t) σ t y a = 0)
    (hf1 : f t y ^ 2 * (1 / 2 * ∑ k, ‖pathDeriv e σ t y (unit k)‖ ^ 2) = 1) :
    metricDefect e v (direction he u) (fun t y => f t y • σ t y) t y = 0 ∧
      ∀ a, defect e (v t) (fun t y => f t y • σ t y) t y a = 0 := by
  have h1 (a : ℍ[ℝ]) : pathDeriv e (fun t y => f t y • σ t y) t y a = f t y • pathDeriv e σ t y a :=
    hf.pathDeriv_bilin_of_eq_zero hs.1 (.lsmul ℝ ℝ) h0 a
  have hφ := alphaDeriv_eq he hn hn1 hv hσ hs h0
  have h2 (k : Fin 4) : imQ (v t y) * pathDeriv e σ t y (unit k) =
      pathDeriv e σ t y (unit k) * imQ (direction he u y) := by
    rw [← hφ, alphaDeriv, imQ_mul_alphaCLM (hv1 t y) (hn1 y)]
  refine ⟨ContinuousLinearMap.ext fun w => ?_, fun a => ?_⟩
  · have h3 := sum_inner_smul_eq (hn1 y) h2 (fun w => normalVector_imQ_mul hd w) (hv1 t y)
      (imQ_mul_alphaCLM (hv1 t y) (hn1 y) w)
    have h4 (k : Fin 4) : alphaDeriv e v (direction he u) (fun t y => f t y • σ t y) k t y =
        f t y • pathDeriv e σ t y (unit k) := by
      rw [alphaDeriv, h1, map_smul, ← hφ, alphaDeriv, alphaCLM_alphaCLM hv1 hn1]
    have h5 (k : Fin 4) : ⟪pathDeriv e σ t y (unit k), alphaCLM (v t y) (direction he u y) w⟫ =
        ⟪pathDeriv e σ t y (unit k), w⟫ := by
      rw [← inner_alphaCLM, ← hφ, alphaDeriv, alphaCLM_alphaCLM hv1 hn1]
    simp only [h5] at h3
    have h6 := congrArg (f t y ^ 2 • ·) h3
    simp only [Finset.smul_sum, smul_smul, hf1, one_smul] at h6
    rw [metricDefect_apply, zero_apply, sub_eq_zero, ← h6]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h4, real_inner_smul_left, smul_smul]
    congr 1
    ring
  · rw [defect, h1, h1, mul_smul_comm, ← smul_add]
    exact (congrArg (f t y • ·) (hd a)).trans (smul_zero _)

/-- Sections without other zeros than `σ` that are multiples of `σ` at its zeros, up to terms of
second order, are transverse. -/
theorem IsTransverseSection.of_pathDeriv_eq_smul (hσ : IsTransverseSection he u v σ)
    (hs : IsSteady e σ) {σ' : ℝ → Y → ℍ[ℝ]} (hs' : IsSteady e σ')
    (hσ' : ∀ t y, imQ (v t y) * σ' t y = σ' t y * imQ (direction he u y)) {f : ℝ → Y → ℝ}
    (hf : IsSteady e f) {d : ℝ} (hd : 0 < d) (hdf : ∀ t y, d ≤ f t y) {b : ℝ} (hb : 0 < b)
    (h : ∀ t y, b * ‖σ t y‖ ≤ ‖σ' t y‖)
    (h' : ∀ t y, σ t y = 0 → ∀ X, pathDeriv e σ' t y X = f t y • pathDeriv e σ t y X) :
    IsTransverseSection he u v σ' := by
  obtain ⟨c, hc, hc'⟩ := hσ.exists_le
  have h1 (k : Fin 4) := hσ.exists_norm_le_mul hn hn1 hv.1 hv1
    ((hs'.pathDeriv he k).sub he (hf.smul he (hs.pathDeriv he k)))
    fun t y h0 => sub_eq_zero.2 (h' t y h0 (unit k))
  choose C hC hC' using h1
  set K := ∑ k, C k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => hC k
  refine ⟨hs'.contMDiff, hs'.exists_norm_le, hσ', ?_⟩
  refine ⟨min (b * c) (min (d * c / 2) (b * (d * c / (2 * (K + 1))))), by positivity,
    fun t y hty w hw => ?_⟩
  have h3 := (h t y).trans_lt hty
  have h4 : ‖σ t y‖ < c := lt_of_mul_lt_mul_left (h3.trans_le (min_le_left _ _)) (by positivity)
  have h5 : ‖σ t y‖ < d * c / (2 * (K + 1)) := lt_of_mul_lt_mul_left
    (h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at h5
  have h6 : normalVector e σ' t y w = f t y • normalVector e σ t y w +
      ∑ k, ⟪pathDeriv e σ' t y (unit k) - f t y • pathDeriv e σ t y (unit k), w⟫ • unit k := by
    simp only [normalVector, Finset.smul_sum, ← Finset.sum_add_distrib, inner_sub_left,
      real_inner_smul_left, smul_smul, ← add_smul, add_sub_cancel]
  have h7 : ‖∑ k, ⟪pathDeriv e σ' t y (unit k) - f t y • pathDeriv e σ t y (unit k), w⟫ • unit k‖ ≤
      K * ‖σ t y‖ * ‖w‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, norm_unit, mul_one]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC' k t y) (norm_nonneg w))
  have h8 := norm_sub_le_norm_add (f t y • normalVector e σ t y w)
    (∑ k, ⟪pathDeriv e σ' t y (unit k) - f t y • pathDeriv e σ t y (unit k), w⟫ • unit k)
  rw [← h6, norm_smul, Real.norm_of_nonneg (hd.le.trans (hdf t y))] at h8
  have h9 : d * (c * ‖w‖) ≤ f t y * ‖normalVector e σ t y w‖ :=
    mul_le_mul (hdf t y) (hc' t y h4 w hw) (by positivity) (hd.le.trans (hdf t y))
  have h10 : K * ‖σ t y‖ * ‖w‖ ≤ d * c / 2 * ‖w‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (σ t y)]) (norm_nonneg w)
  refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
    (norm_nonneg w)).trans ?_
  linarith

/-- **Normal sections up to terms of second order**: every transverse section has a positive
multiple, with a correction, that is normal at the zeros with complex linear derivative. -/
theorem IsTransverseSection.exists_isNormalZero (hσ : IsTransverseSection he u v σ)
    (hs : IsSteady e σ) {ε : ℝ} (hε : 0 < ε) : ∃ σ' : ℝ → Y → ℍ[ℝ], IsSteady e σ' ∧
      IsTransverseSection he u v σ' ∧ IsPositiveMultiple univ ε σ σ' ∧
      ∀ t y, σ' t y = 0 → (σ t y = 0 → ∀ a, defect e (v t) σ t y a = 0) →
        IsNormalZero he u v σ' t y := by
  obtain ⟨f, hf, ⟨d, hd, hdf⟩, hf1⟩ := hσ.exists_factor hn1 hv1 hs
  obtain ⟨F, hF⟩ := hf.exists_norm_le []
  have hfF (t : ℝ) (y : Y) : f t y ≤ F := (le_abs_self _).trans (hF t y)
  have hf0 (t : ℝ) (y : Y) : 0 < f t y := hd.trans_le (hdf t y)
  -- the multiple
  set τ : ℝ → Y → ℍ[ℝ] := fun t y => f t y • σ t y
  have hτ : IsSteady e τ := hf.smul he hs
  have hτ1 (t : ℝ) (y : Y) : imQ (v t y) * τ t y = τ t y * imQ (direction he u y) := by
    simp only [τ, mul_smul_comm, smul_mul_assoc, hσ.imQ_mul]
  have hτ0 (t : ℝ) (y : Y) (h0 : σ t y = 0) : τ t y = 0 := by simp only [τ, h0, smul_zero]
  -- the correction
  set ρ := metricCorrection e v (direction he u) τ
  have hρ : IsSteady e ρ := hv.metricCorrection he hn hτ
  have hρ0 (t : ℝ) (y : Y) (h0 : σ t y = 0) : ρ t y = 0 := by
    simp [hτ0 t y h0, ρ, metricCorrection, quadraticSection]
  have hρ1 (t : ℝ) (y : Y) (h0 : σ t y = 0) (X : ℍ[ℝ]) : pathDeriv e ρ t y X = 0 :=
    pathDeriv_quadraticSection_eq_zero he (isSteady_alphaCLM he hn hv)
      (fun l => (hv.metricDefect he hn hτ).pathDeriv he l) (hv.alphaDeriv he hn hτ) hτ
        (hτ0 t y h0) X
  obtain ⟨C, hC⟩ := hσ.exists_norm_le_sq hn hn1 hv.1 hv1
    (χ := fun _ _ => 1) (IsSteady.const he contMDiff_const).1 hρ.1
    fun t y _ h0 => ⟨hρ0 t y h0, fun w _ => hρ1 t y h0 _⟩
  have hC (t : ℝ) (y : Y) : ‖ρ t y‖ ≤ |C| * ‖σ t y‖ ^ 2 :=
    (hC t y rfl).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  -- the cut-off
  set r := min ε (d / (2 * (|C| + 1)))
  have hr : 0 < r := lt_min hε (by positivity)
  set η := (d * r) ^ 2 / 2
  have hη : 0 < η := by positivity
  have hη2 : 2 * η = (d * r) ^ 2 := mul_div_cancel₀ _ two_ne_zero
  set θ : ℝ → Y → ℝ := fun t y => Real.smoothTransition (2 - ⟪τ t y, τ t y⟫ / η)
  have hθ : IsSteady e θ := by
    obtain ⟨M, hM⟩ := (hτ.inner he hτ).exists_norm_le []
    exact (hτ.inner he hτ).comp he (Φ := fun x => Real.smoothTransition (2 - x / η)) isOpen_univ
      (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
      (isCompact_closedBall (0 : ℝ) M) (subset_univ _) fun t y =>
        mem_closedBall_zero_iff.2 (hM t y)
  have hθ0 (t : ℝ) (y : Y) (h : r ≤ ‖σ t y‖) : θ t y = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rw [le_div_iff₀ hη, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (hf0 t y).le]
    rw [hη2]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hdf t y) h hr.le (hf0 t y).le) 2
  have hθρ (t : ℝ) (y : Y) : ‖θ t y • ρ t y‖ ≤ |C| * ‖σ t y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hC t y)
  have hθρ' (t : ℝ) (y : Y) : ‖θ t y • ρ t y‖ ≤ f t y / 2 * ‖σ t y‖ := by
    rcases le_or_gt r ‖σ t y‖ with h | h
    · rw [hθ0 t y h, zero_smul, norm_zero]
      have := (hf0 t y).le
      positivity
    · refine (hθρ t y).trans ?_
      rw [sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := h.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [hdf t y, norm_nonneg (σ t y), abs_nonneg C]
  set σ' : ℝ → Y → ℍ[ℝ] := fun t y => τ t y + θ t y • ρ t y
  have hσ' : IsSteady e σ' := hτ.add he (hθ.smul he hρ)
  have hσ'τ (t : ℝ) (y : Y) : σ' t y - f t y • σ t y = θ t y • ρ t y := add_sub_cancel_left _ _
  have hσσ' (t : ℝ) (y : Y) : d / 2 * ‖σ t y‖ ≤ ‖σ' t y‖ := by
    have h1 := norm_sub_norm_le (f t y • σ t y) (f t y • σ t y - σ' t y)
    rw [sub_sub_cancel, norm_sub_rev, hσ'τ, norm_smul, Real.norm_of_nonneg (hf0 t y).le] at h1
    nlinarith [hθρ' t y, hdf t y, norm_nonneg (σ t y)]
  refine ⟨σ', hσ', hσ.of_pathDeriv_eq_smul hn hn1 hv hv1 hs hσ' (fun t y => ?_) hf hd hdf
    (half_pos hd) hσσ' fun t y h0 X => ?_,
    ⟨max F |C|, d, hd, fun p _ => ⟨f p.1 p.2, hdf _ _, (hfF _ _).trans (le_max_left _ _),
      (congrArg norm (hσ'τ _ _)).trans_le (hθρ' _ _), ?_, fun h => ?_⟩⟩, fun t y h0 hd0 => ?_⟩
  · simp only [σ', ρ, mul_add, add_mul, hτ1, mul_smul_comm, smul_mul_assoc,
      imQ_mul_metricCorrection hn1 hv1]
  · have h1 := hf.pathDeriv_bilin_of_eq_zero hs.1 (.lsmul ℝ ℝ) h0 X
    have h2 := hθ.pathDeriv_bilin_of_eq_zero hρ.1 (.lsmul ℝ ℝ) (hρ0 t y h0) X
    have h3 := hτ.pathDeriv_add (hθ.smul he hρ).1 (t := t) (y := y) X
    rw [hρ1 t y h0, map_zero] at h2
    exact h3.trans ((congrArg₂ (· + ·) h1 h2).trans (add_zero _))
  · exact (congrArg norm (hσ'τ _ _)).trans_le ((hθρ _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · simp only [σ', hθ0 _ _ ((min_le_left _ _).trans h), zero_smul, add_zero, τ]
  · have h1 : σ t y = 0 := by
      have h2 := (congrArg norm (hσ'τ t y)).trans_le (hθρ' t y)
      rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hf0 t y).le] at h2
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (a := f t y / 2) (by linarith)
        (by linarith [hf0 t y]))
    have h2 := metricDefect_smul_eq_zero hn hn1 hv hv1 hs hf hσ.imQ_mul h1 (hd0 h1) (hf1 t y h1)
    refine isNormalZero_of_eventually hn hn1 hv hv1 hτ1 hτ (hτ0 t y h1) h2.2 h2.1 ?_
    have h3 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ⟪τ p.1 p.2, τ p.1 p.2⟫ < η :=
      (hτ.inner he hτ).contMDiff.continuous.continuousAt.eventually_lt_const
        (by simpa only [hτ0 t y h1, inner_zero_left] using hη)
    filter_upwards [h3] with p hp
    have h4 : θ p.1 p.2 = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h5 := (div_lt_one hη).2 hp
      linarith
    simp only [σ', h4, one_smul, ρ]

/-- **Transverse sections have normal coordinates** where their zeros are a holomorphic curve. -/
theorem IsTransverseSection.exists_isNormalSection (hσ : IsTransverseSection he u v σ)
    {χ : ℝ → Y → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχ' : ∀ l, ∃ C, ∀ t y, ‖pathDerivs e χ l t y‖ ≤ C)
    (h : ∀ t y, χ t y ≠ 0 → σ t y = 0 → ∀ a, defect e (v t) σ t y a = 0) {x x' : Y → ℍ[ℝ]}
    (hx : HasEnd e x fun s => σ (-s)) (hx' : HasEnd e x' σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ' P B : ℝ → Y → ℍ[ℝ]) (w w' : Fin 3 → Y → ℍ[ℝ]), IsTransverseSection he u v σ' ∧
      IsNormalSection he u v {p | χ p.1 p.2 = 1} σ' P B ∧
      (∀ j, HasEnd e (w j) (fun s => ![σ', P, B] j (-s)) ∧ HasEnd e (w' j) (![σ', P, B] j)) ∧
      IsPositiveMultiple univ ε σ σ' := by
  have hs : IsSteady e σ := HasBoundedDerivs.isSteady he ⟨hσ.contMDiff, hσ.exists_norm_le⟩ hx hx'
  obtain ⟨σ', hs', hσ', hσσ', h1⟩ := hσ.exists_isNormalZero hn hn1 hv hv1 hs hε
  have h2 (t : ℝ) (y : Y) (hχ0 : χ t y ≠ 0) (h0 : σ' t y = 0) : IsNormalZero he u v σ' t y :=
    h1 t y h0 (h t y hχ0)
  have hT : IsSteady e (pathDirac he u 0 σ') := hs'.pathDirac hn
  set P := derivForm e v σ' (pathDirac he u 0 σ')
  set B := derivSpinor e v (direction he u) σ' (pathDirac he u 0 σ')
  have hP : IsSteady e P := hv.derivForm he hs' hT
  have hB : IsSteady e B := hv.derivSpinor he hn hs' hT
  have h3 (j : Fin 3) : IsSteady e (![σ', P, B] j) := by
    fin_cases j
    exacts [hs', hP, hB]
  choose w w' hw using fun j => (h3 j).exists_hasEnd he
  refine ⟨σ', P, B, w, w', hσ', ⟨hs'.contMDiff, hP.contMDiff, hB.contMDiff, fun l => ?_,
    fun t y => hσ'.imQ_mul t y, fun t y => ?_,
    hσ'.exists_pathDirac_le hn hn1 hv hv1 hs' ⟨hχ, hχ'⟩ h2,
    hσ'.exists_normalVector_le hn hn1 hv hv1 hs' ⟨hχ, hχ'⟩ h2⟩, hw, hσσ'⟩
  · obtain ⟨C, hC⟩ := hs'.exists_norm_le l
    obtain ⟨C₁, hC₁⟩ := hP.exists_norm_le l
    obtain ⟨C₂, hC₂⟩ := hB.exists_norm_le l
    exact ⟨max C (max C₁ C₂), fun t y => ⟨(hC t y).trans (le_max_left _ _),
      (hC₁ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₂ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · simp only [B, derivSpinor, mul_smul_comm, smul_mul_assoc, imQ_mul_betaPart (hv1 t y) (hn1 y),
      smul_neg]

end SeibergWitten.VortexSurface
