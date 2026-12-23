/-
Functions on a strip that are normal fields of two sections with near zeros have near modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedModes

/-!
# Near lifts have near modes

Late in time the zeros of two sections are near each other, and functions on a strip are normal
fields of both. If the vortices of both sections are near each other up to a gauge transformation
`w`, then so are the modes of both types of such functions, in mean square: the distance is small in
terms of the norms of the function and of its derivative on the strip. The scale `ρ` has to be
large, and how late the functions begin depends on it.

## Main result

* `SeibergWitten.VortexSurface.AreNearLifts.exists_pathMean_sub_le`: the modes are near each other.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine Topology Complex
open scoped ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Plane

variable {n : ℕ} {χ : Fin n → ℂ → ℝ} {W : Fin n → Set ℂ}

/-- The smooth step function changes slowly. -/
private theorem abs_smoothTransition_sub_le (x y : ℝ) :
    |Real.smoothTransition x - Real.smoothTransition y| ≤ 15 * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_smoothTransition x).differentiableAt) (fun x _ => by
      rw [Real.norm_of_nonneg (Real.deriv_smoothTransition_nonneg x)]
      exact Real.deriv_smoothTransition_le x) (mem_univ y) (mem_univ x)

/-- Multiplication by the functions `χ j`, late in time. -/
private theorem exists_multiplier (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχW : ∀ j, tsupport (χ j) ⊆ W j)
    {K : ℝ}
    (hχK : ∀ j z, |χ j z| ≤ K ∧ ‖fderiv ℝ (χ j) z‖ ≤ K) (ς : ℝ) :
    ∃ K' : ℝ≥0, ∀ T : ℝ, ∃ G : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n),
      (∀ z, ‖G z‖ ≤ K') ∧ (∀ z w, ‖G z - G w‖ ≤ K' * ‖z - w‖) ∧
      (∀ z x, G z x = .toLp 2 fun j => χ j z • (Real.smoothTransition (ς * z.im - T) • x) j) ∧
      ∀ b : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ ∞ b → HasCompactSupport b →
        ∀ j, IsPlaneTest (W j) fun z => G z (b z) j := by
  refine ⟨⟨|K| * (1 + 15 * |ς|), by positivity⟩, fun T => ?_⟩
  set g : Fin n → ℂ → ℝ := fun j z => Real.smoothTransition (ς * z.im - T) * χ j z with hg
  have h1 (z : ℂ) : IsLinearMap ℝ fun x : EuclideanSpace ℂ (Fin n) =>
      (.toLp 2 fun j => g j z • x j : EuclideanSpace ℂ (Fin n)) :=
    ⟨fun x y => PiLp.ext fun j => by simp, fun c x => PiLp.ext fun j => by
      simp [mul_left_comm]⟩
  have h2 {c : Fin n → ℝ} {k : ℝ} (hk : 0 ≤ k) (hc : ∀ j, |c j| ≤ k)
      (x : EuclideanSpace ℂ (Fin n)) :
      ‖(.toLp 2 fun j => c j • x j : EuclideanSpace ℂ (Fin n))‖ ≤ k * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc j) 2) (sq_nonneg _)
  have h3 (j : Fin n) (z : ℂ) : |g j z| ≤ |K| := by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((hχK j z).1.trans (le_abs_self K))
  have h4 (j : Fin n) (z w : ℂ) : |g j z - g j w| ≤ |K| * (1 + 15 * |ς|) * ‖z - w‖ := by
    have h5 : |χ j z - χ j w| ≤ |K| * ‖z - w‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hχ j).differentiable (by simp) z)
      (fun z _ => (hχK j z).2.trans (le_abs_self K)) (mem_univ w) (mem_univ z)
    have h6 : |Real.smoothTransition (ς * z.im - T) - Real.smoothTransition (ς * w.im - T)| ≤
        15 * |ς| * ‖z - w‖ := by
      refine (abs_smoothTransition_sub_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, mul_assoc]
      gcongr
      exact abs_im_le_norm (z - w)
    have h7 : g j z - g j w = Real.smoothTransition (ς * z.im - T) * (χ j z - χ j w) +
        (Real.smoothTransition (ς * z.im - T) - Real.smoothTransition (ς * w.im - T)) * χ j w := by
      simp only [hg]
      ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have h8 := mul_le_of_le_one_left (abs_nonneg (χ j z - χ j w))
      (Real.smoothTransition.le_one (ς * z.im - T))
    have h9 := mul_le_mul h6 ((hχK j w).1.trans (le_abs_self K)) (abs_nonneg _) (by positivity)
    linarith
  have h5 (j : Fin n) : ContDiff ℝ ∞ (g j) := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul imCLM.contDiff).sub contDiff_const)).mul (hχ j)
  refine ⟨fun z => LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (h1 z)), fun z => ?_,
    fun z w => ?_, fun z x => PiLp.ext fun j => ?_, fun b hb hbc j => ⟨?_, ?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x =>
      (h2 (abs_nonneg K) (fun j => h3 j z) x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_right (abs_nonneg K) (le_add_of_nonneg_right (by positivity))
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      fun x => le_of_eq_of_le (congrArg norm (PiLp.ext fun j => ?_))
        (h2 (by positivity) (fun j => h4 j z w) x)
    exact (sub_smul _ _ _).symm
  · show (Real.smoothTransition (ς * z.im - T) * χ j z) • x j =
      χ j z • Real.smoothTransition (ς * z.im - T) • x j
    rw [mul_comm, mul_smul]
  · exact (h5 j).smul ((contDiff_piLp 2).1 hb j)
  · exact hbc.mono fun z hz h => hz (by simp [h])
  · refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport _)).trans (hχW j)
    refine subset_tsupport _ fun h => hz ?_
    show (Real.smoothTransition (ς * z.im - T) * χ j z) • b z j = 0
    rw [h, mul_zero, zero_smul]

/-- A cut-off function for a strip. -/
private theorem exists_stripCut {α β δ : ℝ} (hδ : 0 < δ) : ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ z, |θ z| ≤ 1 ∧ ‖fderiv ℝ θ z‖ ≤ 30 / δ) ∧ (∀ z, z.re ∈ Icc (α + δ) (β - δ) → θ z = 1) ∧
    ∀ z, z.re ∉ Icc α β → θ z = 0 := by
  set θ : ℂ → ℝ := fun z => Real.smoothTransition ((z.re - α) / δ) *
    Real.smoothTransition ((β - z.re) / δ) with hθ
  have h1 (z : ℂ) : |θ z| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have h2 (z w : ℂ) : |θ z - θ w| ≤ 30 / δ * ‖z - w‖ := by
    have h3 : |z.re - w.re| ≤ ‖z - w‖ := abs_re_le_norm (z - w)
    have h4 := abs_smoothTransition_sub_le ((z.re - α) / δ) ((w.re - α) / δ)
    have h5 := abs_smoothTransition_sub_le ((β - z.re) / δ) ((β - w.re) / δ)
    rw [← sub_div, abs_div, abs_of_pos hδ, mul_div_assoc'] at h4 h5
    rw [sub_sub_sub_cancel_right] at h4
    rw [sub_sub_sub_cancel_left, abs_sub_comm w.re] at h5
    have h7 : θ z - θ w = Real.smoothTransition ((z.re - α) / δ) *
        (Real.smoothTransition ((β - z.re) / δ) - Real.smoothTransition ((β - w.re) / δ)) +
        (Real.smoothTransition ((z.re - α) / δ) - Real.smoothTransition ((w.re - α) / δ)) *
          Real.smoothTransition ((β - w.re) / δ) := by
      simp only [hθ]
      ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg ((β - w.re) / δ))]
    refine (add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h5)
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h4)).trans ?_
    rw [← add_div, div_mul_eq_mul_div]
    gcongr
    linarith
  refine ⟨θ, ?_, fun z => ⟨h1 z, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      ((reCLM.contDiff.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub reCLM.contDiff).div_const _))
  · refine norm_fderiv_le_of_lipschitz ℝ (C := ⟨30 / δ, by positivity⟩)
      (.of_dist_le_mul fun z w => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact h2 z w
  · have h3 : 1 ≤ (z.re - α) / δ := (one_le_div hδ).2 (by linarith [hz.1])
    have h4 : 1 ≤ (β - z.re) / δ := (one_le_div hδ).2 (by linarith [hz.2])
    simp only [hθ, Real.smoothTransition.one_of_one_le h3, Real.smoothTransition.one_of_one_le h4,
      mul_one]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hz
    obtain hz | hz := hz
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

/-- A function that agrees with `a` on the supports of the functions `χ j` and is bounded by the
part of `a` on the strip. -/
private theorem exists_strip_part {α β : ℝ}
    (hχ : ∀ j, ∃ δ > 0, ∀ z ∈ tsupport (χ j), z.re ∈ Icc (α + δ) (β - δ)) :
    ∃ D : ℝ≥0, ∀ a : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ ∞ a → HasCompactSupport a →
      ∃ a' : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ ∞ a' ∧ HasCompactSupport a' ∧
        (∀ j, ∀ z ∈ tsupport (χ j), a' z = a z) ∧
        8 * (∫⁻ z, ‖a' z‖ₑ ^ 2) + ∫⁻ z, ‖fderiv ℝ a' z‖ₑ ^ 2 ≤ D * ENNReal.ofReal
          (∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) := by
  choose δ hδ h using hχ
  obtain ⟨δ₀, hδ₀, h0⟩ : ∃ δ₀ > 0, ∀ j, δ₀ ≤ δ j := by
    obtain ⟨x, hx, h0⟩ := ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hδ j)).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨x, h0, fun j => (hx j).2⟩
  obtain ⟨θ, k1, k2, k3, k4⟩ := exists_stripCut (α := α) (β := β) hδ₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ) = 10 + 2 * (30 / δ₀) ^ 2 := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨D, fun a ha hac => ?_⟩
  have hb : ContDiff ℝ ∞ fun z => θ z • a z := k1.smul ha
  have hbc : HasCompactSupport fun z => θ z • a z :=
    hac.mono fun z hz h => hz (by simp only [h, smul_zero])
  refine ⟨_, hb, hbc, fun j z hz => ?_, ?_⟩
  · rw [k3 z ⟨by linarith [(h j z hz).1, h0 j], by linarith [(h j z hz).2, h0 j]⟩, one_smul]
  have i1 {F : Type} [NormedAddCommGroup F] {f : ℂ → F} (hf : Continuous f)
      (hfc : HasCompactSupport f) : Integrable fun z => ‖f z‖ ^ 2 :=
    (hf.memLp_of_hasCompactSupport hfc).integrable_norm_pow two_ne_zero
  have i2 := i1 hb.continuous hbc
  have i3 := i1 (hb.continuous_fderiv (by simp)) (hbc.fderiv ℝ)
  have i4 := i1 ha.continuous hac
  have i5 := i1 (ha.continuous_fderiv (by simp)) (hac.fderiv ℝ)
  have hs : MeasurableSet {z : ℂ | z.re ∈ Icc α β} := measurableSet_Icc.preimage measurable_re
  rw [FloerAnalysis.lintegral_enorm_sq_eq i2, FloerAnalysis.lintegral_enorm_sq_eq i3,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg, hD,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) i3,
    ← integral_indicator hs]
  refine ENNReal.ofReal_le_ofReal (integral_mono ((i2.const_mul _).add i3)
    (((i4.add i5).const_mul _).indicator hs) fun z => ?_)
  by_cases hz : z ∈ {z : ℂ | z.re ∈ Icc α β}
  · rw [indicator_of_mem hz]
    have h1 : ‖θ z • a z‖ ≤ ‖a z‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (k2 z).1
    have h2 : ‖fderiv ℝ (fun z => θ z • a z) z‖ ≤ ‖fderiv ℝ a z‖ + 30 / δ₀ * ‖a z‖ := by
      have h3 := fderiv_fun_smul (k1.differentiable (by simp) z) (ha.differentiable (by simp) z)
      rw [h3]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (k2 z).1
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (k2 z).2 (norm_nonneg _)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 := sq_nonneg (‖fderiv ℝ a z‖ - 30 / δ₀ * ‖a z‖)
    have h6 : 0 ≤ (30 / δ₀) ^ 2 * ‖fderiv ℝ a z‖ ^ 2 := by positivity
    have h7 := sq_nonneg ‖fderiv ℝ a z‖
    have h8 := sq_nonneg ‖a z‖
    simp only
    linarith
  · rw [indicator_of_notMem hz]
    have h1 : (fun z => θ z • a z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_Icc.preimage continuous_re).isOpen_compl.mem_nhds hz] with w hw
      rw [k4 w hw, zero_smul]
    simp only [h1.fderiv_eq, k4 z hz]
    simp

end Plane

variable {κ : ℝ} {f : ℂ → ℝ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {d ρ : ℝ}
  {foot : ℝ × Y → ℝ × Y} {n : ℕ}

variable (κ f he u v σ d foot ρ) in
/-- The modes are linear in the spinors at the curve. -/
private theorem exists_turnedMap (c : Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) :
    ∃ Φ : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] SpinorPair × SpinorPair, ∀ p b, Φ p b =
      turnedModes κ f he u v σ d foot c (fun t y => L (t, y) b) (fun t y => L' (t, y) b) ρ
        p.1 p.2 := by
  have h (p : ℝ × Y) : IsLinearMap ℝ fun b => turnedModes κ f he u v σ d foot c
      (fun t y => L (t, y) b) (fun t y => L' (t, y) b) ρ p.1 p.2 := by
    have h1 (a b : ℍ[ℝ]) : alphaPart (v p.1 p.2) (direction he u p.2) (a + b) =
        alphaPart (v p.1 p.2) (direction he u p.2) a +
          alphaPart (v p.1 p.2) (direction he u p.2) b :=
      map_add (alphaMap _ _) a b
    have h2 (c : ℝ) (a : ℍ[ℝ]) : alphaPart (v p.1 p.2) (direction he u p.2) (c • a) =
        c • alphaPart (v p.1 p.2) (direction he u p.2) a :=
      map_smul (alphaMap _ _) c a
    constructor
    · intro a b
      simp only [turnedModes, unitMode, unitComode, mode, comode, normalField, spread, map_add,
        smul_add, h1, normalVector_add, star_add, add_mul, modeValue_add, mul_add,
        Finset.sum_add_distrib, Quaternion.im_add, spinorSMul, WithLp.add_fst, WithLp.add_snd]
      rfl
    · intro s a
      have h3 (r : ℝ) (x : ℍ[ℝ]) : r • s • x = s • r • x := smul_comm _ _ _
      have h4 (r : ℝ) (x : SpinorPair) : r • s • x = s • r • x := smul_comm _ _ _
      simp only [turnedModes, unitMode, unitComode, mode, comode, normalField, spread, map_smul, h3,
        h2, normalVector_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, modeValue_smul,
        ← Finset.smul_sum, Quaternion.im_smul, spinorSMul, h4, WithLp.smul_fst, WithLp.smul_snd]
      rfl
  exact ⟨fun p => LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (h p)), fun _ _ => rfl⟩

/-- The modes only depend on the spinors at the foot. -/
private theorem turnedModes_congr (hd : 0 < d) {c : Y → ℂ} {t : ℝ} {y : Y}
    {w w' η η' : ℝ → Y → ℍ[ℝ]} (h : ‖σ t y‖ < d →
      w (foot (t, y)).1 (foot (t, y)).2 = η (foot (t, y)).1 (foot (t, y)).2 ∧
        w' (foot (t, y)).1 (foot (t, y)).2 = η' (foot (t, y)).1 (foot (t, y)).2) :
    turnedModes κ f he u v σ d foot c w w' ρ t y =
      turnedModes κ f he u v σ d foot c η η' ρ t y := by
  have h1 : spread σ d foot w t y = spread σ d foot η t y ∧
      spread σ d foot w' t y = spread σ d foot η' t y := by
    obtain h1 | h1 := lt_or_ge ‖σ t y‖ d
    · exact ⟨congrArg _ (h h1).1, congrArg _ (h h1).2⟩
    · have h2 : tubeCutoff σ d t y = 0 := tubeCutoff_eq_zero hd (by linarith)
      simp only [spread, h2, zero_smul, and_self]
  simp only [turnedModes, unitMode, unitComode, mode, comode, normalField, h1.1, h1.2]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]} {d₁ K α β ς : ℝ} {foot₁ : ℝ × Y → ℝ × Y}
  {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {μ μ₁ : ℝ → Y → ℝ}
  {W : Fin n → Set ℂ} {π π₁ : ℝ × Y → ℂ}
  {L L' L₁ L₁' X X' X₁ X₁' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {A A' C A₁ A₁' C₁ : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
  {H H₁ : ℝ × Y → ℍ[ℝ]} {D D₁ : Set (ℝ × Y)} {χ : Fin n → ℂ → ℝ} {m : ℝ → Y → ℝ}

/-- Bounds for the modes of functions on a strip, in terms of linear maps. -/
private theorem IsStripLift.exists_lintegral_turnedMap_le
    (hL : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω) : ∃ C₀ : ℝ≥0, ∀ (ρ : ℝ) (c : Y → ℂ), 1 ≤ ρ →
      Continuous c → (∀ y, ‖c y‖ = 1) →
      ∀ {Φ : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] SpinorPair × SpinorPair},
      (∀ p b, Φ p b = turnedModes κ f he u v σ d foot c (fun t y => L (t, y) b)
        (fun t y => L' (t, y) b) ρ p.1 p.2) →
      ∀ a : ℂ → EuclideanSpace ℂ (Fin n), (∀ j, IsPlaneTest (W j) fun z => a z j) →
      (∀ p : ℝ × Y, σ p.1 p.2 = 0 → L p (a (π p)) ≠ 0 ∨ L' p (a (π p)) ≠ 0 → 1 ≤ m p.1 p.2) →
      AEStronglyMeasurable (fun p => Φ p (a (π (foot p)))) (volume.prod (frameVolume e)) ∧
        ∀ x ∈ ({fun _ => 1, fun p => ρ * ‖σ p.1 p.2‖} : Set (ℝ × Y → ℝ)),
          ∫⁻ p, ‖x p • Φ p (a (π (foot p)))‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
            C₀ * ∫⁻ z, ‖a z‖ₑ ^ 2 := by
  obtain ⟨C₀, h1⟩ := hL.exists_lintegral_turnedModes_le h hσ hf hκ hm hmΩ
  refine ⟨C₀, fun ρ c hρ hc hc1 {Φ} hΦ a ha ham => ?_⟩
  have h2 := h1 ρ c a hρ hc hc1 ha ham
  simp only [hΦ]
  exact ⟨h2.1.aestronglyMeasurable, h2.2⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Where a function has a field other than zero, it is late. -/
private theorem isSeen_of_ne_zero {T : ℝ}
    {G : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hG : ∀ z x, G z x =
      .toLp 2 fun j => χ j z • (Real.smoothTransition (ς * z.im - T) • x) j) {p : ℝ × Y}
    {x : EuclideanSpace ℂ (Fin n)} (hp : L p (G (π p) x) ≠ 0 ∨ L' p (G (π p) x) ≠ 0) :
    IsSeen χ π L L' p ∧ T ≤ ς * (π p).im := by
  refine ⟨⟨_, hG _ x ▸ hp⟩, ?_⟩
  by_contra h1
  have h2 : G (π p) x = 0 := by
    rw [hG, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    exact PiLp.ext fun j => smul_zero _
  rw [h2, map_zero, map_zero] at hp
  simp at hp

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Where the mode of a function is not zero, the function has a field other than zero. -/
private theorem isSeen_of_comp_ne_zero (hd : 0 < d) {c : Y → ℂ} {T : ℝ}
    {Φ : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] SpinorPair × SpinorPair} (hΦ : ∀ p b, Φ p b =
      turnedModes κ f he u v σ d foot c (fun t y => L (t, y) b) (fun t y => L' (t, y) b) ρ p.1 p.2)
    {G : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hG : ∀ z x, G z x =
      .toLp 2 fun j => χ j z • (Real.smoothTransition (ς * z.im - T) • x) j) {p : ℝ × Y}
    (hp : (Φ p).comp (G (π (foot p))) ≠ 0) :
    ‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∧ T ≤ ς * (π (foot p)).im := by
  have h1 : ∃ x, Φ p (G (π (foot p)) x) ≠ Φ p 0 := by
    by_contra! h1
    exact hp (ContinuousLinearMap.ext fun x => (h1 x).trans (map_zero _))
  obtain ⟨x, h1⟩ := h1
  have h2 : ‖σ p.1 p.2‖ < d ∧ (L (foot p) (G (π (foot p)) x) ≠ 0 ∨
      L' (foot p) (G (π (foot p)) x) ≠ 0) := by
    by_contra! h2
    refine h1 ?_
    rw [hΦ, hΦ]
    refine turnedModes_congr hd fun h3 => ?_
    obtain ⟨h4, h5⟩ := h2 h3
    exact ⟨h4.trans (map_zero _).symm, h5.trans (map_zero _).symm⟩
  exact ⟨h2.1, isSeen_of_ne_zero hG h2.2⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The points near the zeros in `D₁` are a measurable set, and their places are measurable. -/
private theorem AreNearLifts.exists_measurable
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h₁ : IsRetraction e σ₁ d₁ foot₁ R₁) (hσ₁ : Continuous fun p : ℝ × Y => σ₁ p.1 p.2) :
    MeasurableSet {p : ℝ × Y | ‖σ₁ p.1 p.2‖ < d₁ ∧ foot₁ p ∈ D₁} ∧ ∃ q : ℝ × Y → ℂ, Measurable q ∧
      ∀ p, ‖σ₁ p.1 p.2‖ < d₁ → foot₁ p ∈ D₁ → q p = π₁ (foot₁ p) := by
  classical
  have h1 : IsOpen {p : ℝ × Y | ‖σ₁ p.1 p.2‖ < d₁} := isOpen_lt hσ₁.norm continuous_const
  have h2 := h₁.contMDiffOn.continuousOn
  have h3 : MeasurableSet {p : ℝ × Y | ‖σ₁ p.1 p.2‖ < d₁ ∧ foot₁ p ∈ D₁} := by
    convert h1.measurableSet.diff
      (h2.isOpen_inter_preimage h1 hN.isClosed.isOpen_compl).measurableSet using 1
    ext p
    simp
  exact ⟨h3, _, ContinuousOn.measurable_piecewise (f := fun p => π₁ (foot₁ p)) (g := fun _ => 0)
    (hN.continuousOn.comp (h2.mono fun p hp => hp.1) fun p hp => hp.2) continuousOn_const h3,
      fun p hp hp' => piecewise_eq_of_mem _ _ _ ⟨hp, hp'⟩⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Small linear maps on the core, which is near the zeros. -/
private theorem AreNearLifts.lintegral_core_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (hσ₁ : Continuous fun p : ℝ × Y => σ₁ p.1 p.2) {C r η ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hη : 0 < η) (hρ : 0 < ρ) (hηρ : η ≤ ρ * d₁) (hrρ : r + 1 ≤ ρ * d₁) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] F}
    {q : ℝ × Y → ℂ} {S : Set (ℝ × Y)} (hS : MeasurableSet S)
    (h : ∀ p ∈ S, ρ * ‖σ₁ p.1 p.2‖ ≤ r ∧ q p = π₁ (foot₁ p) ∧ foot₁ p ∈ D₁ ∧
      ‖M p‖ ≤ C * ρ ∧ (η ≤ ρ * ‖σ₁ p.1 p.2‖ → ‖M p‖ ≤ η * ρ)) {b : ℂ → EuclideanSpace ℂ (Fin n)}
    (hb : Continuous b) (hbc : HasCompactSupport b) :
    ∫⁻ p in S, ‖M p (b (q p))‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      ENNReal.ofReal (|K| * η ^ 2 * (C ^ 2 + (r + 1) ^ 2)) * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
  have hb2 : Integrable fun z => ‖b z‖ ^ 2 :=
    (hb.memLp_of_hasCompactSupport hbc).integrable_norm_pow two_ne_zero
  have key {s k : ℝ} {S' : Set (ℝ × Y)} (hs : 0 < s) (hsd : s ≤ ρ * d₁) (hk : 0 ≤ k)
      (hS' : MeasurableSet S') (hSS : S' ⊆ S)
      (h' : ∀ p ∈ S', ρ * ‖σ₁ p.1 p.2‖ < s ∧ ‖M p‖ ≤ k * ρ) :
      ∫⁻ p in S', ‖M p (b (q p))‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
        ENNReal.ofReal (|K| * s ^ 2 * k ^ 2) * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
    obtain ⟨k1, k2⟩ := hN.integral_le (s / ρ) ⟨by positivity, (div_le_iff₀' hρ).2 hsd⟩
      (fun z => ‖b z‖ ^ 2) (hb.norm.pow 2) (hbc.norm.comp_left (g := fun x => x ^ 2) (by simp))
      fun z => sq_nonneg _
    set T : Set (ℝ × Y) := {p | ‖σ₁ p.1 p.2‖ < s / ρ ∧ foot₁ p ∈ D₁}
    have k3 : ∫⁻ p in S', ‖M p (b (q p))‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
        ∫⁻ p in S', ENNReal.ofReal ((k * ρ) ^ 2) * ‖b (π₁ (foot₁ p))‖ₑ ^ 2
          ∂(volume.prod (frameVolume e)) := by
      refine setLIntegral_mono' hS' fun p hp => ?_
      rw [(h p (hSS hp)).2.1, ENNReal.ofReal_pow (by positivity), ← mul_pow]
      refine pow_le_pow_left' ?_ 2
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((M p).le_of_opNorm_le (h' p hp).2 _)
    refine k3.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have k4 : S' ⊆ T := fun p hp => by
      obtain ⟨l1, l2, l3, -⟩ := h p (hSS hp)
      exact ⟨(lt_div_iff₀' hρ).2 (h' p hp).1, l3⟩
    refine (mul_le_mul_right (lintegral_mono_set k4) _).trans ?_
    rw [FloerAnalysis.lintegral_enorm_sq_eq k1, FloerAnalysis.lintegral_enorm_sq_eq hb2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k5 : 0 ≤ ∫ z, ‖b z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have k6 := k2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
      (sq_nonneg _)) k5)
    refine (mul_le_mul_of_nonneg_left k6 (sq_nonneg _)).trans_eq ?_
    field_simp
  have h1 : Measurable fun p : ℝ × Y => ρ * ‖σ₁ p.1 p.2‖ := (hσ₁.norm.const_mul ρ).measurable
  have h2 := measurableSet_lt h1 (measurable_const (a := η))
  have h3 := key hη hηρ hC (hS.inter h2) inter_subset_left fun p hp =>
    ⟨hp.2, (h p hp.1).2.2.2.1⟩
  have h4 := key (by positivity : 0 < r + 1) hrρ hη.le (hS.diff h2) sdiff_subset fun p hp =>
    ⟨by linarith [(h p hp.1).1], (h p hp.1).2.2.2.2 (not_lt.1 hp.2)⟩
  rw [← inter_union_sdiff S {p : ℝ × Y | ρ * ‖σ₁ p.1 p.2‖ < η}]
  refine (lintegral_union_le _ _ _).trans ((add_le_add h3 h4).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The modes of both types, after a change of gauge, are near each other. -/
private theorem AreNearLifts.exists_lintegral_turnedModes_sub_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ : IsTransverseSection he u v σ)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2)
    (hL : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hL₁ : IsStripLift he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ K W π₁ L₁ L₁' A₁ A₁' C₁)
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ W j ∧
      ∃ δ > 0, ∀ z ∈ tsupport (χ j), z.re ∈ Icc (α + δ) (β - δ))
    (hχK : ∀ j z, |χ j z| ≤ K ∧ ‖fderiv ℝ (χ j) z‖ ≤ K) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω ∩ Ω₁)
    (hmχ : ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → σ p.1 p.2 = 0 ∧ IsSeen χ π L L' p ∨
      σ₁ p.1 p.2 = 0 ∧ IsSeen χ π₁ L₁ L₁' p → 2 ≤ m p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → Continuous w → (∀ y, ‖w y‖ = 1) →
      (∃ T, ∀ t y, T ≤ ς * t → 0 < m t y → ‖√(μ t y) • vortexSpinor κ f ρ σ B t y -
        spinorSMul (direction he u y) (w y) (√(μ₁ t y) • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤
          δ * ρ) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let b (z : ℂ) : EuclideanSpace ℂ (Fin n) := .toLp 2 fun j => χ j z • a z j
        ∫⁻ p : ℝ × Y, ‖turnedModes κ f he u v σ d foot 1 (fun t y => L (t, y) (b (π (t, y))))
            (fun t y => L' (t, y) (b (π (t, y)))) ρ p.1 p.2 -
          turnedModes κ f he u v₁ σ₁ d₁ foot₁ w (fun t y => L₁ (t, y) (b (π₁ (t, y))))
            (fun t y => L₁' (t, y) (b (π₁ (t, y)))) ρ p.1 p.2‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤
          ENNReal.ofReal (ε ^ 2 *
            ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) := by
  have hd := h.isRetraction.pos
  have hd₁ := h₁.isRetraction.pos
  obtain ⟨Q, hQ⟩ := exists_strip_part (χ := χ) (α := α) (β := β) fun j => (hχ j).2.2
  obtain ⟨K', hK'⟩ := exists_multiplier (fun j => (hχ j).1) (fun j => (hχ j).2.1) hχK ς
  obtain ⟨C₀, hC₀⟩ := hL.exists_lintegral_turnedMap_le h hσ hf hκ hm fun t y h => (hmΩ t y h).1
  obtain ⟨C₁, hC₁⟩ := hL₁.exists_lintegral_turnedMap_le h₁ hσ₁ hf hκ hm fun t y h => (hmΩ t y h).2
  obtain ⟨ε', hε', hεQ⟩ : ∃ ε' : ℝ≥0, 0 < ε' ∧ (ε' * Q : ℝ) ≤ ε ^ 2 := by
    refine ⟨(ε ^ 2 / (Q + 1)).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg ε)
  obtain ⟨r, τ, hr, hτ, near⟩ := FloerAnalysis.exists_lintegral_comp_sub_le_of_tails
    (EuclideanSpace ℂ (Fin n)) (max C₀ C₁ * K' ^ 2) hε'
  obtain ⟨C₂, hC₂, h2⟩ := hN.exists_norm_turnedModes_sub_le h h₁ hσ hσ₁ hf hκ hμ hμ₁ hm hmΩ hmχ
    (r + 1) K'
  obtain ⟨η, hη, hητ, hη1, hηε⟩ : ∃ η > 0, η ≤ τ ∧ η ≤ 1 ∧
      |K| * η ^ 2 * (C₂ ^ 2 + (r + 1 + 1) ^ 2) ≤ ε' := by
    obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η > 0, η ≤ τ ∧ η ≤ 1 ∧
        η ≤ ε' / (|K| * (C₂ ^ 2 + (r + 1 + 1) ^ 2) + 1) :=
      ⟨min τ (min 1 (ε' / (|K| * (C₂ ^ 2 + (r + 1 + 1) ^ 2) + 1))), by positivity, by
        simp only [← le_min_iff, le_refl]⟩
    refine ⟨η, hη, h1, h2, ?_⟩
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ |K| * (C₂ ^ 2 + (r + 1 + 1) ^ 2) := by positivity
    have h5 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη.le h2) h4
    linarith
  obtain ⟨ρ₀, δ, hρ₀, hδ, h3⟩ := h2 η hη
  refine ⟨max ρ₀ ((r + 3) / d₁), δ, hδ, fun ρ w hρ hw hw1 hev => ?_⟩
  simp only [max_le_iff, div_le_iff₀ hd₁] at hρ
  obtain ⟨hρ1, hρd₁⟩ := hρ
  have hρ0 : 1 ≤ ρ := hρ₀.trans hρ1
  obtain ⟨T₁, hT₁⟩ := h3 ρ w hρ1 hw1 hev
  obtain ⟨Tm, hTm⟩ := hmχ
  obtain ⟨T₂, hT₂⟩ := hN.exists_le Tm
  obtain ⟨G, g1, g2, g3, g4⟩ := hK' (max T₁ T₂)
  refine ⟨max T₁ T₂ + 1, fun a ha hac haT => ?_⟩
  intro b
  obtain ⟨a', ha', hac', haa, haQ⟩ := hQ a ha hac
  obtain ⟨Φ, hΦ⟩ := exists_turnedMap κ f he u v σ d ρ foot 1 L L'
  obtain ⟨Φ₁, hΦ₁⟩ := exists_turnedMap κ f he u v₁ σ₁ d₁ ρ foot₁ w L₁ L₁'
  have hc₁ : Continuous fun p : ℝ × Y => σ₁ p.1 p.2 := h₁.isNormalSection.contMDiff.continuous
  obtain ⟨hDm, q, hqm, hq⟩ := hN.exists_measurable h₁.isRetraction hc₁
  let M (p : ℝ × Y) := (Φ p).comp (G (π (foot p)))
  let M₁ (p : ℝ × Y) := (Φ₁ p).comp (G (π₁ (foot₁ p)))
  let S : Set (ℝ × Y) := {p | (‖σ₁ p.1 p.2‖ < d₁ ∧ foot₁ p ∈ D₁) ∧ ρ * ‖σ₁ p.1 p.2‖ ≤ r + 1}
  have hsd₁ {p : ℝ × Y} (hp : ρ * ‖σ₁ p.1 p.2‖ ≤ r + 1) : ‖σ₁ p.1 p.2‖ < d₁ := by
    refine lt_of_mul_lt_mul_left ?_ (zero_le_one.trans hρ0)
    linarith
  have hMS {p : ℝ × Y} (hp : M p ≠ 0 ∨ M₁ p ≠ 0) := hT₁ p (hp.imp
    (fun hp => (isSeen_of_comp_ne_zero hd hΦ g3 hp).imp_right (.imp_right (le_max_left _ _).trans))
    fun hp => (isSeen_of_comp_ne_zero hd₁ hΦ₁ g3 hp).imp_right (.imp_right (le_max_left _ _).trans))
  have hA {p : ℝ × Y} (hp : M₁ p ≠ 0) : q p = π₁ (foot₁ p) := by
    obtain ⟨k1, k2, k3⟩ := isSeen_of_comp_ne_zero hd₁ hΦ₁ g3 hp
    have k4 : σ₁ (foot₁ p).1 (foot₁ p).2 = 0 := h₁.isRetraction.eq_zero p k1
    have k5 : foot₁ (foot₁ p) = foot₁ p := h₁.isRetraction.eq_self _ k4
    have k6 := (hT₁ (foot₁ p) (.inr ⟨by rwa [k4, norm_zero], by rwa [k5], by
      rw [k5]
      exact (le_max_left _ _).trans k3⟩)).2 (by
        rw [k4, norm_zero, mul_zero]
        positivity)
    exact hq p k1 (k5 ▸ k6.1)
  have hM₁ (x : ℂ → EuclideanSpace ℂ (Fin n)) (p : ℝ × Y) :
      M₁ p (x (q p)) = M₁ p (x (π₁ (foot₁ p))) := by
    by_cases hp : M₁ p = 0
    · rw [hp, zero_apply, zero_apply]
    · rw [hA hp]
  have hS : MeasurableSet S := hDm.inter
    (measurableSet_le (hc₁.norm.const_mul ρ).measurable measurable_const)
  have key := near (μ := volume.prod (frameVolume e)) (h := fun p => π (foot p)) (h₁ := q)
    (M := M) (M₁ := M₁) (s := fun p => ρ * ‖σ p.1 p.2‖) (s₁ := fun p => ρ * ‖σ₁ p.1 p.2‖) hS hqm
    (fun b hb hbc => ?_) (fun p hp => ⟨fun hM => ?_, fun hM => ?_⟩) (fun p hp hM => ?_)
    (fun b hb hbc => ?_) a' ha' hac'
  · have hb (z : ℂ) : G z (a' z) = b z := by
      rw [g3]
      refine PiLp.ext fun j => ?_
      show χ j z • (Real.smoothTransition (ς * z.im - max T₁ T₂) • a' z) j = χ j z • a z j
      by_cases hj : χ j z = 0
      · rw [hj, zero_smul, zero_smul]
      · rw [haa j z (subset_tsupport _ hj)]
        by_cases hz : z ∈ tsupport a
        · rw [Real.smoothTransition.one_of_one_le (by linarith [haT z hz]), one_smul]
        · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
    refine le_trans (lintegral_mono fun p => le_of_eq ?_) (key.trans
      ((mul_le_mul_right haQ _).trans ?_))
    · rw [hM₁]
      show _ = ‖Φ p (G _ (a' _)) - Φ₁ p (G _ (a' _))‖ₑ ^ 2
      rw [hb, hb, hΦ, hΦ₁]
      exact congrArg (‖·‖ₑ ^ 2) (congrArg₂ _ (turnedModes_congr hd fun _ => ⟨rfl, rfl⟩)
        (turnedModes_congr hd₁ fun _ => ⟨rfl, rfl⟩))
    · rw [← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεQ
        (integral_nonneg fun z => by positivity))
  · have k0 : ∫⁻ z, ‖G z (b z)‖ₑ ^ 2 ≤ K' ^ 2 * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun z => ?_
      rw [← mul_pow]
      exact pow_le_pow_left' (((G z).le_opENorm (b z)).trans
        (mul_le_mul_left (ENNReal.coe_le_coe.2 (g1 z)) _)) 2
    have k1 {C : ℝ≥0} (hC : C ≤ max C₀ C₁) {x : ℝ≥0∞} (hx : x ≤ C * ∫⁻ z, ‖G z (b z)‖ₑ ^ 2) :
        x ≤ (max C₀ C₁ * K' ^ 2 : ℝ≥0) * ∫⁻ z, ‖b z‖ₑ ^ 2 := by
      refine hx.trans ((mul_le_mul' (ENNReal.coe_le_coe.2 hC) k0).trans_eq ?_)
      rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
    obtain ⟨k2, k3⟩ := hC₀ ρ 1 hρ0 continuous_one (by simp) hΦ _ (g4 b hb hbc) fun p h0 hp => by
      obtain ⟨l1, l2⟩ := isSeen_of_ne_zero g3 hp
      have l3 := (hT₂ p).1
      rw [h.isRetraction.eq_self p h0] at l3
      exact one_le_two.trans (hTm p (l3 (by rwa [h0, norm_zero]) l1 ((le_max_right _ _).trans l2))
        (.inl ⟨h0, l1⟩))
    obtain ⟨k4, k5⟩ := hC₁ ρ w hρ0 hw hw1 hΦ₁ _ (g4 b hb hbc) fun p h0 hp => by
      obtain ⟨l1, l2⟩ := isSeen_of_ne_zero g3 hp
      have l3 := (hT₂ p).2
      rw [h₁.isRetraction.eq_self p h0] at l3
      exact one_le_two.trans (hTm p (l3 (by rwa [h0, norm_zero]) l1 ((le_max_right _ _).trans l2))
        (.inr ⟨h0, l1⟩))
    have k6 (p : ℝ × Y) : M₁ p (b (q p)) = Φ₁ p (G (π₁ (foot₁ p)) (b (π₁ (foot₁ p)))) := hM₁ b p
    simp only [k6]
    exact ⟨⟨k2, fun x hx => k1 (le_max_left _ _) (k3 x hx)⟩, k4,
      fun x hx => k1 (le_max_right _ _) (k5 x hx)⟩
  · by_contra! k1
    obtain ⟨k2, k3⟩ := (hMS (.inl hM)).1 (by linarith)
    have k4 : ρ * ‖σ₁ p.1 p.2‖ ≤ r + 1 := by linarith
    exact hp ⟨⟨hsd₁ k4, k3⟩, k4⟩
  · by_contra! k1
    have k4 : ρ * ‖σ₁ p.1 p.2‖ ≤ r + 1 := by linarith
    exact hp ⟨⟨hsd₁ k4, ((hMS (.inr hM)).2 k4).1⟩, k4⟩
  · rw [hq p hp.1.1 hp.1.2, norm_sub_rev]
    exact ((hMS (.inl hM)).2 hp.2).2.1.trans hητ
  · refine (hN.lintegral_core_le hc₁ hC₂ (by positivity : 0 < r + 1) hη (one_pos.trans_le hρ0)
      (by linarith) (by linarith) (M := fun p => M₁ p - M p) (q := q) hS (fun p hp => ?_) hb
      hbc).trans (mul_le_mul_left ((ENNReal.ofReal_le_ofReal hηε).trans_eq
        ENNReal.ofReal_coe_nnreal) _)
    refine ⟨hp.2, hq p hp.1.1 hp.1.2, hp.1.2, ?_⟩
    by_cases h0 : M p = 0 ∧ M₁ p = 0
    · rw [h0.1, h0.2, sub_zero, norm_zero]
      exact ⟨by positivity, fun _ => by positivity⟩
    have l3 := ((hMS (not_and_or.1 h0)).2 hp.2).2.2
    have l4 (z : ℂ) {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) : ‖G z x‖ ≤ K' := by
      simpa only [hx, mul_one] using (G z).le_of_opNorm_le (g1 z) x
    have l5 {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
        ‖(M₁ p - M p) x‖ ≤ C₂ * ρ ∧ (η ≤ ρ * ‖σ₁ p.1 p.2‖ → ‖(M₁ p - M p) x‖ ≤ η * ρ) := by
      have l6 := (G (π (foot p)) - G (π₁ (foot₁ p))).le_of_opNorm_le (g2 _ _) x
      rw [hx, mul_one] at l6
      rw [sub_apply, norm_sub_rev]
      show ‖Φ p (G _ x) - Φ₁ p (G _ x)‖ ≤ _ ∧ (_ → ‖Φ p (G _ x) - Φ₁ p (G _ x)‖ ≤ _)
      rw [hΦ, hΦ₁]
      exact l3 _ _ (l4 _ hx) (l4 _ hx) l6
    exact ⟨ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => (l5 hx).1,
      fun h4 => ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => (l5 hx).2 h4⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The norm in mean square is at most that of a longer field. -/
private theorem pathMean_le_of_lintegral_le {F : Type*} [NormedAddCommGroup F]
    {U : ℝ → Y → SpinorPair} {V : ℝ × Y → F} {x : ℝ} (hx : 0 ≤ x)
    (hV : ∫⁻ p, ‖V p‖ₑ ^ 2 ∂(volume.prod (frameVolume e)) ≤ ENNReal.ofReal x)
    (hU : ∀ p : ℝ × Y, ‖U p.1 p.2‖ ≤ ‖V p‖) : pathMean e U ≤ √x := by
  refine Real.sqrt_le_sqrt ((Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal hx ((lintegral_mono fun p => ?_).trans hV))))
  rw [norm_pow, norm_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ofReal_norm,
    ← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hU p)) 2

/-- **Near lifts have near modes**, up to the gauge transformation `w`. -/
theorem AreNearLifts.exists_pathMean_sub_le
    (hN : AreNearLifts e v v₁ σ σ₁ d d₁ foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H H₁ D D₁)
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ : IsTransverseSection he u v σ)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2)
    (hL : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hL₁ : IsStripLift he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ K W π₁ L₁ L₁' A₁ A₁' C₁)
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j) ∧ tsupport (χ j) ⊆ W j ∧
      ∃ δ > 0, ∀ z ∈ tsupport (χ j), z.re ∈ Icc (α + δ) (β - δ))
    (hχK : ∀ j z, |χ j z| ≤ K ∧ ‖fderiv ℝ (χ j) z‖ ≤ K) (hm : HasBoundedDerivs e m)
    (hmΩ : ∀ t y, 0 < m t y → (t, y) ∈ Ω ∩ Ω₁)
    (hmχ : ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → σ p.1 p.2 = 0 ∧ IsSeen χ π L L' p ∨
      σ₁ p.1 p.2 = 0 ∧ IsSeen χ π₁ L₁ L₁' p → 2 ≤ m p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → Continuous w → (∀ y, ‖w y‖ = 1) →
      (∀ᶠ t in atTop, ∀ y, 0 < m (ς * t) y →
        ‖√(μ (ς * t) y) • vortexSpinor κ f ρ σ B (ς * t) y - spinorSMul (direction he u y) (w y)
          (√(μ₁ (ς * t) y) • vortexSpinor κ f ρ σ₁ B₁ (ς * t) y)‖ ≤ δ * ρ) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let b (z : ℂ) : EuclideanSpace ℂ (Fin n) := .toLp 2 fun j => χ j z • a z j
        let q (y : Y) (V : SpinorPair) : SpinorPair :=
          .toLp 2 (V.fst, spinorSMul (direction he u y) (w y) V.snd)
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y =>
          unitMode he u v κ f σ d foot (fun t y => L (t, y) (b (π (t, y)))) ρ t y -
            q y (unitMode he u v₁ κ f σ₁ d₁ foot₁ (fun t y => L₁ (t, y) (b (π₁ (t, y)))) ρ t y)) ≤
              ε * E ∧
        pathMean e (fun t y =>
          unitComode he u κ f σ d foot (fun t y => L' (t, y) (b (π (t, y)))) ρ t y -
            q y (unitComode he u κ f σ₁ d₁ foot₁ (fun t y => L₁' (t, y) (b (π₁ (t, y)))) ρ t y)) ≤
              ε * E := by
  obtain ⟨ρ₀, δ, hδ, h1⟩ := hN.exists_lintegral_turnedModes_sub_le h h₁ hσ hσ₁ hf hκ hμ hμ₁ hL hL₁
    hχ hχK hm hmΩ hmχ hε
  refine ⟨ρ₀, δ, hδ, fun ρ w hρ hw hw1 hev => ?_⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  obtain ⟨T, hT⟩ := h1 ρ w hρ hw hw1 ⟨ς ^ 2 * |T₀| + 1, fun t y ht => by
    have h2 : ς ≠ 0 := by
      rintro rfl
      norm_num at ht
    have h3 := hT₀ (t / ς) ?_ y
    · rwa [mul_div_cancel₀ _ h2] at h3
    · refine (le_abs_self T₀).trans ?_
      rw [← mul_div_mul_left t ς h2, ← sq, le_div_iff₀ (by positivity)]
      linarith⟩
  refine ⟨T, fun a ha hac haT => ?_⟩
  intro b q E
  have h2 := hT a ha hac haT
  have h3 : 0 ≤ ε ^ 2 * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2) :=
    mul_nonneg (sq_nonneg ε) (integral_nonneg fun z => by positivity)
  have h4 : ε * E =
      √(ε ^ 2 * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  rw [h4]
  have h5 (y : Y) (V : SpinorPair) :
      V = .toLp 2 (V.fst, spinorSMul (direction he u y) ((1 : Y → ℂ) y) V.snd) :=
    pair_ext rfl (by simp [spinorSMul])
  have h6 (V V' : SpinorPair × SpinorPair) : ‖V.1 - V'.1‖ ≤ ‖V - V'‖ ∧ ‖V.2 - V'.2‖ ≤ ‖V - V'‖ :=
    ⟨norm_fst_le (V - V'), norm_snd_le (V - V')⟩
  constructor
  · refine pathMean_le_of_lintegral_le h3 h2 fun p => ?_
    rw [h5 p.2 (unitMode he u v κ f σ d foot _ ρ p.1 p.2)]
    exact (h6 _ _).1.trans' le_rfl
  · refine pathMean_le_of_lintegral_le h3 h2 fun p => ?_
    rw [h5 p.2 (unitComode he u κ f σ d foot _ ρ p.1 p.2)]
    exact (h6 _ _).2.trans' le_rfl

end SeibergWitten.VortexSurface
