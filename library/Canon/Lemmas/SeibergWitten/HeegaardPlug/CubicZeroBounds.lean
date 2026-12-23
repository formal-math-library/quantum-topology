/-
Exact fields near a cubic zero.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.FrameVolumeParametrisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CubicZero
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy

/-!
# Exact fields near a cubic zero

We bound a field from below near a cubic zero, find functions that increase along it, and the volume
of small boxes. The functions and the volumes depend only on the coordinates and on the frame, so
they serve many fields at once.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero.field_bounds`: the components of the field.
* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero.form_eq_zero`: the one-form vanishes there.
* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero.exists_saddle`: functions near the zero.
* `SeibergWitten.HeegaardPlug.ExactField.IsCubicZero.exists_volume_le`: the volume of boxes.
-/

open Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

private theorem hasFDerivAt_smoothNorm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) {d : ℝ} (hd : 0 < d) (p : E) :
    HasFDerivAt (fun p => smoothNorm d (l p) - d) ((l p / smoothNorm d (l p)) • l) p := by
  refine (((hasFDerivAt_smoothNorm hd (l p)).comp p l.hasFDerivAt).sub_const d).congr_fderiv ?_
  ext v
  change (smoothNorm d (l p))⁻¹ * ⟪l p, l v⟫ = l p / smoothNorm d (l p) * l v
  rw [div_eq_inv_mul, mul_assoc]
  congr 1
  simp [mul_comm]

private theorem abs_smoothNorm_sub_le {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |smoothNorm d x - d| ≤ |x| := by
  rw [abs_of_nonneg (sub_nonneg.2 (le_smoothNorm hd x)), sub_le_iff_le_add]
  exact smoothNorm_le hd x

private theorem abs_div_smoothNorm_le {d : ℝ} (hd : 0 < d) (x : ℝ) : |x / smoothNorm d x| ≤ 1 := by
  have h1 := hd.trans_le (le_smoothNorm hd x)
  rw [abs_div, abs_of_pos h1, div_le_one h1]
  exact norm_le_smoothNorm x

private theorem sub_le_mul_div {d : ℝ} (hd : 0 < d) (x : ℝ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    max 0 (k * |x| - d) ≤ x / smoothNorm d x * (k * x) := by
  have h1 := hd.trans_le (le_smoothNorm hd x)
  have h2 := sub_le_norm_sq_div hd x
  have h3 : x / smoothNorm d x * (k * x) = k * (‖x‖ ^ 2 / smoothNorm d x) := by
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [h3, ← Real.norm_eq_abs]
  refine max_le (mul_nonneg hk.1 (by positivity)) ?_
  linarith [mul_le_mul_of_nonneg_left h2 hk.1, mul_le_mul_of_nonneg_right hk.2 hd.le]

/-- Functions with small support that increase along the fields `(k x, k' y, -k'' z)`. -/
private theorem exists_axes_saddle {r : ℝ} (hr : 0 < r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ δ > 0, ∃ φ : ℂ × ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧ (∀ p ∉ closedBall (0 : ℂ × ℝ) r, φ p = 0) ∧
      (∀ p v, |fderiv ℝ φ p v| ≤ B * ‖v‖) ∧
      ∀ p ∈ ball (0 : ℂ × ℝ) (r / 2), ∀ k ∈ Icc (0 : Fin 3 → ℝ) 1,
        max 0 (k 0 * |p.1.re| + k 1 * |p.1.im| + k 2 * |p.2| - δ) ≤
          fderiv ℝ φ p (⟨k 0 * p.1.re, k 1 * p.1.im⟩, -(k 2 * p.2)) := by
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨B, hB⟩ := (continuous_norm.smul (hχ.continuous_fderiv
    (by simp))).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ).smul_left
  refine ⟨3 + 3 * |B|, by positivity, fun δ hδ => ?_⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, 3 * d = δ := ⟨δ / 3, by positivity, by ring⟩
  let l : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let m : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let n : ℂ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℂ ℝ
  have hl (p : ℂ × ℝ) : |l p| ≤ ‖p‖ := (Complex.abs_re_le_norm _).trans (norm_fst_le p)
  have hm (p : ℂ × ℝ) : |m p| ≤ ‖p‖ := (Complex.abs_im_le_norm _).trans (norm_fst_le p)
  have hn (p : ℂ × ℝ) : |n p| ≤ ‖p‖ := norm_snd_le p
  let u (p : ℂ × ℝ) : ℝ := smoothNorm d (l p) - d + (smoothNorm d (m p) - d) -
    (smoothNorm d (n p) - d)
  have hu (p : ℂ × ℝ) : |u p| ≤ 3 * ‖p‖ := by
    have h1 := abs_sub (smoothNorm d (l p) - d + (smoothNorm d (m p) - d)) (smoothNorm d (n p) - d)
    have h2 := abs_add_le (smoothNorm d (l p) - d) (smoothNorm d (m p) - d)
    linarith [abs_smoothNorm_sub_le hd (l p), abs_smoothNorm_sub_le hd (m p),
      abs_smoothNorm_sub_le hd (n p), hl p, hm p, hn p]
  have h1 (p v : ℂ × ℝ) : fderiv ℝ (fun p => χ p * u p) p v =
      χ p * (l p / smoothNorm d (l p) * l v + m p / smoothNorm d (m p) * m v -
        n p / smoothNorm d (n p) * n v) + u p * fderiv ℝ χ p v := by
    have h2 := ((hasFDerivAt_smoothNorm_comp l hd p).add (hasFDerivAt_smoothNorm_comp m hd p)).sub
      (hasFDerivAt_smoothNorm_comp n hd p)
    exact congrArg (fun A => A v) ((hχ.differentiable (by simp) p).hasFDerivAt.fun_mul h2).fderiv
  refine ⟨fun p => χ p * u p, hχ.mul ?_, fun p hp => ?_, fun p v => ?_, fun p hp k hk => ?_⟩
  · have h2 (l : ℂ × ℝ →L[ℝ] ℝ) : ContDiff ℝ ∞ fun p => smoothNorm d (l p) - d :=
      (((l.contDiff.norm_sq ℝ).add contDiff_const).sqrt fun p => by positivity).sub contDiff_const
    exact ((h2 l).add (h2 m)).sub (h2 n)
  · have h4 : p ∉ Function.support χ := by
      rw [χ.support_eq]
      exact fun h => hp (ball_subset_closedBall h)
    exact mul_eq_zero_of_left (Function.notMem_support.1 h4) _
  · have h2 : |u p * fderiv ℝ χ p v| ≤ 3 * |B| * ‖v‖ := by
      have h3 : ‖p‖ * ‖fderiv ℝ χ p‖ ≤ |B| := by
        refine le_trans (le_of_eq ?_) ((hB p).trans (le_abs_self B))
        rw [Pi.smul_apply', norm_smul, norm_norm]
      rw [abs_mul]
      calc |u p| * |fderiv ℝ χ p v| ≤ 3 * ‖p‖ * (‖fderiv ℝ χ p‖ * ‖v‖) :=
            mul_le_mul (hu p) ((fderiv ℝ χ p).le_opNorm v) (abs_nonneg _) (by positivity)
        _ = 3 * (‖p‖ * ‖fderiv ℝ χ p‖) * ‖v‖ := by ring
        _ ≤ _ := by gcongr
    have h3 {x y : ℝ} (h : |y| ≤ ‖v‖) : |x / smoothNorm d x * y| ≤ ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg y) (abs_div_smoothNorm_le hd x)).trans h
    have h4 : |l p / smoothNorm d (l p) * l v + m p / smoothNorm d (m p) * m v -
        n p / smoothNorm d (n p) * n v| ≤ 3 * ‖v‖ := by
      refine (abs_sub _ _).trans ?_
      linarith [abs_add_le (l p / smoothNorm d (l p) * l v) (m p / smoothNorm d (m p) * m v),
        h3 (x := l p) (hl v), h3 (x := m p) (hm v), h3 (x := n p) (hn v)]
    rw [h1, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans h4
  · have h2 := χ.eventuallyEq_one_of_mem_ball hp
    have h3 (i : Fin 3) : k i ∈ Icc (0 : ℝ) 1 := ⟨hk.1 i, hk.2 i⟩
    have h4 := sub_le_mul_div hd p.1.re (h3 0)
    have h5 := sub_le_mul_div hd p.1.im (h3 1)
    have h6 := sub_le_mul_div hd p.2 (h3 2)
    have h7 : fderiv ℝ (fun p => χ p * u p) p (⟨k 0 * p.1.re, k 1 * p.1.im⟩, -(k 2 * p.2)) =
        p.1.re / smoothNorm d p.1.re * (k 0 * p.1.re) + p.1.im / smoothNorm d p.1.im *
          (k 1 * p.1.im) + p.2 / smoothNorm d p.2 * (k 2 * p.2) := by
      rw [h1, h2.fderiv_eq, h2.self_of_nhds]
      simp [l, m, n]
    rw [max_le_iff] at h4 h5 h6
    rw [h7]
    exact max_le (by linarith [h4.1, h5.1, h6.1]) (by linarith [h4.2, h5.2, h6.2])

/-- Space as a plane and a line. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t => (⟨t 0, t 1⟩, t 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun s t => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      left_inv := fun t => by ext l; fin_cases l <;> simp
      right_inv := fun _ => rfl }

private theorem isClosed_box (α : Fin 3 → ℝ) :
    IsClosed {p : ℂ × ℝ | |p.1.re| ≤ α 0 ∧ |p.1.im| ≤ α 1 ∧ |p.2| ≤ α 2} := by
  have h1 {g : ℂ × ℝ → ℝ} (hg : Continuous g) (i : Fin 3) : IsClosed {p | |g p| ≤ α i} :=
    isClosed_le hg.abs continuous_const
  exact (h1 (Complex.continuous_re.comp continuous_fst) 0).inter
    ((h1 (Complex.continuous_im.comp continuous_fst) 1).inter (h1 continuous_snd 2))

private theorem volume_preimage_box (α : Fin 3 → ℝ) :
    volume (planeEquiv ⁻¹' {p | |p.1.re| ≤ α 0 ∧ |p.1.im| ≤ α 1 ∧ |p.2| ≤ α 2}) =
      ∏ i, ENNReal.ofReal (2 * α i) := by
  have h1 : planeEquiv ⁻¹' {p | |p.1.re| ≤ α 0 ∧ |p.1.im| ≤ α 1 ∧ |p.2| ≤ α 2} =
      WithLp.ofLp ⁻¹' Icc (-α) α := by
    ext t
    have h2 : (|t 0| ≤ α 0 ∧ |t 1| ≤ α 1 ∧ |t 2| ≤ α 2) ↔ ∀ i, |t i| ≤ α i := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      rfl
    refine h2.trans ?_
    rw [mem_preimage, mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
    exact forall_congr' fun i => abs_le
  rw [h1, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, sub_neg_eq_add, two_mul]

namespace ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The field near the zero. -/
theorem IsCubicZero.field_bounds {F : ExactField o} {σ ρ c s r : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hσ : |σ| = 1) (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : F.IsCubicZero σ ρ ((1 - s) / 2) (s * c) f) (hr : 12 * c * r ^ 2 ≤ 1) {p : ℂ × ℝ}
    (hp : p ∈ f.source) (hpr : p ∈ closedBall 0 r) :
    (∃ k ∈ Icc (0 : Fin 3 → ℝ) 1,
      F.field (f p) = σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) ∧
      c * |p.1.re| ^ 3 ≤ √(F.field (f p) ⬝ᵥ F.field (f p)) ∧
      |p.1.im| ≤ 4 * √(F.field (f p) ⬝ᵥ F.field (f p)) ∧
      |p.2| ≤ √(F.field (f p) ⬝ᵥ F.field (f p)) := by
  have h1 : c * p.1.re ^ 2 ≤ 1 / 12 := by
    have h2 : |p.1.re| ≤ r := (Complex.abs_re_le_norm _).trans
      ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hpr))
    have h3 := mul_le_mul_of_nonneg_left (sq_le_sq₀ (abs_nonneg p.1.re)
      ((abs_nonneg _).trans h2) |>.2 h2) hc.le
    rw [sq_abs] at h3
    linarith
  have h0 : 0 ≤ c * p.1.re ^ 2 := by positivity
  have hs0 := hs.1
  have hs1 := hs.2
  obtain ⟨k₀, h2⟩ : ∃ k₀, k₀ = (1 - s) / 2 + s * (c * p.1.re ^ 2) := ⟨_, rfl⟩
  obtain ⟨k₁, h3⟩ : ∃ k₁, k₁ = 1 - (1 - s) / 2 - 3 * (s * (c * p.1.re ^ 2)) := ⟨_, rfl⟩
  have hk0 : c * p.1.re ^ 2 ≤ k₀ := by nlinarith
  have hk1 : 1 / 4 ≤ k₁ := by nlinarith
  have h4 : F.field (f p) = σ • ![k₀ * p.1.re, k₁ * p.1.im, -(1 * p.2)] := by
    rw [hf.field_apply p hp]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    · change (1 - s) / 2 * p.1.re + s * c * p.1.re ^ 3 = k₀ * p.1.re
      rw [h2]
      ring
    · change (1 - (1 - s) / 2 - 3 * (s * c) * p.1.re ^ 2) * p.1.im = k₁ * p.1.im
      rw [h3]
      ring
    · exact congrArg Neg.neg (one_mul p.2).symm
  have h5 (i : Fin 3) : |F.field (f p) i| ≤ √(F.field (f p) ⬝ᵥ F.field (f p)) := by
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => F.field (f p) i * F.field (f p) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h6 (i : Fin 3) : |F.field (f p) i| =
      |(![k₀ * p.1.re, k₁ * p.1.im, -(1 * p.2)] : Fin 3 → ℝ) i| := by
    rw [h4, Pi.smul_apply, smul_eq_mul, abs_mul, hσ, one_mul]
  refine ⟨⟨![k₀, k₁, 1], ⟨fun i => ?_, fun i => ?_⟩, h4⟩, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [h0.trans hk0, by change 0 ≤ k₁; linarith, zero_le_one]
  · fin_cases i
    · change k₀ ≤ 1
      nlinarith
    · change k₁ ≤ 1
      nlinarith [mul_nonneg hs0 h0]
    · exact le_rfl
  · refine le_trans ?_ (h5 0)
    rw [h6]
    change c * |p.1.re| ^ 3 ≤ |k₀ * p.1.re|
    rw [abs_mul, abs_of_nonneg (h0.trans hk0), pow_succ, sq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk0 (abs_nonneg _)
  · have h7 := (h6 1).ge.trans (h5 1)
    change |k₁ * p.1.im| ≤ _ at h7
    rw [abs_mul, abs_of_pos (by linarith)] at h7
    nlinarith [abs_nonneg p.1.im]
  · have h7 := (h6 2).ge.trans (h5 2)
    change |-(1 * p.2)| ≤ _ at h7
    rwa [abs_neg, one_mul] at h7

/-- The zero is isolated. -/
theorem IsCubicZero.eq_zero {F : ExactField o} {σ ρ c s r : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hσ : |σ| = 1) (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : F.IsCubicZero σ ρ ((1 - s) / 2) (s * c) f) (hr : 12 * c * r ^ 2 ≤ 1) {p : ℂ × ℝ}
    (hp : p ∈ f.source) (hpr : p ∈ closedBall 0 r) (h : F.field (f p) = 0) : p = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := hf.field_bounds hσ hc hs hr hp hpr
  rw [h, dotProduct_zero, Real.sqrt_zero] at h1 h2 h3
  rw [mul_zero] at h2
  have h4 : |p.1.re| = 0 := by
    by_contra h4
    have := (abs_nonneg p.1.re).lt_of_ne' h4
    exact h1.not_gt (by positivity)
  exact Prod.ext (Complex.ext (abs_eq_zero.1 h4) (abs_nonpos_iff.1 h2)) (abs_nonpos_iff.1 h3)

/-- The field vanishes at the zero. -/
theorem IsCubicZero.field_zero {F : ExactField o} {σ ρ a c : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsCubicZero σ ρ a c f) : F.field (f 0) = 0 := by
  rw [hf.field_apply 0 hf.zero_mem]
  ext i
  fin_cases i <;> simp

/-- The one-form vanishes at a cubic zero, if it is nowhere negative on the field. -/
theorem IsCubicZero.form_eq_zero {F : ExactField o} {σ ρ a c : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsCubicZero σ ρ a c f) (hσ : |σ| = 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hc : 0 ≤ c) (hac : 0 < a + c) (hd : ∀ x, 0 ≤ F.density x) :
    F.form (f 0) = 0 := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have h1 (k : Fin 3) : F.form (f 0) ![F.frame k (f 0)] = 0 := by
    -- on the axis with the direction `e` only one component of the field is not zero
    let e : ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)] k
    let h (t : ℝ) : ℝ :=
      σ * (![1, 1, -1] : Fin 3 → ℝ) k * F.form (f (t • e)) ![F.frame k (f (t • e))]
    have h2 : ContinuousAt (fun t : ℝ => f (t • e)) 0 :=
      ContinuousAt.comp (g := f) (by rw [zero_smul]; exact f.continuousAt hf.zero_mem) (by fun_prop)
    have h3 : Tendsto h (𝓝 0) (𝓝 (h 0)) :=
      ContinuousAt.const_mul ((F.continuous_form_frame k).continuousAt.comp h2) _
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t * h t := by
      have h5 : ∀ᶠ t : ℝ in 𝓝 0, t • e ∈ f.source :=
        (show Continuous fun t : ℝ => t • e by fun_prop).continuousAt.eventually_mem
          (by rw [zero_smul]; exact f.open_source.mem_nhds hf.zero_mem)
      filter_upwards [h5] with t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [zero_mul]
      have h6 := hd (f (t • e))
      rw [density, F.form_vector, hf.field_apply _ ht, Fin.sum_univ_three] at h6
      have h7 : 0 < a + c * t ^ 2 := by
        rcases ha.eq_or_lt with rfl | ha
        · rw [zero_add] at hac ⊢
          positivity
        · positivity
      have h8 : 0 < 1 - a := sub_pos.2 ha1
      refine nonneg_of_mul_nonneg_right (b := t * h t) ?_
        (show 0 < (![a + c * t ^ 2, 1 - a, 1] : Fin 3 → ℝ) k by fin_cases k <;> simp [h7, h8])
      refine h6.trans_eq ?_
      fin_cases k <;> simp [h, e] <;> ring
    have h5 : h 0 = 0 := by
      refine le_antisymm (le_of_tendsto (h3.mono_left nhdsWithin_le_nhds : Tendsto h (𝓝[<] 0) _) ?_)
        (ge_of_tendsto (h3.mono_left nhdsWithin_le_nhds : Tendsto h (𝓝[>] 0) _) ?_)
      · filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        exact nonpos_of_mul_nonneg_right ht ht0
      · filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        exact nonneg_of_mul_nonneg_right ht ht0
    have h6 : σ * (![1, 1, -1] : Fin 3 → ℝ) k ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one hσ2) (by fin_cases k <;> simp)
    have h7 := (mul_eq_zero.1 h5).resolve_left h6
    rwa [zero_smul] at h7
  ext v
  have h3 : v = fun _ => F.vector (F.coord (f 0) (v 0)) (f 0) :=
    funext fun i => by rw [Subsingleton.elim i 0, F.vector_coord]
  rw [h3, F.form_vector]
  exact Finset.sum_eq_zero fun k _ => by rw [h1, mul_zero]

private theorem sqrt_dotProduct_le {σ : ℝ} (hσ : |σ| = 1) (k : Fin 3 → ℝ) (hk : 0 ≤ k) (p : ℂ × ℝ) :
    √((σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) ⬝ᵥ
      (σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)])) ≤
      k 0 * |p.1.re| + k 1 * |p.1.im| + k 2 * |p.2| := by
  have h1 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have h2 (i : Fin 3) : 0 ≤ k i := hk i
  have h3 := mul_nonneg (h2 0) (abs_nonneg p.1.re)
  have h4 := mul_nonneg (h2 1) (abs_nonneg p.1.im)
  have h5 := mul_nonneg (h2 2) (abs_nonneg p.2)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h6 : (σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) ⬝ᵥ
      (σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) =
      (k 0 * |p.1.re|) ^ 2 + (k 1 * |p.1.im|) ^ 2 + (k 2 * |p.2|) ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, Matrix.vec3_dotProduct']
    simp only [smul_eq_mul, mul_pow, sq_abs]
    linear_combination ((k 0 * p.1.re) ^ 2 + (k 1 * p.1.im) ^ 2 + (k 2 * p.2) ^ 2) * h1
  rw [h6]
  nlinarith [mul_nonneg h3 h4, mul_nonneg h3 h5, mul_nonneg h4 h5]

/-- Functions near the zero that increase along all fields with such components. The bound of their
derivatives does not depend on the error. -/
theorem IsCubicZero.exists_saddle [T2Space M] {F : ExactField o} {σ ρ a c r : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsCubicZero σ ρ a c f) (hσ : |σ| = 1)
    (hρ : 0 < ρ) (hr : 0 < r) (hrf : closedBall 0 r ⊆ f.source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ > 0, ∃ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ x v, |F.dirDeriv φ x v| ≤ B * √(v ⬝ᵥ v)) ∧
      (∀ x ∉ f '' closedBall 0 r, ∀ v, F.dirDeriv φ x v = 0) ∧
      ∀ p ∈ ball (0 : ℂ × ℝ) (r / 2), ∀ k ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ v,
        v = σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)] →
          max 0 (√(v ⬝ᵥ v) - δ) ≤ F.dirDeriv φ (f p) v := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨B, hB0, hB⟩ := exists_axes_saddle hr
  refine ⟨B, hB0, fun δ hδ => ?_⟩
  obtain ⟨φ, hφ, h0, h1, h2⟩ := hB δ hδ
  have h0' : ∀ p ∉ closedBall (0 : ℂ × ℝ) r, ρ * σ * φ p = 0 := fun p hp => by
    rw [h0 p hp, mul_zero]
  set ψ := f.target.indicator ((fun p => ρ * σ * φ p) ∘ f.symm)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ := contMDiff_indicator (isCompact_closedBall _ _) hrf h0'
    hf.isSmoothChart (contDiff_const.mul hφ)
  have hz {x : M} (hx : x ∉ f '' closedBall 0 r) (v : Fin 3 → ℝ) : F.dirDeriv ψ x v = 0 := by
    rw [dirDeriv, (indicator_eventuallyEq (isCompact_closedBall _ _) hrf h0' hx).mfderiv_eq]
    exact F.dirDeriv_zero x v
  have hd {p : ℂ × ℝ} (hp : p ∈ f.source) (v : Fin 3 → ℝ) : F.dirDeriv ψ (f p) v =
      σ * fderiv ℝ φ p (⟨v 0, v 1⟩, v 2) := by
    have h3 : ψ ∘ f =ᶠ[𝓝 p] fun p => ρ * σ * φ p := by
      filter_upwards [f.open_source.mem_nhds hp] with q hq
      refine (indicator_of_mem (f.map_source hq) _).trans ?_
      rw [Function.comp_apply, f.left_inv hq]
    have h4 := mfderiv_comp p (hψ.mdifferentiableAt (by simp) (x := f p))
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp)
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, fderiv_const_mul (hφ.differentiable (by simp) p)] at h4
    have h5 : F.vector v (f p) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (ρ⁻¹ • ((⟨v 0, v 1⟩, v 2) : ℂ × ℝ)) := by
      rw [hf.mfderiv_apply p hp]
      refine congrArg (F.vector · (f p)) (funext fun k => ?_)
      fin_cases k <;> simp [hρ.ne']
    rw [dirDeriv, h5]
    refine (congrArg (fun A => A (ρ⁻¹ • ((⟨v 0, v 1⟩, v 2) : ℂ × ℝ))) h4).symm.trans ?_
    change ρ * σ * fderiv ℝ φ p (ρ⁻¹ • (⟨v 0, v 1⟩, v 2)) = _
    rw [map_smul, smul_eq_mul]
    field_simp
  refine ⟨ψ, hψ, fun x v => ?_, fun x hx v => hz hx v, ?_⟩
  · by_cases hx : x ∈ f '' closedBall 0 r
    · obtain ⟨p, hp, rfl⟩ := hx
      have h3 : ‖((⟨v 0, v 1⟩, v 2) : ℂ × ℝ)‖ ≤ √(v ⬝ᵥ v) := by
        rw [Matrix.vec3_dotProduct]
        refine max_le ?_ (Real.abs_le_sqrt ?_)
        · rw [Complex.norm_def, Complex.normSq_mk]
          exact Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg (v 2)])
        · nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
      rw [hd (hrf hp), abs_mul, hσ, one_mul]
      exact (h1 p _).trans (mul_le_mul_of_nonneg_left h3 hB0)
    · rw [hz hx, abs_zero]
      positivity
  · rintro p hp k hk v rfl
    have h3 : p ∈ f.source :=
      hrf (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le)) hp)
    have h4 : ((⟨(σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) 0,
        (σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) 1⟩,
        (σ • ![k 0 * p.1.re, k 1 * p.1.im, -(k 2 * p.2)]) 2) : ℂ × ℝ) =
        σ • (⟨k 0 * p.1.re, k 1 * p.1.im⟩, -(k 2 * p.2)) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    rw [hd h3, h4, map_smul, smul_eq_mul, ← mul_assoc, hσ2, one_mul]
    exact (max_le_max_left 0 (sub_le_sub_right (sqrt_dotProduct_le hσ k hk.1 p) δ)).trans
      (h2 p hp k hk)

/-- The volume of thin boxes near the zero. -/
theorem IsCubicZero.exists_volume_le [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {F : ExactField o} {σ ρ a c r : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsCubicZero σ ρ a c f) (hρ : 0 < ρ) (hr : 0 < r) (hrf : closedBall 0 r ⊆
      f.source ∩ f ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f 0)).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : Fin 3 → ℝ, 0 ≤ α → frameVolume F.frame
      (f '' (closedBall 0 r ∩ {p | |p.1.re| ≤ α 0 ∧ |p.1.im| ≤ α 1 ∧ |p.2| ≤ α 2})) ≤
        ENNReal.ofReal (C * ∏ i, α i) := by
  set L := planeEquiv
  let g : EuclideanSpace ℝ (Fin 3) → M := fun t => f (L t)
  let v (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
    L.symm (ρ⁻¹ • (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) k)
  set S : Set (ℂ × ℝ) := f.source ∩ f ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f 0)).source
  have hvol {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKS : K ⊆ S) : frameVolume F.frame (f '' K) =
      (volume (parallelepiped v))⁻¹ * volume (L ⁻¹' K) := by
    have hKL : IsCompact (L ⁻¹' K) := L.toHomeomorph.isCompact_preimage.2 hK
    have h0 : f '' K = g '' (L ⁻¹' K) := by
      rw [← image_image f L, image_preimage_eq _ L.surjective]
    have hd {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ L ⁻¹' K) :=
      hf.isSmoothChart.mdifferentiable.mdifferentiableAt (hKS ht).1
    have hg {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ L ⁻¹' K) : mfderiv (𝓡 3) (𝓡 3) g t =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (L t)).comp (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) :=
      (mfderiv_comp t (hd ht) L.differentiableAt.mdifferentiableAt).trans
        (congrArg _ (mfderiv_eq_fderiv.trans L.fderiv))
    rw [h0, ← smul_eq_mul, ← Measure.smul_apply, ← frameVolume_vectorSpace_const volume v]
    refine frameVolume_image_of_mfderiv F.frame v (f 0) hKL.measurableSet
      (h0 ▸ (hK.image_of_continuousOn (f.continuousOn.mono fun t ht => (hKS ht).1)).measurableSet)
      (fun t ht t' ht' h => L.injective (f.injOn (hKS ht).1 (hKS ht').1 h))
      (image_subset_iff.2 fun t ht => (hKS ht).2)
      (fun t ht => (hd ht).comp t L.differentiableAt.mdifferentiableAt) (fun t ht => ?_)
      fun t ht i => ?_
    · rw [hg ht]
      exact (hf.isSmoothChart.mdifferentiable.mfderiv_injective (hKS ht).1).comp L.injective
    · rw [hg ht]
      refine Eq.trans ?_ (hf.mfderiv_apply (L t) (hKS ht).1 (L (v i))).symm
      have h1 : ![ρ * (L (v i)).1.re, ρ * (L (v i)).1.im, ρ * (L (v i)).2] = Pi.single i 1 := by
        simp only [v, L.apply_symm_apply]
        ext k
        fin_cases i <;> fin_cases k <;> simp [hρ.ne']
      have h2 : F.vector (Pi.single i 1) (f (L t)) = F.frame i (f (L t)) := by
        refine (Fintype.sum_eq_single i fun k hk => ?_).trans ?_
        · rw [Pi.single_eq_of_ne hk]
          exact zero_smul ℝ (F.frame k (f (L t)))
        · rw [Pi.single_eq_same]
          exact one_smul ℝ (F.frame i (f (L t)))
      exact (h1 ▸ h2).symm
  have hA : (volume (parallelepiped v))⁻¹ ≠ ⊤ := by
    have := isLocallyFiniteMeasure_frameVolume F.isFrame
    have h1 : frameVolume F.frame (f '' closedBall 0 r) < ⊤ :=
      ((isCompact_closedBall 0 r).image_of_continuousOn (f.continuousOn.mono
        fun t ht => (hrf ht).1)).measure_lt_top
    rw [hvol (isCompact_closedBall 0 r) hrf] at h1
    refine (ENNReal.lt_top_of_mul_ne_top_left h1.ne ?_).ne
    exact (Measure.measure_pos_of_mem_nhds volume (L.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact closedBall_mem_nhds 0 hr))).ne'
  refine ⟨(volume (parallelepiped v))⁻¹.toReal * 8, by positivity, fun α hα => ?_⟩
  rw [hvol ((isCompact_closedBall 0 r).inter_right (isClosed_box α)) (inter_subset_left.trans hrf),
    mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
  refine mul_le_mul_right ((measure_mono (preimage_mono inter_subset_right)).trans_eq ?_) _
  rw [volume_preimage_box, ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg two_pos.le (hα i),
    Finset.prod_mul_distrib]
  norm_num

end ExactField

end SeibergWitten.HeegaardPlug
