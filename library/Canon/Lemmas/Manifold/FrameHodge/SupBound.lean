/-
Bounds of one-forms with small divergence and curl.
-/
import Canon.Lemmas.Manifold.FrameHodge.BallMean
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# One-forms with small divergence and curl

On a closed three-manifold with a frame a one-form `a` is bounded, on every small scale `s`, by its
distance from the differential of a function `f`, by `f / s` and by `s` times the form, its
divergence and its exterior derivative.  No bound of other derivatives of `a` is needed.

## Main results

* `Manifold.FrameHodge.exists_abs_le_of_scale`: the bound on the scale `s`.
* `Manifold.FrameHodge.exists_abs_le_of_codifferential_of_frameCurl`: the bound on the scale `1 / ρ`
  for large `ρ`.
-/

open FarTopology.InstantonClosed InstantonFloer.Closed MeasureTheory Quaternion Set
open SeibergWitten (imQCLM)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A frame is positive for an orientation. -/
theorem exists_orientedFrame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (o : Manifold.Orientation (𝓡 3) Y) (F : OrientedFrame o), F.toFun = e :=
  ⟨⟨_, Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
    (fun x => he.toBasisAt (mem_univ x)) fun i => by
      simpa using (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous⟩,
    ⟨e, he, fun _ => rfl⟩, rfl⟩

/-- The signature operator and the multiplication by a quaternion on the right. -/
theorem signature_mul_const (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {q : Y → ℍ[ℝ]} {x : Y} (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x) (w : ℍ[ℝ]) :
    signature he (fun y => q y * w) x =
      (signature he q x - zeroOrder he x (q x)) * w + zeroOrder he x (q x * w) := by
  have h (i : Fin 3) : frameDeriv e i (fun y => q y * w) x = frameDeriv e i q x * w :=
    frameDeriv_clm_apply e i ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip w) hq
  simp only [signature, signatureAt_apply, h, unitMul_apply, add_sub_cancel_right, Finset.sum_mul,
    mul_assoc]

/-- The norm of a quaternion with bounded coordinates. -/
theorem norm_mk_le {g : ℝ} {v : Fin 3 → ℝ} {R : ℝ} (hg : |g| ≤ R) (hv : ∀ i, |v i| ≤ R) :
    ‖mk g v‖ ≤ 2 * R := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans hg)),
    ← real_inner_self_eq_norm_sq, inner_mk, Fin.sum_univ_three]
  have h1 := sq_le_sq' (abs_le.1 hg).1 (abs_le.1 hg).2
  have h2 (i : Fin 3) := sq_le_sq' (abs_le.1 (hv i)).1 (abs_le.1 (hv i)).2
  linarith [h2 0, h2 1, h2 2]

variable [T2Space Y] [CompactSpace Y]

/-- **One-forms on a small scale.** -/
theorem exists_abs_le_of_scale (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (b : Y → Fin 3 → ℝ) (f : Y → ℝ) (A B₀ B₁ K s : ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → 0 < s → s ≤ r →
      (∀ y, |f y| ≤ B₀ ∧ |codifferential he (fun k x => b x k) y| ≤ K ∧ ∀ k, |b y k| ≤ A ∧
        |b y k - frameDeriv e k f y| ≤ B₁ ∧ |frameCurl he (fun l x => b x l) k y| ≤ K) →
      ∀ y k, |b y k| ≤ C * (B₁ + B₀ / s + (K + A) * s) := by
  borelize Y
  obtain ⟨o, F, rfl⟩ := exists_orientedFrame he
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume F.toFun) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨C, r, c, hC, hr, hc, hD⟩ := exists_isSquareDistance F (f := fun _ _ => F)
    (fun a b => (contMDiff_frameMatrix he he a b).comp contMDiff_snd) 0 0 0 0
  obtain ⟨a, ha0, ha⟩ := exists_abs_deriv_radialCutoff_le
  obtain ⟨Z, hZ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := zeroOrder he)
    (contMDiff_zeroOrder he).1.continuous.continuousOn
  obtain ⟨d, hd⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x k => frameDivergence he k x)
    (continuous_pi fun k => continuous_frameDivergence he k).continuousOn
  refine ⟨8 / c * (C * (1 + a * (2 + C) + |d|) + (2 + C) * (1 + a) * C * (4 + 4 * |Z|)) + 1,
    min r 1, by positivity, by positivity, fun b f A B₀ B₁ K s hb hf hs hsr h y k => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ((h y).2.2 0).1
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (h y).2.1
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (h y).1
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans ((h y).2.2 0).2.1
  have hs1 : s ≤ 1 := hsr.trans (min_le_right r 1)
  obtain ⟨D, hD⟩ := hD 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, le_rfl⟩ y
  replace hD := hD.mono le_rfl (by positivity) (min_le_left r 1) le_rfl
  -- the function whose real part is the component, up to the sign
  obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, |t| = 1 ∧ t * b y k = |b y k| := by
    rcases le_total 0 (b y k) with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let w : ℍ[ℝ] := -t • unit k
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, ht1, one_mul,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_eq_coord]
    fin_cases k <;> simp [reCoord_apply, imCoord_apply, unit, SeibergWitten.imQ_re,
      SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK, Fin.sum_univ_three]
  let q (x : Y) : ℍ[ℝ] := imQCLM (b x) * w
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip w).contMDiff.comp (contMDiff_imQCLM hb)
  have hqr (x : Y) : reCoord (q x) = t * b x k := by
    simp only [q, w, imQCLM_eq_mk]
    fin_cases k <;> simp [reCoord_apply, mk, unit, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
      SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  have hbA (x : Y) : ‖imQCLM (b x)‖ ≤ 2 * A := by
    rw [imQCLM_eq_mk]
    exact norm_mk_le (by simpa using hA0) fun i => ((h x).2.2 i).1
  have hA (x : Y) : ‖q x‖ ≤ 2 * A := by
    rw [norm_mul, hw, mul_one]
    exact hbA x
  have hK (x : Y) : ‖signature he q x‖ ≤ 2 * K + 4 * |Z| * A := by
    have h1 {p : ℍ[ℝ]} (hp : ‖p‖ ≤ 2 * A) : ‖zeroOrder he x p‖ ≤ |Z| * (2 * A) :=
      ((zeroOrder he x).le_opNorm _).trans (mul_le_mul
        ((hZ x (mem_univ x)).trans (le_abs_self Z)) hp (norm_nonneg _) (abs_nonneg Z))
    have h2 : ‖signature he (fun x => imQCLM (b x)) x‖ ≤ 2 * K := by
      rw [signature_imQCLM he (hb.mdifferentiableAt (by simp))]
      exact norm_mk_le (h x).2.1 fun i => ((h x).2.2 i).2.2
    rw [signature_mul_const he ((contMDiff_imQCLM hb).mdifferentiableAt (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hw, mul_one]
    linarith [norm_sub_le (signature he (fun x => imQCLM (b x)) x) (zeroOrder he x (imQCLM (b x))),
      h1 (hbA x), h1 (hA x)]
  have key := reCoord_le_of_isSquareDistance hD hC hs hsr (min_le_right r 1) (fun x => (ha x).1) hq
    hK hA (by rw [hqr, ht]; exact abs_nonneg _)
  simp only [hqr, ht] at key
  -- the mean of the component, by integration by parts
  let χ (x : Y) : ℝ := radialCutoff (D x / s ^ 2)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ :=
    contDiff_radialCutoff.comp_contMDiff (hD.smooth.div_const _)
  have hχ1 (x : Y) : frameDeriv F.toFun k χ x =
      deriv radialCutoff (D x / s ^ 2) / s ^ 2 * frameDeriv F.toFun k D x :=
    frameDeriv_comp_hasDerivAt F k (hasDerivAt_radialCutoff_div s (D x))
      (hD.smooth.mdifferentiableAt (by simp))
  let T (x : Y) : ℝ := t * (χ x * (b x k - frameDeriv F.toFun k f x) -
    (frameDeriv F.toFun k χ x + frameDivergence he k x * χ x) * f x)
  have h1 : ∫ x, χ x * (t * b x k) ∂frameVolume F.toFun = ∫ x, T x ∂frameVolume F.toFun := by
    have h2 := integral_frameDeriv_add_frameDivergence_smul he k (h := fun x => χ x * f x)
      ((hχ.mul hf).of_le (by simp)) (.of_compactSpace _)
    simp only [frameDeriv_fun_mul F.toFun k (hχ.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), smul_eq_mul] at h2
    have hfk := (contMDiff_frameDeriv (F.contMDiff_toFun k) hf).continuous
    have hχk := (contMDiff_frameDeriv (F.contMDiff_toFun k) hχ).continuous
    have hdk := continuous_frameDivergence he k
    have hχc := hχ.continuous
    have hfc := hf.continuous
    have hbc := (contMDiff_pi_space.1 hb k).continuous
    rw [← sub_zero (∫ x, χ x * (t * b x k) ∂_), ← mul_zero t, ← h2, ← integral_const_mul,
      ← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [T]
    ring
  have h2 : ‖∫ x, T x ∂frameVolume F.toFun‖ ≤
      (B₁ + (a * (2 + C) / s + |d|) * B₀) * (C * s ^ 3) := by
    refine norm_integral_le_of_isSquareDistance hD hC hs hsr
      (b := B₁ + (a * (2 + C) / s + |d|) * B₀) (by positivity) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨h3, h4, -⟩ := radialCutoff_eq_zero ((one_le_div (by positivity)).2 hx)
      simp [T, hχ1, h4, show χ x = 0 from h3]
    · have h3 : |frameDeriv F.toFun k χ x| ≤ a * (2 + C) / s := by
        have h4 : |frameDeriv F.toFun k D x| ≤ (2 + C) * s :=
          abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => frameDeriv F.toFun i D x ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans
              (sum_frameDeriv_sq_le_of_isSquareDistance hD hC hs hsr (min_le_right r 1) hx))
                (by positivity)
        rw [hχ1, abs_mul, abs_div, abs_of_nonneg (sq_nonneg s)]
        refine (mul_le_mul (div_le_div_of_nonneg_right (ha _).1 (sq_nonneg s)) h4 (abs_nonneg _)
          (by positivity)).trans_eq ?_
        field_simp
      have h4 : |frameDivergence he k x * χ x| ≤ |d| := by
        rw [abs_mul, ← mul_one |d|]
        exact mul_le_mul (((norm_le_pi_norm (fun k => frameDivergence he k x) k).trans
          (hd x (mem_univ x))).trans (le_abs_self d)) (abs_radialCutoff_le _) (abs_nonneg _)
            (abs_nonneg d)
      rw [norm_mul, Real.norm_eq_abs, ht1, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add h3 h4)) (h x).1
          (norm_nonneg _) (by positivity))))
      exact (mul_le_mul (abs_radialCutoff_le _) ((h x).2.2 k).2.1 (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  -- the constants
  set W := C * (1 + a * (2 + C) + |d|)
  set W' := (2 + C) * (1 + a) * C
  have h3 : (∫ x, χ x * (t * b x k) ∂frameVolume F.toFun) / s ^ 3 ≤ W * (B₁ + B₀ / s) := by
    rw [h1, div_le_iff₀ (by positivity)]
    refine ((le_abs_self _).trans h2).trans ?_
    have h4 : B₀ ≤ B₀ / s := (le_div_iff₀ hs).2 (mul_le_of_le_one_right hB0 hs1)
    have h5 : B₁ + (a * (2 + C) / s + |d|) * B₀ ≤ (1 + a * (2 + C) + |d|) * (B₁ + B₀ / s) := by
      have h6 : a * (2 + C) / s * B₀ = a * (2 + C) * (B₀ / s) := by ring
      have h7 : 0 ≤ a * (2 + C) * B₁ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg d), mul_nonneg (abs_nonneg d) hB1]
    exact (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by simp only [W]; ring)
  have h4 : 2 * K + 4 * |Z| * A + 2 * A ≤ (4 + 4 * |Z|) * (K + A) := by
    nlinarith [mul_nonneg (abs_nonneg Z) hK0]
  have hX : 0 ≤ B₁ + B₀ / s := by positivity
  have hX' : 0 ≤ (K + A) * s := by positivity
  have hW : 0 ≤ W := by positivity
  have hW' : 0 ≤ W' := by positivity
  have h5 : c / 8 * |b y k| ≤ (W + W' * (4 + 4 * |Z|)) * (B₁ + B₀ / s + (K + A) * s) := by
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hW') hs.le
    have h7 : 0 ≤ W' * (4 + 4 * |Z|) * (B₁ + B₀ / s) := by positivity
    linarith [mul_nonneg hW hX']
  calc |b y k| = 8 / c * (c / 8 * |b y k|) := by field_simp
    _ ≤ 8 / c * ((W + W' * (4 + 4 * |Z|)) * (B₁ + B₀ / s + (K + A) * s)) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (add_nonneg hX hX')

/-- **One-forms with small divergence and curl**, near the differential of a small function. -/
theorem exists_abs_le_of_codifferential_of_frameCurl
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (a : Y → Fin 3 → ℝ) (f : Y → ℝ) (B : ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ y, |f y| ≤ B ∧ |codifferential he (fun k x => a x k) y| ≤ B * ρ ^ 2 ∧
        ∀ k, |a y k - frameDeriv e k f y| ≤ B * ρ ∧
          |frameCurl he (fun l x => a x l) k y| ≤ B * ρ ^ 2) →
      ∀ y k, |a y k| ≤ C * B * ρ := by
  obtain ⟨C, r, hC, hr, h⟩ := exists_abs_le_of_scale he
  refine ⟨6 * C, max r⁻¹ (2 * C), by positivity, fun ρ hρ a f B ha hf hB y k => ?_⟩
  have hρr : r⁻¹ ≤ ρ := (le_max_left _ _).trans hρ
  have hρC : 2 * C ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := (inv_pos.2 hr).trans_le hρr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y).1
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩
    ha.continuous.norm.continuousOn
  have hx' (y : Y) (k : Fin 3) : |a y k| ≤ ‖a x‖ :=
    (norm_le_pi_norm (a y) k).trans (hx (mem_univ y))
  have h1 := h a f ‖a x‖ B (B * ρ) (B * ρ ^ 2) ρ⁻¹ ha hf (by positivity) (inv_le_of_inv_le₀ hr hρr)
    fun y => ⟨(hB y).1, (hB y).2.1, fun k => ⟨hx' y k, ((hB y).2.2 k).1, ((hB y).2.2 k).2⟩⟩
  have h2 : B * ρ + B / ρ⁻¹ + (B * ρ ^ 2 + ‖a x‖) * ρ⁻¹ = 3 * B * ρ + ‖a x‖ / ρ := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : ‖a x‖ ≤ C * (3 * B * ρ + ‖a x‖ / ρ) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (h1 x)
  have h4 : C * (‖a x‖ / ρ) ≤ ‖a x‖ / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hρ0 two_pos]
    nlinarith [norm_nonneg (a x)]
  exact (hx' y k).trans (by linarith)

end Manifold.FrameHodge

end
