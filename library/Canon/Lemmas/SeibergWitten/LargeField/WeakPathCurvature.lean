/-
The curvature of a solution with a large perturbation tends weakly to the two-form of its zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBounds
import Canon.Lemmas.SeibergWitten.LargeField.VacuumPhase
import Canon.Lemmas.SeibergWitten.LargeField.WindingEnergy

/-!
# Weak limits of the curvature of a path

Let `(a, φ)` be a solution over an open set of the cylinder over a closed three-manifold, whose
perturbation is a large multiple of a unit field. Off the zeros of the part `α` of `φ` the vector of
`φ` is near the unit field, and its derivatives give that of the phase of `α`. So along the slices
the curvature is near the two-form of the zeros of `α` as a distribution, up to the sign and the
curvature of the vacua.

## Main results

* `SeibergWitten.LargeField.integral_sum_mul_deriv_sub_frameCurl_add`: integration by parts.
* `SeibergWitten.LargeField.exists_abs_integral_starCurvature_le`: the curvature and the zeros.
-/

open scoped ContDiff Quaternion Real RealInnerProductSpace Topology
open EmbeddedContact Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The cut-off inverse of the square is near one where the number is near one. -/
theorem abs_cutInverse_sq_sub_one_mul_le {x : ℝ} (hx : 0 ≤ x) :
    |cutInverse (x ^ 2) - 1| * x ≤ 8 * |1 - x ^ 2| := by
  obtain ⟨h1, h2⟩ := cutInverse_sq_mul_le hx
  rcases le_or_gt (3 / 4) (x ^ 2) with h | h
  · have h3 : x ^ 2 * cutInverse (x ^ 2) = 1 := by
      rw [mul_cutInverse, Real.smoothTransition.one_of_one_le (by linarith)]
    have h4 : |cutInverse (x ^ 2) - 1| * x * x = |1 - x ^ 2| := by
      rw [mul_assoc, ← sq, ← abs_sq x, ← abs_mul, abs_sq, sub_mul, mul_comm _ (x ^ 2), h3, one_mul]
    have h5 : 1 / 2 ≤ x := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (abs_nonneg (cutInverse (x ^ 2) - 1)) hx)
    linarith [abs_nonneg (1 - x ^ 2)]
  · have h3 : |cutInverse (x ^ 2) - 1| * x ≤ 2 := by
      rw [← abs_of_nonneg hx, ← abs_mul, abs_of_nonneg hx, sub_mul, one_mul]
      exact abs_le.2 ⟨by nlinarith [mul_nonneg h1 hx], by linarith⟩
    linarith [le_abs_self (1 - x ^ 2)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hdir hn hv in
/-- The derivatives of one part of a spinor and the other part. -/
theorem inner_covariantPath_mul_direction {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]} {s : ℝ}
    (hf : IsSmoothFunctionFamily f)
    (hfv : ∀ t y, imQ (v y) * f t y = s • (f t y * imQ (direction he u y)))
    {t : ℝ} {y : Y} (hgv : imQ (v y) * g t y = -s • (g t y * imQ (direction he u y)))
    (i : Option (Fin 3)) :
    2 * (s * ⟪covariantPath he u a i f t y * imQ (direction he u y), g t y⟫) =
      ⟪unitDeriv he i (fun y => imQ (v y)) y * f t y, g t y⟫ := by
  have h1 := congrFun (congrFun (covariantPath_mul_left (he := he) (u := u) (a := a) i
    (imQCLM.contMDiff.comp hv) hf) t) y
  have h2 := congrFun (congrFun (covariantPath_const_smul (he := he) (u := u) (a := a) s i
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))) t) y
  have h3 := congrFun (congrFun (covariantPath_mul_direction (a := a) hdir hn i hf) t) y
  have h4 : (fun t y => imQ (v y) * f t y) = fun t y => s • (f t y * imQ (direction he u y)) :=
    funext fun t => funext fun y => hfv t y
  have h5 : s • (covariantPath he u a i f t y * imQ (direction he u y)) =
      unitDeriv he i (fun y => imQ (v y)) y * f t y + imQ (v y) * covariantPath he u a i f t y := by
    refine (congrArg (s • ·) h3).symm.trans (h2.symm.trans (Eq.trans ?_ h1))
    exact congrArg (fun f => covariantPath he u a i f t y) h4.symm
  have h6 := congrArg (⟪·, g t y⟫) h5
  simp only [real_inner_smul_left, inner_add_left, inner_imQ_mul, hgv, real_inner_smul_right] at h6
  linarith [congrArg (s * ·) (inner_mul_imQ (direction he u y) (covariantPath he u a i f t y)
    (g t y))]

include hdir hn hv hv1 in
/-- The phase of the part `α` and that of the spinor. -/
theorem exists_abs_phaseForm_sub_le [CompactSpace Y] : ∃ K, 0 ≤ K ∧ ∀ z, IsSmoothFamily z →
    ∀ t y k, |phaseForm he u v z t y k -
      phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y| ≤
        8 * |1 - ‖alphaPath he u v z t y‖ ^ 2| *
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
        (K * ‖alphaPath he u v z t y‖ +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) *
            ‖betaPath he u v z t y‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_continuous fun k : Fin 3 =>
    (contMDiff_unitDeriv (he := he) (some k) (imQCLM.contMDiff.comp hv)).continuous
  refine ⟨K, hK, fun z hz t y k => ?_⟩
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  have hαv (t : ℝ) (y : Y) : imQ (v y) * alphaPath he u v z t y =
      alphaPath he u v z t y * imQ (direction he u y) := imQ_mul_alphaPart (hv1 y) (hn y)
  have hβv (t : ℝ) (y : Y) : imQ (v y) * betaPath he u v z t y =
      -(betaPath he u v z t y * imQ (direction he u y)) := imQ_mul_betaPart (hv1 y) (hn y)
  have hφ : (fun t => (z t).2) = fun t y => alphaPath he u v z t y + betaPath he u v z t y :=
    funext fun t => funext fun y => (alphaPath_add_betaPath t y).symm
  have h1 := inner_covariantPath_mul_direction (a := fun t => (z t).1) (s := 1) hdir hn hv hα
    (fun t y => by rw [hαv, one_smul]) (t := t) (y := y) (g := betaPath he u v z)
    (by rw [hβv, neg_one_smul]) (some k)
  have h2 := inner_covariantPath_mul_direction (a := fun t => (z t).1) (s := -1) hdir hn hv hβ
    (fun t y => by rw [hβv, neg_one_smul]) (t := t) (y := y) (g := alphaPath he u v z)
    (by rw [hαv, neg_neg, one_smul]) (some k)
  have h3 := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
    (f := alphaPath he u v z) (some k) t y
  have h4 := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaPath he u v z) (some k) t y
  have h5 := abs_cutInverse_sq_sub_one_mul_le (norm_nonneg (alphaPath he u v z t y))
  have h6 := h k y
  rw [hφ, phaseForm, phaseDeriv, phaseDeriv, covariantPath_add _ hα hβ]
  set α := alphaPath he u v z
  set β := betaPath he u v z
  set A := covariantPath he u (fun t => (z t).1) (some k) α t y
  set B := covariantPath he u (fun t => (z t).1) (some k) β t y
  set N := imQ (direction he u y)
  have hN : ‖N‖ = 1 := norm_imQ (hn y)
  have h7 (p q : ℍ[ℝ]) : |⟪p * N, q⟫| ≤ ‖p‖ * ‖q‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_mul, hN, mul_one])
  have h8 : cutInverse (‖α t y‖ ^ 2) * ⟪A * N, α t y⟫ - ⟪(A + B) * N, α t y + β t y⟫ =
      (cutInverse (‖α t y‖ ^ 2) - 1) * ⟪A * N, α t y⟫ - (⟪A * N, β t y⟫ + ⟪B * N, α t y⟫ +
        ⟪B * N, β t y⟫) := by
    rw [add_mul, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h9 (p q : ℍ[ℝ]) : |⟪unitDeriv he (some k) (fun y => imQ (v y)) y * p, q⟫| ≤
      K * (‖p‖ * ‖q‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have h10 : |(cutInverse (‖α t y‖ ^ 2) - 1) * ⟪A * N, α t y⟫| ≤ 8 * |1 - ‖α t y‖ ^ 2| *
      gradientNorm he u (fun t => (z t).1) α t y := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h7 A _) (abs_nonneg _)).trans ?_
    rw [mul_comm ‖A‖, ← mul_assoc]
    exact mul_le_mul h5 h3 (norm_nonneg _) (by positivity)
  have h11 := h9 (α t y) (β t y)
  have h12 := h9 (β t y) (α t y)
  have h13 := (h7 B (β t y)).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  rw [← h1, abs_le] at h11
  rw [← h2, abs_le] at h12
  rw [h8]
  rw [abs_le] at h10 h13 ⊢
  constructor <;> linarith [h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]

include hdir hn hv hv1 in
/-- The phase and the vector of a solution where it has the expected size. -/
theorem exists_abs_sub_le_of_isBoundedPathAt [CompactSpace Y] {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r → κ ≤ r → ∀ z t y, IsBoundedPathAt he u v b κ r z t y → ∀ k,
      |phaseForm he u v z t y k -
        phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y| ≤
          K / √r * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 1) ∧
      |spinorVector (direction he u y) ((z t).2 y) k - v y k| ≤
          K / √r * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 1) := by
  obtain ⟨K, hK, h⟩ := exists_abs_phaseForm_sub_le (he := he) hdir hn hv hv1
  refine ⟨(9 + 2 * K + κ) * (1 + κ), by positivity, fun r hr hκr z t y hz k => ?_⟩
  have h1 := h z hz.smooth t y k
  have h2 := abs_spinorVector_sub_alphaPart_le (hv1 y) (hn y) ((z t).2 y) k
  have h3 := norm_sq_eq (φ := (z t).2 y) (hv1 y) (hn y)
  have h4 := hz.norm_sq_le
  have h5 := hz.norm_sq_betaPath_le
  have h6 := hz.gradientNorm_alphaPath_le
  have h7 := hz.gradientNorm_betaPath_le
  have h8 := abs_apply_le_one (hv1 y) k
  change |_ - ‖alphaPath he u v z t y‖ ^ 2 * _| ≤ 4 * (‖alphaPath he u v z t y‖ *
    ‖betaPath he u v z t y‖) + ‖betaPath he u v z t y‖ ^ 2 at h2
  change _ = ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 at h3
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hrr : √r * √r = r := Real.mul_self_sqrt (by linarith)
  have ha : 0 ≤ ‖alphaPath he u v z t y‖ := norm_nonneg _
  have hb : 0 ≤ ‖betaPath he u v z t y‖ := norm_nonneg _
  generalize ‖alphaPath he u v z t y‖ = α at *
  generalize ‖betaPath he u v z t y‖ = β at *
  have h9 : κ / r ≤ 1 := (div_le_one (by linarith)).2 hκr
  have h10 : α ≤ 2 := by nlinarith
  have h11 : √r * β ≤ 1 + κ := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, sq √r, hrr]
    nlinarith
  have hr1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hx : 0 ≤ |1 - α ^ 2| := abs_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hr0, le_div_iff₀ hr0]
  constructor
  · refine (mul_le_mul_of_nonneg_right h1 hr0.le).trans ?_
    have h12 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 8 * |1 - α ^ 2| * √r)
    have h13 : K * α + gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ≤
        2 * K + κ := by nlinarith
    have h14 := mul_le_mul h13 h11 (by positivity) (by positivity)
    have h15 : 8 * |1 - α ^ 2| * √r * (κ * √r) = 8 * κ * (r * |1 - α ^ 2|) := by
      linear_combination 8 * |1 - α ^ 2| * κ * hrr
    have h16 : 0 ≤ (9 + κ + 2 * K * (1 + κ) + κ * (1 + κ)) * (r * |1 - α ^ 2|) := by positivity
    linarith
  · have h12 : |spinorVector (direction he u y) ((z t).2 y) k - v y k| ≤
        4 * (α * β) + β ^ 2 + |1 - α ^ 2| := by
      have h13 : |(1 - α ^ 2) * v y k| ≤ |1 - α ^ 2| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right hx h8
      rw [abs_le] at h2 h13 ⊢
      constructor <;> linarith [h2.1, h2.2, h13.1, h13.2]
    refine (mul_le_mul_of_nonneg_right h12 hr0.le).trans ?_
    have h13 : α * (√r * β) ≤ 2 * (1 + κ) := mul_le_mul h10 h11 (by positivity) zero_le_two
    have h14 : √r ≤ r := (le_mul_of_one_le_left hr0.le hr1).trans_eq hrr
    have h15 := mul_le_mul_of_nonneg_right h14 (sq_nonneg β)
    have h16 := mul_le_mul_of_nonneg_right h14 hx
    have h17 : 0 ≤ (8 + 10 * κ + 2 * K * (1 + κ) + κ * κ) * (r * |1 - α ^ 2|) := by positivity
    have h18 : 0 ≤ 2 * K * (1 + κ) + κ * (1 + κ) := by positivity
    linarith

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Integration by parts** on a piece of the cylinder. -/
theorem integral_sum_mul_deriv_sub_frameCurl_add {c q : ℝ → Y → Fin 3 → ℝ}
    (hc : IsSmoothFunctionFamily c) (hq : IsSmoothFunctionFamily q) {a b : ℝ}
    (ha : ∀ y, c a y = 0) (hb : ∀ y, c b y = 0) : ∫ t in a..b, ∫ y,
      (∑ k, c t y k * (deriv (fun s => q s y k) t - frameCurl he (fun i y => q t y i) k y) +
        ∑ k, (deriv (fun s => c s y k) t + frameCurl he (fun i y => c t y i) k y) * q t y k)
          ∂frameVolume e = 0 := by
  have hi {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) (k : Fin 3) :
      IsSmoothFunctionFamily fun t y => f t y k :=
    hf.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, c p.1 p.2 k * q p.1 p.2 k,
    continuous_finsetSum _ fun k _ => (hi hc k).continuous.mul (hi hq k).continuous⟩
  let F' : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, (deriv (fun s => c s p.2 k) p.1 * q p.1 p.2 k +
    c p.1 p.2 k * deriv (fun s => q s p.2 k) p.1), continuous_finsetSum _ fun k _ =>
      ((hi hc k).deriv.continuous.mul (hi hq k).continuous).add
        ((hi hc k).continuous.mul (hi hq k).deriv.continuous)⟩
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => F (s, y)) (F' (t, y)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hi hc k).differentiableAt y t).hasDerivAt.fun_mul
        ((hi hq k).differentiableAt y t).hasDerivAt
  have h2 (t : ℝ) : ∫ y, (∑ k, c t y k * (deriv (fun s => q s y k) t -
      frameCurl he (fun i y => q t y i) k y) + ∑ k, (deriv (fun s => c s y k) t +
        frameCurl he (fun i y => c t y i) k y) * q t y k) ∂frameVolume e =
      ∫ y in univ, F' (t, y) ∂frameVolume e := by
    have h3 {f g : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f)
        (hg : IsSmoothFunctionFamily g) : Integrable
          (fun y => ∑ k, f t y k * frameCurl he (fun i y => g t y i) k y) (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        ((hi hf k).contMDiff t).continuous.mul
          ((hi (isSmoothFunctionFamily_frameCurl (he := he) hg) k).contMDiff t).continuous)
    have h4 := FrameHodge.integral_sum_mul_frameCurl_comm he (hc.contMDiff t) (hq.contMDiff t)
    rw [← sub_eq_zero, ← integral_sub (h3 hc hq) (h3 hq hc)] at h4
    rw [setIntegral_univ, ← sub_zero (∫ y, F' (t, y) ∂frameVolume e), ← h4, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [F', ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    · exact integrable_frameVolume he (F'.continuous.comp (.prodMk_right t))
    · exact (h3 hc hq).sub (h3 hq hc)
  simp only [h2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_setIntegral_frameVolume he univ h1 t)
    ((continuous_setIntegral_frameVolume he univ F').intervalIntegrable _ _)]
  simp [F, ha, hb]

variable (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The curvature tends weakly** to the two-form of the zeros, up to a fixed two-form. This is the
curvature of the vacua. -/
theorem exists_abs_integral_starCurvature_le :
    ∃ W : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W ∧
      (∀ x y, IsVacuumAt he u v x y → starCurvature he u x.1 y = W y) ∧ ∀ (U : Set Y) (S D : ℝ)
      (η : ℝ → Y → Fin 3 → ℝ), IsOpen U → 0 < S → IsSmoothFunctionFamily η →
        tsupport (fun p : ℝ × Y => η p.1 p.2) ⊆ Ioo (-S) S ×ˢ U →
          ∃ C : ℝ, ∀ r, C ≤ r → ∀ z τ, IsPathOn he u v b r D S U z → mass he u v r z S U ≤ D →
            IsWindingForm he u v z τ →
              |∫ t, ∫ y, η t y ⬝ᵥ (W y - starCurvature he u (z t).1 y - (4 * π) • fun k =>
                τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]) ∂frameVolume e| ≤ C / √r := by
  obtain ⟨B, hB, h₁⟩ := exists_four_pi_mul_apply_eq (he := he) (u := u) hdir hn hv hv1
  have hv' := FrameHodge.contMDiff_frameCurl_pi he hv
  set v' : Y → Fin 3 → ℝ := fun y k => frameCurl he (fun i y => v y i) k y
  refine ⟨fun y => B y - fun k => frameCurl he (fun i y => v' y i) k y,
    hB.sub (FrameHodge.contMDiff_frameCurl_pi he hv'), fun x y hx =>
      funext (hx.starCurvature_eq_sub_frameCurl hdir hn hv1 hv h₁), fun U S D η hU hS hη hηU => ?_⟩
  have hi {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) (k : Fin 3) :
      IsSmoothFunctionFamily fun t y => f t y k :=
    hf.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  -- the test functions
  have hc := isSmoothFunctionFamily_frameCurl (he := he) hη
  set c : ℝ → Y → Fin 3 → ℝ := fun t y k => frameCurl he (fun i y => η t y i) k y
  have hd : IsSmoothFunctionFamily fun t y k =>
      deriv (fun s => c s y k) t + frameCurl he (fun i y => c t y i) k y :=
    contMDiff_pi_space.2 fun k => (hi hc k).deriv.add
      (hi (isSmoothFunctionFamily_frameCurl (he := he) hc) k)
  set d : ℝ → Y → Fin 3 → ℝ := fun t y k =>
    deriv (fun s => c s y k) t + frameCurl he (fun i y => c t y i) k y
  have h0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => η p.1 p.2) :
      η t y = 0 ∧ c t y = 0 ∧ d t y = 0 := by
    have h1 {f : ℝ → Y → Fin 3 → ℝ} {p : ℝ × Y} (hf : ∀ᶠ p in 𝓝 p, f p.1 p.2 = 0) (k : Fin 3) :
        frameCurl he (fun i y => f p.1 y i) k p.2 = 0 :=
      (frameCurl_congr he (μ' := fun _ _ => 0) (fun l => hf.curry_nhds.self_of_nhds.mono
        fun y hy => congrFun hy l) k).trans (by simp [frameCurl, FrameHodge.frameDeriv_constant])
    have h2 := notMem_tsupport_iff_eventuallyEq.1 h
    have h3 : ∀ᶠ p in 𝓝 (t, y), c p.1 p.2 = 0 := by
      filter_upwards [h2.eventually_nhds] with p hp using funext (h1 hp)
    refine ⟨h2.self_of_nhds, h3.self_of_nhds, funext fun k => ?_⟩
    have h4 := pathDeriv_congr (e := e) (f := fun t y => c t y k) (g := fun _ _ => 0)
      (h3.mono fun p hp => congrFun hp k) none
    exact (congrArg₂ (· + ·) (h4.trans (deriv_const t 0)) (h1 h3 k)).trans (add_zero 0)
  -- the bounds on their support
  have hK : IsCompact (tsupport fun p : ℝ × Y => η p.1 p.2) :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
      (hηU.trans (prod_mono Ioo_subset_Icc_self (subset_univ _)))
  obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  set A := |A₁| + |A₂|
  obtain ⟨t₀, ht₀, hmax⟩ := ((hK.image continuous_fst).insert 0).exists_isMaxOn
    (insert_nonempty _ _) continuous_abs.continuousOn
  have hS' : |t₀| < S := by
    rcases ht₀ with rfl | ⟨p, hp, rfl⟩
    · simpa using hS
    · exact abs_lt.2 (hηU hp).1
  obtain ⟨κ, hκ, h₂⟩ := exists_isBoundedPathAt_of_isPathOn (M := {(0 : ℝ)}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb) hU
    (hK.image continuous_snd) (image_subset_iff.2 fun p hp => (hηU hp).2) D hS'
  obtain ⟨E, hE, h₃⟩ :=
    exists_abs_sub_le_of_isBoundedPathAt (he := he) (b := b) hdir hn hv hv1 hκ.le
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · refine ⟨0, fun r _ z τ _ _ _ => ?_⟩
    simp only [fun t y => (h0 t y fun h => (hηU h).2).1]
    simp
  set V := (frameVolume e).real U
  refine ⟨max (max 1 κ) (9 * A * E * (|D| + 2 * S * V)), fun r hr z τ hz hm hτ => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hκr : κ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hzs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hzs.2
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hzs
  have hw : IsSmoothFunctionFamily fun t y k => v' y k + 2 * phaseForm he u v z t y k :=
    contMDiff_pi_space.2 fun k => (hi (isSmoothFunctionFamily_const hv') k).add
      ((hi hθ k).const_smul 2)
  have hq : IsSmoothFunctionFamily fun t y k =>
      spinorVector (direction he u y) ((z t).2 y) k - v y k :=
    contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_spinorVector hdir hφ k).sub
      (hi (isSmoothFunctionFamily_const hv) k)
  set q : ℝ → Y → Fin 3 → ℝ := fun t y k => spinorVector (direction he u y) ((z t).2 y) k - v y k
  -- the integral as one of the exterior derivative of the test functions
  have h4 (t : ℝ) : ∫ y, η t y ⬝ᵥ (B y - (fun k => frameCurl he (fun i y => v' y i) k y) -
      starCurvature he u (z t).1 y - (4 * π) • fun k =>
        τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]) ∂frameVolume e =
      -∫ y, ∑ k, (v' y k + 2 * phaseForm he u v z t y k) * c t y k ∂frameVolume e := by
    rw [← FrameHodge.integral_sum_mul_frameCurl_comm he (hη.contMDiff t) (hw.contMDiff t),
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h5 := frameCurl_add_mul (he := he) hv' (hθ.contMDiff t) 2 k y
    simp only [h5, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₁ z hzs τ hτ t y k]
    ring
  -- the equation for the vector of the spinor
  have hP {f g : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f)
      (hg : IsSmoothFunctionFamily g) :
      Continuous fun p : ℝ × Y => ∑ k, f p.1 p.2 k * g p.1 p.2 k :=
    continuous_finsetSum _ fun k _ => (hi hf k).continuous.mul (hi hg k).continuous
  have hq' : IsSmoothFunctionFamily fun t y k =>
      deriv (fun s => q s y k) t - frameCurl he (fun i y => q t y i) k y :=
    contMDiff_pi_space.2 fun k => (hi hq k).deriv.sub
      (hi (isSmoothFunctionFamily_frameCurl (he := he) hq) k)
  let F₁ : C(ℝ × Y, ℝ) := ⟨_, hP hw hc⟩
  let F₂ : C(ℝ × Y, ℝ) := ⟨_, (hP hc hq').add (hP hd hq)⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    continuous_const.mul (continuous_const.sub ((isSmoothFunctionFamily_alphaPath (he := he)
      (u := u) hdir hv hzs).continuous.norm.pow 2)).abs⟩
  have h5 : slabIntegral he univ (-S) S F₂ = 0 :=
    (slabIntegral_univ F₂).trans (integral_sum_mul_deriv_sub_frameCurl_add hc hq
      (fun y => (h0 _ y fun h => (hηU h).1.1.false).2.1)
      fun y => (h0 _ y fun h => (hηU h).1.2.false).2.1)
  have hF (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => η p.1 p.2) :
      F₁ (t, y) = 0 ∧ F₂ (t, y) = 0 := by
    simp [F₁, F₂, h0 t y h]
  have h6 : ∫ t, ∫ y, F₁ (t, y) ∂frameVolume e = slabIntegral he U (-S) S (F₁ - F₂) := by
    have h7 : slabIntegral he U (-S) S (F₁ - F₂) = slabIntegral he univ (-S) S (F₁ - F₂) := by
      rw [slabIntegral_univ]
      refine intervalIntegral.integral_congr fun t _ =>
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have h8 := hF t y fun h => hy (hηU h).2
      rw [ContinuousMap.sub_apply, h8.1, h8.2, sub_zero]
    rw [h7, map_sub, h5, sub_zero, slabIntegral_univ]
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
    by_contra h
    refine ht ?_
    simp [fun y => (hF t y fun h' => h (Ioo_subset_Ioc_self (hηU h').1)).1]
  have h7 : |slabIntegral he U (-S) S (F₁ - F₂)| ≤
      slabIntegral he U (-S) S ((9 * A * (E / √r)) • (M + 1)) := by
    refine abs_slabIntegral_le hU.measurableSet (by linarith) fun t ht y hy => ?_
    change |F₁ (t, y) - F₂ (t, y)| ≤
      9 * A * (E / √r) * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 1)
    by_cases h : (t, y) ∈ tsupport fun p : ℝ × Y => η p.1 p.2
    · have h8 := h₂ 0 rfl r hκr z hz hm t (hmax (.inr ⟨_, h, rfl⟩)) y ⟨_, h, rfl⟩
      have h9 := h₃ r hr1 hκr z t y h8
      have h10 (k : Fin 3) : deriv (fun s => q s y k) t - frameCurl he (fun i y => q t y i) k y =
          v' y k + 2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y := by
        have h11 := (spinorVector_system hdir hn h8.toIsPathAt).2 k
        have h12 := frameCurl_add_mul (he := he) (c := fun y k =>
          spinorVector (direction he u y) ((z t).2 y) k) (contMDiff_pi_space.2 fun k =>
            (isSmoothFunctionFamily_spinorVector hdir hφ k).contMDiff t) hv (-1) k y
        have h13 : (fun i y => q t y i) =
            fun i y => spinorVector (direction he u y) ((z t).2 y) i + -1 * v y i :=
          funext fun i => funext fun y => by rw [neg_one_mul, ← sub_eq_add_neg]
        rw [h13, h12, h11, deriv_sub_const]
        ring
      have h11 (k : Fin 3) : |c t y k| ≤ A ∧ |d t y k| ≤ A :=
        ⟨(norm_le_pi_norm (c t y) k).trans ((hA₁ _ h).trans (by
          linarith [le_abs_self A₁, abs_nonneg A₂])), (norm_le_pi_norm (d t y) k).trans
            ((hA₂ _ h).trans (by linarith [le_abs_self A₂, abs_nonneg A₁]))⟩
      set m := E / √r * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 1)
      have h12 : F₁ (t, y) - F₂ (t, y) = ∑ k, (2 * ((phaseForm he u v z t y k -
          phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y) * c t y k) -
            d t y k * q t y k) := by
        simp only [F₁, F₂, ContinuousMap.coe_mk, Pi.add_apply, h10, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hm0 : 0 ≤ m := (abs_nonneg _).trans (h9 0).1
      rw [h12]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (3 * A * m)
        fun k _ => ?_).trans_eq ?_)
      · have h13 := mul_le_mul (h9 k).1 (h11 k).1 (abs_nonneg _) hm0
        have h14 := mul_le_mul (h11 k).2 (h9 k).2 (abs_nonneg _) (by positivity)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        linarith
      · simp [m]
        ring
    · rw [(hF t y h).1, (hF t y h).2, sub_zero, abs_zero]
      positivity
  simp only [h4, integral_neg, abs_neg]
  change |∫ t, ∫ y, F₁ (t, y) ∂frameVolume e| ≤ _
  rw [h6]
  refine h7.trans ?_
  rw [map_smul, map_add, slabIntegral_one, smul_eq_mul, mul_div_assoc', mul_comm, mul_div_assoc']
  refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (Real.sqrt_nonneg r)
  have h8 : slabIntegral he U (-S) S M ≤ |D| := hm.trans (le_abs_self D)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end SeibergWitten.LargeField
