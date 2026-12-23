/-
The lines of an ellipsoid in the coordinate of the page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCoordinate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricFrame

/-!
# The lines of an ellipsoid

In the coordinate of the page and the time the almost complex structure of an ellipsoid is a
product.

## Main definition

* `SeibergWitten.HeegaardPlug.toricHeight`: the real part of the complex time.

## Main result

* `SeibergWitten.HeegaardPlug.exists_mfderiv_sphereLine`: the derivative of the lines.
-/

open Complex Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {T : ℝ} {ψ : ℂ → ℂ}

private theorem page_fst {p P v V f T y D : ℂ} (hy : y = 1 - p * P / 4)
    (hD : D = (1 - f * (p * P / 4)) * y + T * f * (p * P / 4) ^ 2) (hy0 : y ≠ 0) (hD0 : D ≠ 0) :
    v / 2 = T * f * (p * P / 4) * (P * v - p * V) / (16 * D) * p + y / (4 * D) *
      ((2 - f * (p * P / 4)) * (v + (T * f * (p * P / 4) / y - f) / 4 * ((P * v + p * V) / 2) * p) +
        f * p ^ 2 / 4 * (V + (T * f * (p * P / 4) / y - f) / 4 * ((P * v + p * V) / 2) * P)) := by
  field_simp
  subst hD
  subst hy
  ring

private theorem page_snd {p P v V f T y D : ℂ} (hy : y = 1 - p * P / 4)
    (hD : D = (1 - f * (p * P / 4)) * y + T * f * (p * P / 4) ^ 2) (hy0 : y ≠ 0) (hD0 : D ≠ 0) :
    -((P * v + p * V) / 2) / (4 * y) = f * (p * P / 4) * (P * v - p * V) / (8 * D) - 1 / (8 * D) *
      ((1 + f * (p * P / 4)) * P *
        (v + (T * f * (p * P / 4) / y - f) / 4 * ((P * v + p * V) / 2) * p) +
      (1 - f * (p * P / 4)) * p *
        (V + (T * f * (p * P / 4) / y - f) / 4 * ((P * v + p * V) / 2) * P)) := by
  field_simp
  subst hD
  subst hy
  ring

/-- The vectors of the page in the frame of the ellipsoid. -/
private theorem framePair_page (hT : 0 < T) {p : ℂ} (hp : ‖p‖ < 2) (v : ℂ) {x D : ℝ}
    (hx : ‖p‖ ^ 2 / 4 = x) (hD : frameArea T x (1 - x) = D) :
    framePair T (p / 2, √(1 - x)) (T * (cutInv x * x) / (8 * π * D) * (conj p * v).im)
      ((√(1 - x) * √(π / D) / (2 * π) : ℝ) *
        (v + (pageSlope T x / 2 * (conj p * v).re : ℝ) * p)) =
          (v / 2, ((-((conj p * v).re / (4 * √(1 - x))) : ℝ) : ℂ)) := by
  have hx1 : 0 < 1 - x := sub_pos.2 (hx ▸ sq_div_four_lt_one hp)
  have hD0 : 0 < D := hD ▸ frameArea_pos hT (hx ▸ by positivity) hx1.le (add_sub_cancel x 1)
  have h1 : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt hx1.le
  have h2 : √(π / D) ^ 2 = π / D := Real.sq_sqrt (by positivity)
  have h3 := cutInv_mul_add (add_sub_cancel x 1)
  have h4 : ‖p / 2‖ ^ 2 = x := by
    rw [← hx, norm_div, div_pow]
    norm_num
  have h5 : (x : ℂ) = p * conj p / 4 := by
    rw [← hx, mul_conj']
    push_cast
    rfl
  have h6 : ‖(√(1 - x) : ℂ)‖ ^ 2 = 1 - x := by rw [norm_real, Real.norm_eq_abs, sq_abs, h1]
  have h7 : pageSlope T x / 2 = (T * cutInv x * x / (1 - x) - cutInv x) / 4 := by
    rw [pageSlope]
    field_simp
    linear_combination -4 * T * h3
  have h8 : ((conj p * v).im : ℂ) * I = (conj p * v - p * conj v) / 2 := by
    rw [im_eq_sub_conj, map_mul, conj_conj]
    field_simp
  have k1 : (√(1 - x) : ℂ) ^ 2 = 1 - x := by exact_mod_cast h1
  have k2 : (√(π / D) : ℂ) ^ 2 = π / D := by exact_mod_cast h2
  have k3 : (cutInv x * x + cutInv (1 - x) * (1 - x) : ℂ) = 1 := by exact_mod_cast h3
  have k4 : (D : ℂ) = (1 - cutInv x * x) * (1 - x) + T * cutInv x * x ^ 2 := by
    rw [← hD, frameArea]
    push_cast
    linear_combination (1 - x) * k3
  have k5 : (D : ℂ) ≠ 0 := ofReal_ne_zero.2 hD0.ne'
  have k6 : (1 - x : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
  have k7 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have k8 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 := page_fst (p := p) (P := conj p) (v := v) (V := conj v) (f := cutInv x) (T := T)
    (y := 1 - x) (by rw [← h5]) (by rw [← h5, k4]) k6 k5
  have e2 := page_snd (p := p) (P := conj p) (v := v) (V := conj v) (f := cutInv x) (T := T)
    (y := 1 - x) (by rw [← h5]) (by rw [← h5, k4]) k6 k5
  have e3 : (2 * π * (T * (cutInv x * x) / (8 * π * D) * (conj p * v).im) * I : ℂ) =
      T * cutInv x * x * (conj p * v - p * conj v) / (8 * D) := by
    field_simp
    linear_combination 2 * cutInv x * x * h8
  have e4 : (2 * π * (T * (cutInv x * x) / (8 * π * D) * (conj p * v).im) / T * I : ℂ) =
      cutInv x * x * (conj p * v - p * conj v) / (8 * D) := by
    field_simp
    linear_combination 2 * cutInv x * x * h8
  have e5 : (√(π / D) / 2 * (√(1 - x) * √(π / D) / (2 * π)) : ℂ) = √(1 - x) / (4 * D) := by
    rw [show (√(π / D) / 2 * (√(1 - x) * √(π / D) / (2 * π)) : ℂ) =
      √(1 - x) / (4 * π) * √(π / D) ^ 2 by ring, k2]
    field_simp
  have e6 : (√(1 - x) / (4 * (1 - x)) : ℂ) = 1 / (4 * √(1 - x)) := by
    have h : (√(1 - x) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx1).ne'
    rw [← k1]
    field_simp
  rw [← h5] at e1 e2
  simp only [framePair, h4, h6, h7, hD, turn, map_mul, conj_ofReal, map_add]
  push_cast
  rw [e3, e4, re_eq_add_conj (conj p * v), map_mul, conj_conj]
  generalize conj p * v + p * conj v = σ at *
  generalize (√(1 - x) * √(π / D) / (2 * π) : ℂ) = κ at *
  generalize (v + (T * cutInv x * x / (1 - x) - cutInv x) / 4 * (σ / 2) * p : ℂ) = u at *
  generalize (conj v + (T * cutInv x * x / (1 - x) - cutInv x) / 4 * (σ / 2) * conj p : ℂ) = u' at *
  refine Prod.ext ?_ ?_ <;> simp only [map_div₀, map_ofNat]
  · linear_combination √(1 - x) * (u + cutInv (1 - x) * √(1 - x) ^ 2 * u +
      cutInv x * p ^ 2 / 4 * u') * e5 + (u + cutInv (1 - x) * √(1 - x) ^ 2 * u +
        cutInv x * p ^ 2 / 4 * u') / (4 * D) * k1 + (1 - x) / (4 * D) * cutInv (1 - x) * u * k1 +
          (1 - x) / (4 * D) * u * k3 - e1
  · linear_combination -(conj p / 2 * u + p / 2 * (cutInv x * (conj p / 2) ^ 2 * u +
        cutInv (1 - x) * √(1 - x) ^ 2 * u')) * e5 -
      √(1 - x) / (8 * D) * p * cutInv (1 - x) * u' * k1 - √(1 - x) / (8 * D) * p * u' * k3 +
      √(1 - x) / (8 * D) * cutInv x * conj p * u * h5 - √(1 - x) * e2 - σ / 2 * e6

/-- The real part of the complex time, for the points of the page. -/
def toricHeight (T : ℝ) (p : ℂ) : ℝ := T / (4 * π) * cutLog (1 - ‖p‖ ^ 2 / 4)

theorem linePair_eq (T : ℝ) : linePair T = discPair (1 / 2) (2 * π) (2 * π / T) := by
  funext p
  rw [linePair, discPair]
  refine Prod.ext ?_ ?_
  · simp only
    push_cast
    ring
  · simp only
    push_cast
    ring_nf

theorem contDiffAt_toricHeight (T : ℝ) {p : ℂ} (hp : ‖p‖ < 2) : ContDiffAt ℝ ∞ (toricHeight T) p :=
  contDiffAt_const.mul ((contDiffAt_cutLog (sub_pos.2 (sq_div_four_lt_one hp)).ne').comp p
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 4)).contDiffAt)

private theorem exists_hasFDerivAt_toricHeight (T : ℝ) {p : ℂ} (hp : ‖p‖ < 2) : ∃ L : ℂ →L[ℝ] ℝ,
    HasFDerivAt (toricHeight T) L p ∧ ∀ v, L v =
      -(T / (8 * π) * ((1 - ‖p‖ ^ 2 / 4)⁻¹ - cutInv (1 - ‖p‖ ^ 2 / 4)) * (conj p * v).re) := by
  have h := ((hasDerivAt_cutLog (sub_pos.2 (sq_div_four_lt_one hp)).ne').comp_hasFDerivAt p
    (((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq.mul_const (4⁻¹ : ℝ)).const_sub 1)).const_mul (T / (4 * π))
  refine ⟨_, h, fun v => ?_⟩
  simp [div_eq_mul_inv]
  ring

/-- **The derivative of the lines** in the frame of the ellipsoid. -/
theorem exists_mfderiv_sphereLine (hT : 0 < T) (hψ : ContDiff ℝ ∞ ψ) (h2 : ∀ q, ‖ψ q‖ < 2)
    (hΨ : ∀ q, spreadPage T (ψ q) = q) (p : ℂ × ℝ) : ∃ κ : ℂ, ∀ v : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p => sphereLine T (ψ p.1, p.2)) p v =
        ∑ k, (![v.2 + fderiv ℝ (toricHeight T ∘ ψ) p.1 (I * v.1), (κ * v.1).re, (κ * v.1).im] :
          Fin 3 → ℝ) k • toricFrame T k (sphereLine T (ψ p.1, p.2)) := by
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_spreadPage T (h2 p.1)
  obtain ⟨K, hK, hK'⟩ := exists_hasFDerivAt_toricHeight T (h2 p.1)
  have hA := (hψ.differentiable (by simp) p.1).hasFDerivAt
  set A := fderiv ℝ ψ p.1
  have h3 (v : ℂ) : L (A v) = v := by
    have h := (hL.comp p.1 hA).congr_of_eventuallyEq (.of_forall fun q => (hΨ q).symm)
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id p.1)) v
  have h4 : (1 / 2 : ℝ) ^ 2 * ‖ψ p.1‖ ^ 2 < 1 := by linarith [sq_div_four_lt_one (h2 p.1)]
  obtain ⟨B, hB, hB'⟩ := exists_hasFDerivAt_discPair (p := (ψ p.1, p.2)) (2 * π) (2 * π / T) h4
  have h5 (q : ℂ × ℝ) : (sphereLine T (ψ q.1, q.2)).1 =
      pairPoint (discPair (1 / 2) (2 * π) (2 * π / T) (ψ q.1, q.2)) := by
    rw [coe_sphereLine (h2 q.1).le, linePair_eq]
  have h6 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p => sphereLine T (ψ p.1, p.2)) p :=
    (isLocalDiffeomorphAt_sphereLine hT (p := (ψ p.1, p.2)) (h2 p.1)).contMDiffAt.comp p
      ((hψ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffAt
  have h7 := hB.comp p ((hA.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  obtain ⟨x, hx⟩ : ∃ x, ‖ψ p.1‖ ^ 2 / 4 = x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, frameArea T x (1 - x) = D := ⟨_, rfl⟩
  have hx1 : 0 < 1 - x := by linarith
  have hD0 : 0 < D := hD ▸ frameArea_pos hT (hx ▸ by positivity) hx1.le (add_sub_cancel x 1)
  rw [hx] at hL' hK'
  have f1 (v : ℂ) : v / Real.exp (pageExp T x) =
      A v + (pageSlope T x / 2 * (conj (ψ p.1) * A v).re : ℝ) * ψ p.1 := by
    rw [div_eq_iff (ofReal_ne_zero.2 (Real.exp_ne_zero _)), mul_comm, ← hL', h3]
  have f2 (v : ℂ) : fderiv ℝ (toricHeight T ∘ ψ) p.1 (I * v) =
      T * (cutInv x * x) / (8 * π * D) * (conj (ψ p.1) * A v).im := by
    rw [(hK.comp p.1 hA).fderiv]
    refine (hK' _).trans ?_
    have g1 := re_conj_mul_add (ψ p.1) (A (I * v)) (pageSlope T x)
    have g2 : (conj (ψ p.1) * (I * v / Real.exp (pageExp T x))).re = -(conj (ψ p.1) * A v).im := by
      rw [mul_div_assoc, f1]
      simp
      ring
    have g3 := cutInv_mul_add (add_sub_cancel x 1)
    rw [← f1, hx, one_add_pageSlope T (by linarith), hD, g2] at g1
    change -(T / (8 * π) * ((1 - x)⁻¹ - cutInv (1 - x)) * (conj (ψ p.1) * A (I * v)).re) = _
    generalize (conj (ψ p.1) * A (I * v)).re = ρ at *
    field_simp at g1 ⊢
    linear_combination (1 - (1 - x) * cutInv (1 - x)) * g1 -
      (conj (ψ p.1) * A v).im * (1 - x) * g3
  have f3 : (1 / 2 : ℝ) ^ 2 * ‖ψ p.1‖ ^ 2 = x := by linarith
  have f4 := norm_exp_ofReal_mul_I (2 * π * p.2)
  have f5 := norm_exp_ofReal_mul_I (2 * π / T * p.2)
  rw [ofReal_mul] at f4 f5
  refine ⟨exp ((2 * π : ℝ) * p.2 * I) * exp ((2 * π / T : ℝ) * p.2 * I) *
    ((√(1 - x) * √(π / D) / (2 * π) : ℝ) / Real.exp (pageExp T x)), fun v => ?_⟩
  rw [mfderiv_eq_sphereVector (h6.mdifferentiableAt (by simp)) (.of_forall h5) h7,
    sum_smul_toricFrame (h5 p)]
  refine congrArg (sphereVector · _) ((hB' _).trans ?_)
  simp only [f2, f3, Matrix.cons_val, Complex.eta]
  generalize exp ((2 * π : ℝ) * p.2 * I) = e₁ at *
  generalize exp ((2 * π / T : ℝ) * p.2 * I) = e₂ at *
  have f6 (e k M v : ℂ) : e * (k / M) * v = e * (k * (v / M)) := by ring
  rw [f6, framePair_mul T f4 f5, f1, framePair_add,
    show ((1 / 2 : ℝ) : ℂ) * ψ p.1 = ψ p.1 / 2 by push_cast; ring,
    framePair_page hT (h2 p.1) (A v.1) hx hD]
  refine Prod.ext (congrArg (e₁ * ·) ?_) (congrArg (e₂ * ·) ?_)
  · simp
    ring
  · simp
    ring

end SeibergWitten.HeegaardPlug
