/-
Rescalings of a normed space along a projection.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rescaling a normed space along a projection

Let `P` be a continuous linear projection of a normed space `V`, let `c` be a point and let
`lam : V → ℝ` be a positive function.  The map

`p ↦ p + ((lam p)⁻¹ - 1) • P (p - c)`

keeps the component of `p - c` in the kernel of `P` and divides the component in the range of `P`
by `lam p`: every point moves on its ray `κ ↦ (p - P (p - c)) + κ • P (p - c)`.  If the
derivative of `lam` along the ray stays below `lam`, the map is injective with injective
differential; if moreover `lam = 1` far away, it is a bijection.

## Main results

* `Skein.Rescale.injective`, `Skein.Rescale.surjective`: the rescaling is a bijection.
* `Skein.Rescale.hasFDerivAt`, `Skein.Rescale.injective_fderiv`: its differential is injective.
* `Skein.Rescale.contDiff`: it is smooth, jointly with parameters.
-/

open Set Function

open scoped ContDiff Topology

noncomputable section

namespace Skein

namespace Rescale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rescaling of `V` along the projection `P` about the centre `c`, by the factor
`(lam p)⁻¹` at the point `p`. -/
def rescale (P : V →L[ℝ] V) (c : V) (lam : V → ℝ) (p : V) : V :=
  p + ((lam p)⁻¹ - 1) • P (p - c)

variable {P : V →L[ℝ] V} {c : V} {lam : V → ℝ}

/-- Where the factor is `1` the rescaling fixes the point. -/
theorem rescale_of_eq_one {p : V} (h : lam p = 1) : rescale P c lam p = p := by
  simp [rescale, h]

/-- The component along the projection is divided by `lam p`. -/
theorem proj_rescale (hP : ∀ v, P (P v) = P v) (p : V) :
    P (rescale P c lam p - c) = (lam p)⁻¹ • P (p - c) := by
  have h : rescale P c lam p - c = (p - c) + ((lam p)⁻¹ - 1) • P (p - c) := by
    simp only [rescale]
    abel
  rw [h, map_add, map_smul, hP, sub_smul, one_smul]
  abel

/-- The component in the kernel of the projection is not changed. -/
theorem rescale_sub_proj (hP : ∀ v, P (P v) = P v) (p : V) :
    rescale P c lam p - P (rescale P c lam p - c) = p - P (p - c) := by
  rw [proj_rescale hP]
  simp only [rescale, sub_smul, one_smul]
  abel

/-- The point at the parameter `κ` of the ray through `p`; the point `p` is at `κ = 1`. -/
def ray (P : V →L[ℝ] V) (c : V) (p : V) (κ : ℝ) : V :=
  (p - P (p - c)) + κ • P (p - c)

/-- The point `p` is at the parameter `1` of its ray. -/
theorem ray_one (p : V) : ray P c p 1 = p := by
  simp [ray]

/-- The component along the projection of the point at the parameter `κ` of a ray. -/
theorem proj_ray (hP : ∀ v, P (P v) = P v) (p : V) (κ : ℝ) :
    P (ray P c p κ - c) = κ • P (p - c) := by
  have h : ray P c p κ - c = (p - c) - P (p - c) + κ • P (p - c) := by
    simp only [ray]
    abel
  rw [h, map_add, map_sub, map_smul, hP, sub_self, zero_add]

/-- The rescaling moves the point at the parameter `κ` of a ray to the parameter
`κ / lam`. -/
theorem rescale_ray (hP : ∀ v, P (P v) = P v) (p : V) (κ : ℝ) :
    rescale P c lam (ray P c p κ) = ray P c p (κ / lam (ray P c p κ)) := by
  rw [rescale, proj_ray hP]
  simp only [ray, smul_smul, sub_mul, one_mul, div_eq_mul_inv, sub_smul]
  rw [mul_comm]
  abel

/-- The derivative of `lam` along a ray. -/
theorem hasDerivAt_lam_ray (hd : Differentiable ℝ lam) (p : V) (κ : ℝ) :
    HasDerivAt (fun κ => lam (ray P c p κ)) (fderiv ℝ lam (ray P c p κ) (P (p - c))) κ := by
  have h1 : HasDerivAt (fun κ : ℝ => ray P c p κ) (P (p - c)) κ := by
    have h2 : HasDerivAt (fun κ : ℝ => κ • P (p - c)) ((1 : ℝ) • P (p - c)) κ :=
      (hasDerivAt_id κ).smul_const (P (p - c))
    rw [one_smul] at h2
    exact h2.const_add (p - P (p - c))
  exact (hd (ray P c p κ)).hasFDerivAt.comp_hasDerivAt κ h1

/-- **The parameter on a ray increases under the rescaling.**  If the derivative of `lam` at
every point `q`, in the direction `P (q - c)`, is less than `lam q`, then `κ / lam` increases
strictly along every ray. -/
theorem strictMono_div_lam (hP : ∀ v, P (P v) = P v) (hlam : ∀ p, 0 < lam p)
    (hd : Differentiable ℝ lam) (hcond : ∀ q, fderiv ℝ lam q (P (q - c)) < lam q) (p : V) :
    StrictMono fun κ : ℝ => κ / lam (ray P c p κ) := by
  have hder : ∀ κ : ℝ, HasDerivAt (fun κ : ℝ => κ / lam (ray P c p κ))
      ((1 * lam (ray P c p κ) - κ * fderiv ℝ lam (ray P c p κ) (P (p - c))) /
        lam (ray P c p κ) ^ 2) κ := fun κ =>
    (hasDerivAt_id κ).div (hasDerivAt_lam_ray hd p κ) (hlam _).ne'
  refine strictMono_of_deriv_pos fun κ => ?_
  rw [(hder κ).deriv]
  refine div_pos ?_ (pow_pos (hlam _) 2)
  have h1 := hcond (ray P c p κ)
  rw [proj_ray hP, map_smul, smul_eq_mul] at h1
  linarith

/-- **The rescaling is injective.** -/
theorem injective (hP : ∀ v, P (P v) = P v) (hlam : ∀ p, 0 < lam p)
    (hd : Differentiable ℝ lam) (hcond : ∀ q, fderiv ℝ lam q (P (q - c)) < lam q) :
    Injective (rescale P c lam) := by
  intro p p' h
  have h1 : (lam p)⁻¹ • P (p - c) = (lam p')⁻¹ • P (p' - c) := by
    rw [← proj_rescale hP, ← proj_rescale hP, h]
  have h2 : p - P (p - c) = p' - P (p' - c) := by
    rw [← rescale_sub_proj (lam := lam) hP, ← rescale_sub_proj (lam := lam) hP p', h]
  have h3 : P (p' - c) = (lam p' / lam p) • P (p - c) := by
    have := congrArg (fun v => lam p' • v) h1
    simp only [smul_smul] at this
    rw [mul_inv_cancel₀ (hlam p').ne', one_smul] at this
    rw [← this, div_eq_mul_inv]
  have h4 : p' = ray P c p (lam p' / lam p) := by
    rw [ray, ← h3, h2]
    abel
  by_cases hv : P (p - c) = 0
  · rw [h4, ray, hv, smul_zero, add_zero, sub_zero]
  have h5 : (1 : ℝ) / lam (ray P c p 1) = (lam p' / lam p) / lam (ray P c p (lam p' / lam p)) := by
    rw [ray_one, ← h4]
    field_simp [(hlam p).ne', (hlam p').ne']
  have h6 := (strictMono_div_lam hP hlam hd hcond p).injective h5
  rw [h4, ← h6, ray_one]

/-- **The rescaling is surjective**, when `lam` equals `1` far away. -/
theorem surjective (hP : ∀ v, P (P v) = P v) (hlam : ∀ p, 0 < lam p) (hc : Continuous lam)
    {R : ℝ} (hR : ∀ p, R ≤ ‖p‖ → lam p = 1) : Surjective (rescale P c lam) := by
  intro w
  by_cases hv : P (w - c) = 0
  · refine ⟨w, ?_⟩
    simp [rescale, hv]
  -- far out on the ray of `w` the factor is `1`
  set κ₁ : ℝ := max 1 ((R + ‖w - P (w - c)‖) / ‖P (w - c)‖) with hκ₁
  have hvpos : 0 < ‖P (w - c)‖ := norm_pos_iff.2 hv
  have hfar : lam (ray P c w κ₁) = 1 := by
    apply hR
    have h1 : (R + ‖w - P (w - c)‖) / ‖P (w - c)‖ ≤ κ₁ := le_max_right _ _
    rw [div_le_iff₀ hvpos] at h1
    have h2 : ‖κ₁ • P (w - c)‖ = κ₁ * ‖P (w - c)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have h3 : ‖κ₁ • P (w - c)‖ - ‖w - P (w - c)‖ ≤ ‖ray P c w κ₁‖ := by
      have := norm_sub_norm_le (κ₁ • P (w - c)) (-(w - P (w - c)))
      rw [norm_neg, sub_neg_eq_add, add_comm] at this
      exact this
    linarith
  have hcont : ContinuousOn (fun κ : ℝ => κ / lam (ray P c w κ)) (Icc 0 κ₁) := by
    refine ContinuousOn.div continuousOn_id ?_ fun κ _ => (hlam _).ne'
    exact (hc.comp (by unfold ray; fun_prop)).continuousOn
  have h0 : (0 : ℝ) ≤ κ₁ := le_trans zero_le_one (le_max_left _ _)
  have hmem : (1 : ℝ) ∈ Icc ((0 : ℝ) / lam (ray P c w 0)) (κ₁ / lam (ray P c w κ₁)) := by
    rw [hfar, zero_div, div_one]
    exact ⟨zero_le_one, le_max_left _ _⟩
  obtain ⟨κ, -, hκ⟩ := intermediate_value_Icc h0 hcont hmem
  refine ⟨ray P c w κ, ?_⟩
  rw [rescale_ray hP]
  simp only at hκ
  rw [hκ, ray_one]

/-- The differential of the rescaling. -/
theorem hasFDerivAt (hlam : ∀ p, 0 < lam p) (hd : Differentiable ℝ lam) (p : V) :
    HasFDerivAt (rescale P c lam)
      (ContinuousLinearMap.id ℝ V + (((lam p)⁻¹ - 1) • P +
        ((-(lam p ^ 2)⁻¹) • fderiv ℝ lam p).smulRight (P (p - c)))) p := by
  have h1 : HasFDerivAt (fun q => (lam q)⁻¹ - 1) ((-(lam p ^ 2)⁻¹) • fderiv ℝ lam p) p :=
    ((hasDerivAt_inv (hlam p).ne').comp_hasFDerivAt p (hd p).hasFDerivAt).sub_const 1
  have h2 : HasFDerivAt (fun q => P (q - c)) P p :=
    P.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const c)
  exact (hasFDerivAt_id p).add (h1.smul h2)

/-- **The differential of the rescaling is injective.** -/
theorem injective_fderiv (hP : ∀ v, P (P v) = P v) (hlam : ∀ p, 0 < lam p)
    (hd : Differentiable ℝ lam) (hcond : ∀ q, fderiv ℝ lam q (P (q - c)) < lam q) (p : V) :
    Injective (fderiv ℝ (rescale P c lam) p) := by
  rw [(hasFDerivAt hlam hd p).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  have hl := (hlam p).ne'
  simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hh
  set D := fderiv ℝ lam p with hD
  set v := P (p - c) with hv
  have hPv : P v = v := hP _
  -- the component of `h` along the projection
  have h1 : P h = (D h / lam p) • v := by
    have := congrArg P hh
    rw [map_add, map_add, map_smul, map_smul, hP, hPv, map_zero] at this
    have h2 : (lam p)⁻¹ • P h = (D h / lam p ^ 2) • v := by
      have h3 : P h + (((lam p)⁻¹ - 1) • P h + (-(lam p ^ 2)⁻¹ * D h) • v) =
          (lam p)⁻¹ • P h - (D h / lam p ^ 2) • v := by
        rw [sub_smul, one_smul, neg_mul, neg_smul, div_eq_inv_mul]
        abel
      rw [h3] at this
      exact sub_eq_zero.1 this
    have h4 := congrArg (fun u => lam p • u) h2
    simp only [smul_smul] at h4
    rw [mul_inv_cancel₀ hl, one_smul] at h4
    rw [h4]
    congr 1
    field_simp
  -- `h` is a multiple of `v`
  have h5 : h = (D h / lam p) • v := by
    have h6 : h = -(((lam p)⁻¹ - 1) • P h + (-(lam p ^ 2)⁻¹ * D h) • v) :=
      eq_neg_of_add_eq_zero_left hh
    have h7 : -(((lam p)⁻¹ - 1) • P h + (-(lam p ^ 2)⁻¹ * D h) • v) = (D h / lam p) • v := by
      rw [h1, smul_smul, ← add_smul, ← neg_smul]
      congr 1
      field_simp
      ring
    exact h6.trans h7
  -- the multiple vanishes
  have h7 : D h = (D h / lam p) * D v := by
    conv_lhs => rw [h5]
    rw [map_smul, smul_eq_mul]
  have h8 : D h * (lam p - D v) = 0 := by
    have : D h * lam p = D h * D v := by
      have h9 := congrArg (fun x => x * lam p) h7
      rw [h9]
      field_simp
    linarith
  have h10 : D h = 0 := by
    rcases mul_eq_zero.1 h8 with h | h
    · exact h
    · exact absurd h (sub_pos.2 (hcond p)).ne'
  rw [h5, h10, zero_div, zero_smul]

/-- The rescaling is smooth, jointly with a parameter on which `lam` depends smoothly. -/
theorem contDiff {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {lam : Q → V → ℝ}
    (hlam : ∀ q p, lam q p ≠ 0) (hs : ContDiff ℝ ∞ fun x : Q × V => lam x.1 x.2) :
    ContDiff ℝ ∞ fun x : Q × V => rescale P c (lam x.1) x.2 := by
  unfold rescale
  exact contDiff_snd.add (((hs.inv fun x => hlam x.1 x.2).sub contDiff_const).smul
    (P.contDiff.comp (contDiff_snd.sub contDiff_const)))

end Rescale

end Skein
