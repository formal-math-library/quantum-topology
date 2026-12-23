/-
The velocity of a solution near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CompactMean
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.InteriorEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDeficit

/-!
# The sign of the velocity

A solution of the Seiberg-Witten equations near the vortex along a holomorphic curve moves with the
time where the curve does. The curvature on the time and the field `v`, against the deficit of the
spinor, measures this: its integral is negative.

## Main definition

* `SeibergWitten.VortexSurface.IsCloseToVortex`: connections and spinors near the vortex.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_integral_velocity_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The components of a one-form along the time and `v`. -/
private theorem sum_mul_sub_eq (v d : Fin 3 → ℝ) (x : ℝ) (q : ℍ[ℝ]) :
    ∑ k, v k * (x * imPart q k - d k * q.re) = x * ⟪imQ v, q⟫ - (∑ k, v k * d k) * q.re := by
  simp only [Fin.sum_univ_three, imPart, Quaternion.inner_def, Quaternion.re_mul, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The components along the time and `v` of a one-form that is close to twice the one-form `q`,
turned by `v`. -/
private theorem inner_sub_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (q r : ℍ[ℝ]) :
    ⟪imQ v, r⟫ = 2 * q.re + ⟪imQ v, r - 2 * (imQ v * q)⟫ ∧
      r.re = -(2 * ∑ k, v k * imPart q k) + (r - 2 * (imQ v * q)).re := by
  have h1 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    rw [← hv, dotProduct, Fin.sum_univ_three]
  have h2 : 2 * (imQ v * q) = (2 : ℝ) • (imQ v * q) := by rw [two_smul, two_mul]
  constructor
  · rw [h2, inner_sub_right, real_inner_smul_right]
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    linear_combination 2 * q.re * h1
  · rw [h2, Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_mul, Fin.sum_univ_three, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK, smul_eq_mul]
    simp only [imPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ P B : ℝ → Y → ℍ[ℝ]} {κ C K δ : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative along a vector of the slice. -/
private theorem pathDeriv_imQ (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) (w : Fin 3 → ℝ) :
    pathDeriv e f t y (imQ w) = ∑ k, w k * frameDeriv e k (f t) y := by
  rw [pathDeriv, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The components of the gradient. -/
private theorem pathGradient_components (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) (w : Fin 3 → ℝ) :
    (pathGradient e f t y).re = pathDeriv e f t y 1 ∧
      ∑ k, w k * imPart (pathGradient e f t y) k = pathDeriv e f t y (imQ w) := by
  rw [pathGradient_eq, pathDeriv_imQ]
  constructor
  · rw [Quaternion.re_add, Quaternion.re_coe, imQ_re, add_zero]
    exact (pathDeriv_unit_zero f t y).symm
  · refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]

/-- **The connection of the vortex** is the gradient of its profile, turned by `v`, up to bounded
terms. -/
theorem IsNormalSection.exists_norm_vortexForm_sub_gradient_le {v : ℝ → Y → Fin 3 → ℝ}
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K) :
    ∃ D, 0 ≤ D ∧ ∀ ρ, 0 < ρ → ∀ t y, (t, y) ∈ Ω → ‖vortexForm he u v g ρ P σ t y -
      2 * (imQ (v t y) * pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y)‖ ≤ D := by
  obtain ⟨C₁, h1⟩ := hσ.exists_pathDirac_le
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨K + 2 * C * (|C₁| * K + 4 * K ^ 2), by positivity, fun ρ hρ t y hp => ?_⟩
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h2 : ‖pathDirac he u P σ t y‖ ≤ (|C₁| * K + 4 * K ^ 2) * ‖σ t y‖ := by
    have h3 := (h1 t y hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _))
    have h4 : ‖(1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)‖ ≤
        4 * K ^ 2 * ‖σ t y‖ := by
      rw [pathGradient_norm_sq (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)),
        norm_smul, norm_mul, norm_star, norm_smul]
      have h5 := mul_le_mul (hK.norm_normalVector_le t y (σ t y)) (hK.norm_spinor_le t y)
        (norm_nonneg _) (by positivity)
      norm_num
      linarith
    have h5 : |C₁| * ‖σ t y‖ ^ 2 ≤ |C₁| * K * ‖σ t y‖ := by
      rw [sq, ← mul_assoc]
      gcongr
      exact hK.norm_le t y
    have h6 := norm_add_le_of_le (h3.trans h5) h4
    rw [sub_add_cancel] at h6
    linarith
  have h3 : vortexForm he u v g ρ P σ t y -
      2 * (imQ (v t y) * pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y) = P t y -
      (2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖)) •
        (σ t y * imQ (direction he u y) * star (pathDirac he u P σ t y)) := by
    rw [vortexForm]
    abel
  rw [h3]
  refine norm_sub_le_of_le (hK.norm_form_le t y) ?_
  rw [norm_smul, norm_mul (σ t y * _), norm_mul (σ t y), norm_star, norm_imQ (hn1 y), mul_one,
    norm_mul (2 * ρ ^ 2), Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc 2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (‖σ t y‖ * ‖pathDirac he u P σ t y‖) ≤
      2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| *
        (‖σ t y‖ * ((|C₁| * K + 4 * K ^ 2) * ‖σ t y‖)) := by gcongr
    _ = 2 * ((ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)|) * (|C₁| * K + 4 * K ^ 2) := by ring
    _ ≤ 2 * C * (|C₁| * K + 4 * K ^ 2) := by
      gcongr
      exact hC.sq_mul_slope_le hr

/-- The integral of a function that vanishes off a set. -/
private theorem abs_integral_le_setIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {f k : X → ℝ} (hf : ∀ x ∉ S, f x = 0)
    (hk : IntegrableOn k S μ) (h : ∀ x ∈ S, |f x| ≤ k x) : |∫ x, f x ∂μ| ≤ ∫ x in S, k x ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  exact norm_integral_le_of_norm_le (f := f) hk ((ae_restrict_iff' hS).2 (.of_forall h))

/-- An inequality of Cauchy-Schwarz with a weight. -/
private theorem integral_mul_one_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x a : X → ℝ} (hx : Integrable x μ) (ha : Integrable (fun p => a p ^ 2) μ) (hx0 : ∀ p, 0 ≤ x p)
    (hx1 : ∀ p, x p ≤ 1) (ha0 : ∀ p, 0 ≤ a p) {r : ℝ} (hr : 1 ≤ r) :
    ∫ p, x p * (1 + a p) ∂μ ≤ 2 * r * ∫ p, x p ∂μ + (2 * r)⁻¹ * ∫ p, a p ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hx.const_mul _) (ha.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (hx0 p) ?_)
    ((hx.const_mul _).add (ha.const_mul _)) (.of_forall fun p => ?_)
  · exact add_nonneg zero_le_one (ha0 p)
  · have h0 : 0 < r := one_pos.trans_le hr
    have h1 : 2 * r * (x p * a p) ≤ 2 * r * (r / 2 * x p ^ 2 + (2 * r)⁻¹ * a p ^ 2) := by
      rw [mul_add, mul_inv_cancel_left₀ (by positivity)]
      nlinarith [sq_nonneg (r * x p - a p)]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    have h3 : x p ^ 2 ≤ x p := by nlinarith [hx0 p, hx1 p]
    have h4 := mul_le_mul_of_nonneg_left h3 (half_pos h0).le
    have h5 := mul_le_mul_of_nonneg_right hr (hx0 p)
    have h6 := mul_nonneg h0.le (hx0 p)
    simp only
    linarith

/-- The integral of a product that vanishes off a set. -/
private theorem abs_integral_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {f k q : X → ℝ} (hf : ∀ x ∉ S, f x = 0) (hk : IntegrableOn k S μ)
    (hq : Integrable q μ) (hq0 : ∀ x, 0 ≤ q x) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ S, |f x| ≤ ε⁻¹ * k x + ε * q x) :
    |∫ x, f x ∂μ| ≤ ε⁻¹ * ∫ x in S, k x ∂μ + ε * ∫ x, q x ∂μ := by
  refine (abs_integral_le_setIntegral hS hf ((hk.const_mul _).add (hq.integrableOn.const_mul _))
    h).trans ?_
  refine (integral_add (hk.const_mul _) (hq.integrableOn.const_mul _)).trans_le ?_
  rw [integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hq (.of_forall hq0)) hε)

/-- The inequality for the product at a point. -/
private theorem abs_mul_le {a b ε D r q : ℝ} (hε : 0 < ε) (ha : |a| ≤ D * (1 + r))
    (hb : b ^ 2 ≤ q) : |a * b| ≤ ε⁻¹ * (D ^ 2 * (1 + r ^ 2)) + ε * q := by
  have h1 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h2 : 2 * ε * |a * b| ≤ a ^ 2 + ε ^ 2 * b ^ 2 := by
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith [sq_nonneg (|a| - ε * |b|)]
  have h3 : |a| ^ 2 ≤ 2 * (D ^ 2 * (1 + r ^ 2)) := by
    nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (1 - r))]
  have h4 := mul_le_mul_of_nonneg_left hb (sq_nonneg ε)
  have h5 : ε * (ε⁻¹ * (D ^ 2 * (1 + r ^ 2)) + ε * q) = D ^ 2 * (1 + r ^ 2) + ε ^ 2 * q := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hε
  rw [h5]
  rw [sq_abs] at h3
  nlinarith [mul_nonneg (sq_nonneg ε) ((sq_nonneg b).trans hb)]

/-- The curvature and the connection of a solution near a vortex. -/
private theorem norm_sq_add_norm_sq_le {F n w φ φ₀ A A₀ : ℍ[ℝ]} {M C ρ b x : ℝ} (hn : ‖n‖ = 1)
    (hF : ‖F - φ * n * star φ + w‖ ≤ M) (hφ : ‖φ - φ₀‖ ≤ 2 * ρ)
    (hφ₀ : ‖φ₀ * n * star φ₀ - w‖ ≤ b * ρ ^ 2 * x) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hC : ‖A₀‖ ≤ C * ρ ∧ ‖φ₀‖ ≤ C * ρ) (hρ : 1 ≤ ρ) : ‖F‖ ^ 2 + ‖A‖ ^ 2 + 1 ≤
      (3 * M ^ 2 + 2 * C ^ 2 + 1) * ρ ^ 2 + 3 * (2 * C + 2) ^ 2 * ρ ^ 2 * ‖φ - φ₀‖ ^ 2 +
        (3 * b ^ 2 * ρ ^ 4 * x + 2 * ‖A - A₀‖ ^ 2) := by
  have h1 : ‖φ‖ ≤ C * ρ + 2 * ρ := by
    have h := norm_add_le_of_le hφ hC.2
    rw [sub_add_cancel] at h
    linarith
  have h2 : ‖A‖ ≤ ‖A - A₀‖ + C * ρ := by
    have h := norm_add_le_of_le (le_refl ‖A - A₀‖) hC.1
    rwa [sub_add_cancel] at h
  have h3 : ‖φ * n * star φ - φ₀ * n * star φ₀‖ ≤ (2 * C + 2) * ρ * ‖φ - φ₀‖ := by
    rw [show φ * n * star φ - φ₀ * n * star φ₀ =
      (φ - φ₀) * n * star φ + φ₀ * n * star (φ - φ₀) by rw [star_sub]; noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, hn, mul_one, mul_one]
    have h := mul_le_mul_of_nonneg_left h1 (norm_nonneg (φ - φ₀))
    have h' := mul_le_mul_of_nonneg_right hC.2 (norm_nonneg (φ - φ₀))
    linarith
  have h4 := norm_add_le_of_le (norm_add_le_of_le hF h3) hφ₀
  rw [show F - φ * n * star φ + w + (φ * n * star φ - φ₀ * n * star φ₀) +
    (φ₀ * n * star φ₀ - w) = F by abel] at h4
  have h5 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h6 := (pow_le_pow_left₀ (norm_nonneg F) h4 2).trans (h5 _ _ _)
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h8 : x ^ 2 ≤ x := by nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 3 * (b * ρ ^ 2) ^ 2)
  have h10 := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ (n := 2))
    (by positivity : 0 ≤ 3 * M ^ 2 + 1)
  have h11 : (‖A - A₀‖ + C * ρ) ^ 2 ≤ 2 * ‖A - A₀‖ ^ 2 + 2 * C ^ 2 * ρ ^ 2 := by
    nlinarith [sq_nonneg (‖A - A₀‖ - C * ρ)]
  linarith

variable [MeasurableSpace Y] [BorelSpace Y]

/-- On the set `S` the connection with the one-form `A` and the spinor `φ` solve the curvature
equation up to `M`, and they differ by at most `ε` from the vortex in mean square. -/
structure IsCloseToVortex (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ)
    (σ P B : ℝ → Y → ℍ[ℝ]) (S : Set (ℝ × Y)) (M ε : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  contMDiff_spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  norm_curvature_le (p : ℝ × Y) (hp : p ∈ S) : ‖pathCurvature he u A p.1 p.2 -
    φ p.1 p.2 * imQ (direction he u p.2) * star (φ p.1 p.2) + (2 * κ * ρ ^ 2) • imQ (v p.2)‖ ≤ M
  norm_spinor_le (p : ℝ × Y) (hp : p ∈ S) : ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 2 * ρ
  integral_le : ∫ p in S, (‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖ ^ 2 +
    ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ ε ^ 2

variable [T2Space Y] [CompactSpace Y]

section Deficit

variable {v : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hκ : 0 < κ)
  (hg : IsProfile κ g) (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u (fun _ => v) σ P B K)
  {χ : ℝ → Y → ℝ} (hχ : IsTestField Ω χ)

include hn hn1 hv hv1 hσ hκ hg hC hK hχ

/-- **The curvature on the time and `v`**, against the deficit of the vortex. -/
theorem IsNormalSection.exists_abs_integral_deficit_le : ∃ D, 0 ≤ D ∧ ∀ (ρ : ℝ) (A : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsSmoothFunctionFamily A →
      |∫ p : ℝ × Y, χ p.1 p.2 * deficit κ g ρ σ p.1 p.2 * (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2)
          ∂(volume.prod (frameVolume e)) +
        2 * ∫ p : ℝ × Y, χ p.1 p.2 * (pathDeriv e (deficit κ g ρ σ) p.1 p.2 1 *
            pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 1 +
          pathDeriv e (deficit κ g ρ σ) p.1 p.2 (imQ (v p.2)) *
            pathDeriv e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) p.1 p.2 (imQ (v p.2)))
              ∂(volume.prod (frameVolume e))| ≤
        D * ρ ^ 3 * ∫ p in tsupport fun p : ℝ × Y => χ p.1 p.2,
          Real.exp (-(δ * (ρ * ‖σ p.1 p.2‖))) *
            (1 + ‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖)
              ∂(volume.prod (frameVolume e)) := by
  have hvs : IsSmoothFunctionFamily fun (_ : ℝ) => v := LargeField.isSmoothFunctionFamily_const hv
  have hvl := exists_norm_pathDerivs_const_le he hv
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  obtain ⟨C₁, h1⟩ := hσ.exists_norm_vortex_le (v := fun _ => v) hn hn1 hvs hvl (fun _ => hv1) hκ hg
  obtain ⟨D₀, hD₀, h2⟩ := hσ.exists_norm_vortexForm_sub_gradient_le hn1 hC hK
  obtain ⟨C₃, hC₃, h3⟩ := exists_abs_integral_timeCurvature_add_le (he := he) hv
  -- bounds for the cut-off
  obtain ⟨X, hXn, hX0, hX1⟩ : ∃ X, 0 ≤ X ∧ (∀ t y, |χ t y| ≤ X) ∧
      ∀ t y h, ‖h‖ = 1 → |pathDeriv e χ t y h| ≤ X := by
    obtain ⟨M₀, hM₀⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
    have hM₁ (k : Fin 4) := (hχ.pathDeriv he (unit k)).2.1.exists_bound_of_continuous
      (hχ.pathDeriv he (unit k)).1.continuous
    choose M₁ hM₁ using hM₁
    refine ⟨max M₀ (4 * ∑ k, |M₁ k|), le_max_of_le_right (by positivity),
      fun t y => (hM₀ (t, y)).trans (le_max_left _ _), fun t y h hh => ?_⟩
    refine (norm_pathDeriv_le (f := χ) (C := ∑ k, |M₁ k|) (fun k => ?_) h).trans ?_
    · exact (hM₁ k (t, y)).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (M₁ i)) (Finset.mem_univ k)))
    · rw [hh, mul_one]
      exact le_max_right _ _
  obtain ⟨a, ha⟩ : ∃ a, a = X * (2 * κ * C + 4 * κ * C ^ 3 * K) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  refine ⟨C₃ * (X * (2 * κ * C) * (|C₁| + 1)) + (8 * κ * C ^ 2 * K * X + 2 * a * (D₀ + 1)),
    by positivity, fun ρ A hρ hA => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set S := tsupport fun p : ℝ × Y => χ p.1 p.2
  set α := fun p : ℝ × Y => ‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖
  set x := fun p : ℝ × Y => Real.exp (-(δ * (ρ * ‖σ p.1 p.2‖)))
  have hD := isSmoothFunctionFamily_deficit (v := fun _ => v) (ρ := ρ) hg hn hn1 hvs
    (fun _ => hv1) hσ.contMDiff hσ.imQ_mul
  have hG : IsSmoothFunctionFamily fun t y => g (ρ * ‖σ t y‖ : ℝ) :=
    contMDiff_profile (v := fun _ => v) hg hn hn1 hvs (fun _ => hv1) hσ.contMDiff hσ.imQ_mul
  have hf : IsTestField S fun t y => χ t y * deficit κ g ρ σ t y :=
    IsTestField.bilin (.mul ℝ ℝ) ⟨hχ.1, hχ.2.1, subset_rfl⟩ hD
  have hf1 : IsTestField Set.univ fun t y => χ t y * deficit κ g ρ σ t y :=
    ⟨hf.1, hf.2.1, Set.subset_univ _⟩
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have hA0 := (contMDiff_vortexForm_vortexSpinor (κ := κ) (v := fun _ => v) hg hρ0 hn hn1 hvs
    (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul).1
  have := isFiniteMeasure_frameVolume he
  have hx : IntegrableOn (fun p => x p * (1 + α p)) S (volume.prod (frameVolume e)) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      hσ.contMDiff.continuous.norm)).neg).mul (continuous_const.add
        (hA.continuous.sub hA0.continuous).norm)).continuousOn.integrableOn_compact hχ.2.1
  -- the derivatives of the product
  have hoff (p : ℝ × Y) (hp : p ∉ S) (h : ℍ[ℝ]) :
      pathDeriv e (fun t y => χ t y * deficit κ g ρ σ t y) p.1 p.2 h = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => pathDeriv e
      (fun t y => χ t y * deficit κ g ρ σ t y) p.1 p.2 h) fun h4 => hp ((hf.pathDeriv he h).2.2 h4)
  set f : ℝ → Y → ℝ := fun t y => χ t y * deficit κ g ρ σ t y
  set Γ : ℝ → Y → ℝ := fun t y => g (ρ * ‖σ t y‖ : ℝ)
  set W : ℝ × Y → ℝ := fun p => ∑ k, v p.2 k * (deriv (fun s => f s p.2) p.1 *
    imPart (A p.1 p.2) k - frameDeriv e k (f p.1) p.2 * (A p.1 p.2).re)
  set m : ℝ × Y → ℝ := fun p => χ p.1 p.2 * (pathDeriv e (deficit κ g ρ σ) p.1 p.2 1 *
      pathDeriv e Γ p.1 p.2 1 + pathDeriv e (deficit κ g ρ σ) p.1 p.2 (imQ (v p.2)) *
        pathDeriv e Γ p.1 p.2 (imQ (v p.2)))
  have hT (p : ℝ × Y) (h : ℍ[ℝ]) : pathDeriv e f p.1 p.2 h = pathDeriv e χ p.1 p.2 h *
      deficit κ g ρ σ p.1 p.2 + χ p.1 p.2 * pathDeriv e (deficit κ g ρ σ) p.1 p.2 h :=
    pathDeriv_mul (hχ.1.mdifferentiableAt (x := (p.1, p.2)) (by simp))
      (hD.mdifferentiableAt (by simp)) h
  have hδ (p : ℝ × Y) := deficit_mem hκ hρ0.le hC σ p.1 p.2
  have hρ3 : ρ ^ 2 ≤ ρ ^ 3 := pow_le_pow_right₀ hρ (by norm_num)
  have hx0 (p : ℝ × Y) : 0 ≤ x p := (Real.exp_pos _).le
  have hα0 (p : ℝ × Y) : 0 ≤ α p := norm_nonneg _
  have hT' (p : ℝ × Y) (h : ℍ[ℝ]) (hh : ‖h‖ = 1) : |pathDeriv e f p.1 p.2 h| ≤ a * ρ ^ 3 * x p := by
    have h4 := abs_pathDeriv_deficit_le (v := fun _ => v) hg hρ0 hn hn1 hvs (fun _ => hv1)
      hσ.contMDiff hσ.imQ_mul hκ hC hK p.1 p.2 h
    rw [hh, mul_one] at h4
    have h5 : |deficit κ g ρ σ p.1 p.2| ≤ 2 * κ * C * ρ ^ 3 * x p := by
      rw [abs_of_nonneg (hδ p).1]
      exact (hδ p).2.trans (mul_le_mul_of_nonneg_right (by gcongr) (hx0 p))
    rw [hT]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, ha]
    calc |pathDeriv e χ p.1 p.2 h| * |deficit κ g ρ σ p.1 p.2| +
          |χ p.1 p.2| * |pathDeriv e (deficit κ g ρ σ) p.1 p.2 h| ≤
        X * (2 * κ * C * ρ ^ 3 * x p) + X * (4 * κ * C ^ 3 * K * ρ ^ 3 * x p) :=
          add_le_add (mul_le_mul (hX1 _ _ h hh) h5 (abs_nonneg _) hXn)
            (mul_le_mul (hX0 _ _) h4 (abs_nonneg _) hXn)
      _ = _ := by ring
  have hΓ (p : ℝ × Y) (h : ℍ[ℝ]) (hh : ‖h‖ = 1) : |pathDeriv e Γ p.1 p.2 h| ≤ C * K * ρ := by
    have h4 := abs_pathDeriv_profile_le (v := fun _ => v) hg hρ0 hn hn1 hvs (fun _ => hv1)
      hσ.contMDiff hσ.imQ_mul hC hK p.1 p.2 h
    rwa [hh, mul_one] at h4
  have hv2 (p : ℝ × Y) : ‖imQ (v p.2)‖ = 1 := norm_imQ (hv1 p.2)
  have hWT (p : ℝ × Y) : W p = pathDeriv e f p.1 p.2 1 * ⟪imQ (v p.2), A p.1 p.2⟫ -
      pathDeriv e f p.1 p.2 (imQ (v p.2)) * (A p.1 p.2).re := by
    have h4 : pathDeriv e f p.1 p.2 1 = deriv (fun s => f s p.2) p.1 :=
      pathDeriv_unit_zero f p.1 p.2
    rw [pathDeriv_imQ, ← sum_mul_sub_eq, h4]
  have hW (p : ℝ × Y) (hp : p ∈ S) : |W p - 2 * m p| ≤
      (8 * κ * C ^ 2 * K * X + 2 * a * (D₀ + 1)) * ρ ^ 3 * (x p * (1 + α p)) := by
    set R := A p.1 p.2 - 2 * (imQ (v p.2) * pathGradient e Γ p.1 p.2) with hR
    have h4 : ‖R‖ ≤ D₀ + α p := by
      have h5 := norm_add_le_of_le (h2 ρ hρ0 p.1 p.2 (hχ.2.2 hp)) (le_refl (α p))
      refine le_trans (le_of_eq ?_) h5
      rw [hR]
      congr 1
      abel
    obtain ⟨h5, h6⟩ := inner_sub_eq (hv1 p.2) (pathGradient e Γ p.1 p.2) (A p.1 p.2)
    obtain ⟨h7, h8⟩ := pathGradient_components Γ p.1 p.2 (v p.2)
    rw [← hR, h7] at h5
    rw [← hR, h8] at h6
    have h9 : W p - 2 * m p = 2 * deficit κ g ρ σ p.1 p.2 *
        (pathDeriv e χ p.1 p.2 1 * pathDeriv e Γ p.1 p.2 1 +
          pathDeriv e χ p.1 p.2 (imQ (v p.2)) * pathDeriv e Γ p.1 p.2 (imQ (v p.2))) +
        (pathDeriv e f p.1 p.2 1 * ⟪imQ (v p.2), R⟫ -
          pathDeriv e f p.1 p.2 (imQ (v p.2)) * R.re) := by
      rw [hWT, h5, h6]
      simp only [m, hT]
      ring
    have h10 : |deficit κ g ρ σ p.1 p.2| ≤ 2 * κ * C * ρ ^ 2 * x p := by
      rw [abs_of_nonneg (hδ p).1]
      exact (hδ p).2
    have h11 (h : ℍ[ℝ]) (hh : ‖h‖ = 1) :
        |pathDeriv e χ p.1 p.2 h * pathDeriv e Γ p.1 p.2 h| ≤ X * (C * K * ρ) :=
      (abs_mul _ _).trans_le (mul_le_mul (hX1 _ _ h hh) (hΓ p h hh) (abs_nonneg _) hXn)
    have h12 : |2 * deficit κ g ρ σ p.1 p.2 *
        (pathDeriv e χ p.1 p.2 1 * pathDeriv e Γ p.1 p.2 1 +
          pathDeriv e χ p.1 p.2 (imQ (v p.2)) * pathDeriv e Γ p.1 p.2 (imQ (v p.2)))| ≤
        8 * κ * C ^ 2 * K * X * ρ ^ 3 * x p := by
      rw [abs_mul, abs_mul, abs_two]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h10 zero_le_two)
        ((abs_add_le _ _).trans (add_le_add (h11 1 norm_one) (h11 _ (hv2 p)))) (abs_nonneg _)
          (mul_nonneg zero_le_two (mul_nonneg (by positivity) (hx0 p)))).trans_eq (by ring)
    have h13 : |pathDeriv e f p.1 p.2 1 * ⟪imQ (v p.2), R⟫| ≤ a * ρ ^ 3 * x p * (D₀ + α p) := by
      rw [abs_mul]
      refine mul_le_mul (hT' p 1 norm_one) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
        (mul_nonneg (by positivity) (hx0 p))
      rwa [hv2, one_mul]
    have h14 : |pathDeriv e f p.1 p.2 (imQ (v p.2)) * R.re| ≤ a * ρ ^ 3 * x p * (D₀ + α p) := by
      rw [abs_mul]
      exact mul_le_mul (hT' p _ (hv2 p)) ((abs_imPart_le R 0).2.trans h4) (abs_nonneg _)
        (mul_nonneg (by positivity) (hx0 p))
    rw [h9]
    refine (abs_add_le _ _).trans ((add_le_add h12 ((abs_sub _ _).trans
      (add_le_add h13 h14))).trans ?_)
    have h15 : 0 ≤ ρ ^ 3 * x p := mul_nonneg (by positivity) (hx0 p)
    have h16 : 0 ≤ 8 * κ * C ^ 2 * K * X * (ρ ^ 3 * x p) * α p := by
      have := hα0 p
      positivity
    have h17 : 0 ≤ 2 * a * (ρ ^ 3 * x p) * (1 + D₀ * α p) := by
      have := hα0 p
      positivity
    linarith
  have hH (p : ℝ × Y) (hp : p ∈ S) : |f p.1 p.2| * ‖A p.1 p.2‖ ≤
      X * (2 * κ * C) * (|C₁| + 1) * ρ ^ 3 * (x p * (1 + α p)) := by
    have h4 : |f p.1 p.2| ≤ X * (2 * κ * C * ρ ^ 2 * x p) := by
      rw [show f p.1 p.2 = χ p.1 p.2 * deficit κ g ρ σ p.1 p.2 from rfl, abs_mul,
        abs_of_nonneg (hδ p).1]
      exact mul_le_mul (hX0 _ _) (hδ p).2 (hδ p).1 hXn
    have h5 : ‖A p.1 p.2‖ ≤ (|C₁| + 1) * ρ * (1 + α p) := by
      have h6 := norm_add_le_of_le (le_refl (α p)) ((h1 ρ hρ p.1 p.2).1.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) hρ0.le))
      rw [sub_add_cancel] at h6
      have h7 : α p ≤ ρ * α p := le_mul_of_one_le_left (hα0 p) hρ
      have h8 : 0 ≤ |C₁| * ρ * α p := by
        have := hα0 p
        positivity
      linarith
    refine (mul_le_mul h4 h5 (norm_nonneg _) (mul_nonneg hXn
      (mul_nonneg (by positivity) (hx0 p)))).trans_eq (by ring)
  -- the integrals
  have hvc : Continuous fun p : ℝ × Y => imQ (v p.2) := imQCLM.continuous.comp hvs.continuous
  have hE : Continuous fun p : ℝ × Y => timeCurvature e A p.1 p.2 ⬝ᵥ v p.2 :=
    (isSmoothFunctionFamily_timeCurvature (he := he) hA).continuous.dotProduct hvs.continuous
  have hfW (p : ℝ × Y) (hp : p ∉ S) : W p = 0 := by
    rw [hWT, hoff p hp, hoff p hp, zero_mul, zero_mul, sub_zero]
  have hfm (p : ℝ × Y) (hp : p ∉ S) : m p = 0 := by
    simp only [m]
    rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => χ p.1 p.2) hp, zero_mul]
  have i1 : Integrable (fun p : ℝ × Y => f p.1 p.2 * (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2))
      (volume.prod (frameVolume e)) :=
    (hf.1.continuous.mul hE).integrable_of_hasCompactSupport hf.2.1.mul_right
  have i2 : Integrable W (volume.prod (frameVolume e)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.intro' hχ.2.1 (isClosed_tsupport _) hfW)
    simp only [funext hWT]
    exact ((continuous_pathDeriv (he := he) hf.1 (q := fun _ _ => 1) continuous_const).mul
      (hvc.inner hA.continuous)).sub ((continuous_pathDeriv (he := he) hf.1
        (q := fun _ y => imQ (v y)) hvc).mul (Quaternion.continuous_re.comp hA.continuous))
  have i3 : Integrable m (volume.prod (frameVolume e)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.intro' hχ.2.1 (isClosed_tsupport _) hfm)
    exact hχ.1.continuous.mul (((continuous_pathDeriv (he := he) hD (q := fun _ _ => 1)
      continuous_const).mul (continuous_pathDeriv (he := he) hG (q := fun _ _ => 1)
        continuous_const)).add ((continuous_pathDeriv (he := he) hD
          (q := fun _ y => imQ (v y)) hvc).mul (continuous_pathDeriv (he := he) hG
            (q := fun _ y => imQ (v y)) hvc)))
  have h4 := h3 A f hA hf1
  have h5 := abs_integral_le_setIntegral (μ := volume.prod (frameVolume e)) hS
    (f := fun p => W p - 2 * m p) (fun p hp => by rw [hfW p hp, hfm p hp, mul_zero, sub_zero])
    (hx.const_mul _) hW
  have h6 := (le_abs_self _).trans (abs_integral_le_setIntegral (μ := volume.prod (frameVolume e))
    hS (f := fun p => |f p.1 p.2| * ‖A p.1 p.2‖) (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) fun h => hp
        (hf.2.2 h), abs_zero, zero_mul])
    (hx.const_mul _) fun p hp => (abs_of_nonneg (by positivity)).trans_le (hH p hp))
  have h7 (p : ℝ × Y) : ∑ k, v p.2 k * (f p.1 p.2 * timeCurvature e A p.1 p.2 k +
      (deriv (fun s => f s p.2) p.1 * imPart (A p.1 p.2) k -
        frameDeriv e k (f p.1) p.2 * (A p.1 p.2).re)) =
      f p.1 p.2 * (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2) + W p := by
    simp only [W, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h7] at h4
  rw [integral_add i1 i2] at h4
  rw [integral_sub i2 (i3.const_mul 2), integral_const_mul, integral_const_mul] at h5
  rw [integral_const_mul] at h6
  have h8 := h4.trans (mul_le_mul_of_nonneg_left h6 hC₃)
  rw [abs_le] at h5 h8 ⊢
  constructor <;> linarith

/-- The curvature of a solution near the vortex. -/
private theorem exists_integral_sq_le (M : ℝ) : ∃ D, 0 ≤ D ∧ ∀ (ρ ε : ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → 0 < ε → ε ≤ 1 →
      IsCloseToVortex he u v κ g ρ σ P B (tsupport fun p : ℝ × Y => χ p.1 p.2) M ε A φ →
        ∫ p : ℝ × Y, ∑ k, (χ p.1 p.2 * timeCurvature e A p.1 p.2 k) ^ 2
          ∂(volume.prod (frameVolume e)) ≤ D * ρ ^ 2 := by
  have hvs : IsSmoothFunctionFamily fun (_ : ℝ) => v := LargeField.isSmoothFunctionFamily_const hv
  obtain ⟨C₁, h1⟩ := hσ.exists_norm_vortex_le (v := fun _ => v) hn hn1 hvs
    (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hκ hg
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_timeCurvature_sq_le (he := he) hn hn1
    (χ := χ) ⟨hχ.1, hχ.2.1, Set.subset_univ _⟩
  obtain ⟨C₄, hC₄, h3⟩ := hσ.exists_integral_exp_le_of_isCompact (v := fun _ => v) hn hn1 hvs
    (fun _ => hv1) hχ.2.1 (fun _ hp _ => hχ.2.2 hp) hC.pos
  set S := tsupport fun p : ℝ × Y => χ p.1 p.2
  obtain ⟨V, hV⟩ : ∃ V, V = (volume.prod (frameVolume e)).real S := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = 3 * M ^ 2 + 2 * C₁ ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = 3 * (2 * C₁ + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a, a = 3 * (5 * κ * C ^ 4 * K ^ 2) ^ 2 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ measureReal_nonneg
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; positivity
  refine ⟨C₂ * (V * a₁ + a₂ + a₃ * C₄ + 2), by positivity, fun ρ ε A φ hρ hε hε1 h4 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hA : IsSmoothFunctionFamily A := h4.contMDiff_form
  rw [mul_assoc]
  refine (h2 A hA).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have := isFiniteMeasure_frameVolume he
  obtain ⟨hA0, hφ0⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) (v := fun _ => v) hg hρ0 hn hn1
    hvs (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have h5 := h4.integral_le
  have h6 (p : ℝ × Y) (hp : p ∈ S) := norm_sq_add_norm_sq_le (norm_imQ (hn1 p.2))
    (h4.norm_curvature_le p hp) (h4.norm_spinor_le p hp) (norm_vortexSpinor_mul_sub_le
      (v := fun _ => v) hκ hC hK hρ hn1 (fun _ => hv1) hσ.imQ_mul hσ.imQ_mul_spinor p.1 p.2)
    (Real.exp_pos _).le (hC.exp_neg_le_one (r := ρ * ‖σ p.1 p.2‖) (by positivity))
    (h1 ρ hρ p.1 p.2) hρ (A := A p.1 p.2)
  rw [← ha₁, ← ha₂, ← ha₃] at h6
  set α := fun p : ℝ × Y => ‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖
  set β := fun p : ℝ × Y => ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖
  set x := fun p : ℝ × Y => Real.exp (-(δ * (ρ * ‖σ p.1 p.2‖)))
  have hα : Continuous α := (hA.continuous.sub hA0.continuous).norm
  have hβ : Continuous β := (h4.contMDiff_spinor.continuous.sub hφ0.continuous).norm
  have hx : Continuous x := Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    hσ.contMDiff.continuous.norm)).neg
  have hi {k : ℝ × Y → ℝ} (hk : Continuous k) : IntegrableOn k S (volume.prod (frameVolume e)) :=
    hk.continuousOn.integrableOn_compact hχ.2.1
  have h7 : ∫ p in S, (a₁ * ρ ^ 2 + a₂ * ρ ^ 2 * β p ^ 2 + (a₃ * ρ ^ 4 * x p + 2 * α p ^ 2))
      ∂(volume.prod (frameVolume e)) = V * (a₁ * ρ ^ 2) +
        a₂ * ρ ^ 2 * ∫ p in S, β p ^ 2 ∂(volume.prod (frameVolume e)) +
          (a₃ * ρ ^ 4 * ∫ p in S, x p ∂(volume.prod (frameVolume e)) +
            2 * ∫ p in S, α p ^ 2 ∂(volume.prod (frameVolume e))) := by
    rw [integral_add (f := fun p => a₁ * ρ ^ 2 + a₂ * ρ ^ 2 * β p ^ 2)
      (g := fun p => a₃ * ρ ^ 4 * x p + 2 * α p ^ 2) (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (f := fun _ => a₁ * ρ ^ 2) (g := fun p => a₂ * ρ ^ 2 * β p ^ 2)
        (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (f := fun p => a₃ * ρ ^ 4 * x p) (g := fun p => 2 * α p ^ 2)
        (hi (by fun_prop)) (hi (by fun_prop)), setIntegral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, smul_eq_mul, hV]
  refine (setIntegral_mono_on (g := fun p => a₁ * ρ ^ 2 + a₂ * ρ ^ 2 * β p ^ 2 +
    (a₃ * ρ ^ 4 * x p + 2 * α p ^ 2)) (hi ((((contMDiff_pathCurvature hn
      hA).continuous.norm.pow 2).add (hA.continuous.norm.pow 2)).add continuous_const))
        (hi (by fun_prop)) hS h6).trans ?_
  rw [h7]
  replace h5 := (integral_add (f := fun p => α p ^ 2) (g := fun p => β p ^ 2) (hi (hα.pow 2))
    (hi (hβ.pow 2))).symm.trans_le h5
  have hα1 : 0 ≤ ∫ p in S, α p ^ 2 ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun p => sq_nonneg _
  have hβ1 : 0 ≤ ∫ p in S, β p ^ 2 ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun p => sq_nonneg _
  have h8 : ∫ p in S, x p ∂(volume.prod (frameVolume e)) ≤ C₄ / ρ ^ 2 := by
    refine le_of_eq_of_le ?_ (h3 ρ hρ0)
    simp only [x, mul_assoc]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a₃ * ρ ^ 4)
  have h10 : a₃ * ρ ^ 4 * (C₄ / ρ ^ 2) = a₃ * C₄ * ρ ^ 2 := by field_simp
  have h11 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have h12 := mul_le_mul_of_nonneg_left (by linarith :
    ∫ p in S, β p ^ 2 ∂(volume.prod (frameVolume e)) ≤ 1) (by positivity : 0 ≤ a₂ * ρ ^ 2)
  have h13 := one_le_pow₀ hρ (n := 2)
  linarith

omit hC hK in
/-- **The velocity of a solution** near a holomorphic curve that moves with the time. -/
theorem IsNormalSection.exists_integral_velocity_le (hχ0 : ∀ t y, 0 ≤ χ t y) {p₀ : ℝ × Y}
    (h0 : σ p₀.1 p₀.2 = 0) (hp : 0 < χ p₀.1 p₀.2) (h1 : deriv (fun s => σ s p₀.2) p₀.1 ≠ 0)
    (M : ℝ) : ∃ c D ρ₀ : ℝ, 0 < c ∧ ∀ (ρ ε : ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
      ρ₀ ≤ ρ → 0 < ε → ε ≤ 1 → 1 ≤ ρ * ε →
      IsCloseToVortex he u v κ g ρ σ P B (tsupport fun p : ℝ × Y => χ p.1 p.2) M ε A φ →
        ∫ p : ℝ × Y, χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖φ p.1 p.2‖ ^ 2) *
          (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2) ∂(volume.prod (frameVolume e)) ≤
            (D * ε - c) * ρ ^ 2 := by
  have hvs : IsSmoothFunctionFamily fun (_ : ℝ) => v := LargeField.isSmoothFunctionFamily_const hv
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds (v := fun _ => v) hn hn1 hvs
    (exists_norm_pathDerivs_const_le he hv)
  obtain ⟨D₁, hD₁, h2⟩ := hσ.exists_abs_integral_deficit_le hn hn1 hv hv1 hκ hg hC hK hχ
  obtain ⟨D₂, hD₂, h3⟩ := exists_integral_sq_le hn hn1 hv hv1 hσ hκ hg hC hK hχ M
  obtain ⟨D₃, hD₃, h4⟩ := exists_abs_sub_deficit_le hκ hC hK (fun _ => hv1) hσ.imQ_mul
    hσ.imQ_mul_spinor
  obtain ⟨D₄, hD₄, h5⟩ := hσ.exists_integral_exp_le_of_isCompact (v := fun _ => v) hn hn1 hvs
    (fun _ => hv1) hχ.2.1 (fun _ hp _ => hχ.2.2 hp) hC.pos
  obtain ⟨c, ρ₁, hc, h6⟩ := hσ.exists_le_integral_deficit (v := fun _ => v) hn hn1 hvs
    (fun _ => hv1) hκ hg hχ hχ0 h0 hp h1
  set S := tsupport fun p : ℝ × Y => χ p.1 p.2
  obtain ⟨V, hV⟩ : ∃ V, V = (volume.prod (frameVolume e)).real S := ⟨_, rfl⟩
  refine ⟨2 * c, D₁ * (2 * D₄ + 1) + D₃ ^ 2 * (V + 1) + D₂, max 1 ρ₁, by positivity,
    fun ρ ε A φ hρ hε hε1 hρε h7 => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA : IsSmoothFunctionFamily A := h7.contMDiff_form
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have := isFiniteMeasure_frameVolume he
  obtain ⟨hA0, hφ0⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) (v := fun _ => v) hg hρ0 hn hn1
    hvs (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hD := isSmoothFunctionFamily_deficit (v := fun _ => v) (ρ := ρ) hg hn hn1 hvs
    (fun _ => hv1) hσ.contMDiff hσ.imQ_mul
  have h8 := h7.integral_le
  have h9 := h3 ρ ε A φ hρ1 hε hε1 h7
  have h10 := h2 ρ A hρ1 hA
  have h11 := h6 ρ ((le_max_right _ _).trans hρ) hρ0
  set α := fun p : ℝ × Y => ‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖
  set β := fun p : ℝ × Y => ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖
  set x := fun p : ℝ × Y => Real.exp (-(δ * (ρ * ‖σ p.1 p.2‖)))
  have hα : Continuous α := (hA.continuous.sub hA0.continuous).norm
  have hβ : Continuous β := (h7.contMDiff_spinor.continuous.sub hφ0.continuous).norm
  have hx : Continuous x := Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    hσ.contMDiff.continuous.norm)).neg
  have hi {k : ℝ × Y → ℝ} (hk : Continuous k) : IntegrableOn k S (volume.prod (frameVolume e)) :=
    hk.continuousOn.integrableOn_compact hχ.2.1
  replace h8 := (integral_add (f := fun p => α p ^ 2) (g := fun p => β p ^ 2) (hi (hα.pow 2))
    (hi (hβ.pow 2))).symm.trans_le h8
  have hα1 : 0 ≤ ∫ p in S, α p ^ 2 ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun p => sq_nonneg _
  have hβ1 : 0 ≤ ∫ p in S, β p ^ 2 ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun p => sq_nonneg _
  -- the deficit of the vortex
  have h12 : ∫ p in S, x p * (1 + α p) ∂(volume.prod (frameVolume e)) ≤ (2 * D₄ + 1) * (ε / ρ) := by
    refine (integral_mul_one_add_le (hi hx) (hi (hα.pow 2)) (fun p => (Real.exp_pos _).le)
      (fun p => hC.exp_neg_le_one (r := ρ * ‖σ p.1 p.2‖) (by positivity)) (fun p => norm_nonneg _)
        hρε).trans ?_
    have h13 : 2 * (ρ * ε) * ∫ p in S, x p ∂(volume.prod (frameVolume e)) ≤ 2 * D₄ * (ε / ρ) := by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * (ρ * ε))).trans_eq
        (b := 2 * (ρ * ε) * (D₄ / ρ ^ 2)) (by field_simp)
      refine le_of_eq_of_le ?_ (h5 ρ hρ0)
      simp only [x, mul_assoc]
    have h14 : (2 * (ρ * ε))⁻¹ * ∫ p in S, α p ^ 2 ∂(volume.prod (frameVolume e)) ≤ ε / ρ := by
      refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ ε ^ 2) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (half_le_self (by positivity : 0 ≤ ε / ρ))
      field_simp
    linarith
  -- the deficit of the solution
  have hE := isSmoothFunctionFamily_timeCurvature (he := he) hA
  have hq : Integrable (fun p : ℝ × Y => ∑ k, (χ p.1 p.2 * timeCurvature e A p.1 p.2 k) ^ 2)
      (volume.prod (frameVolume e)) := by
    refine integrable_finsetSum _ fun k _ => Continuous.integrable_of_hasCompactSupport
      ((hχ.1.continuous.mul ((continuous_apply k).comp hE.continuous)).pow 2) ?_
    exact .intro' hχ.2.1 (isClosed_tsupport _) fun p hp => by
      simp [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => χ p.1 p.2) hp]
  have h13 := abs_integral_le_add (μ := volume.prod (frameVolume e)) hS
    (f := fun p => χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖φ p.1 p.2‖ ^ 2 - deficit κ g ρ σ p.1 p.2) *
      (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2)) (k := fun p => D₃ ^ 2 * (1 + ρ ^ 2 * β p ^ 2))
    (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => χ p.1 p.2) hp, zero_mul,
        zero_mul]) (hi (by fun_prop)) hq (fun p => by positivity) hε.le fun p hp => by
    have h13 := h4 ρ hρ1 p.1 p.2 (φ p.1 p.2) (h7.norm_spinor_le p hp)
    have h14 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => χ p.1 p.2 * timeCurvature e A p.1 p.2 k) (v p.2)
    rw [show ∑ k, v p.2 k ^ 2 = 1 by rw [← hv1 p.2, dotProduct]; simp only [sq], mul_one] at h14
    have h15 := abs_mul_le hε h13 h14
    rw [mul_pow] at h15
    refine le_of_eq_of_le (congrArg abs ?_) h15
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h14 : ∫ p in S, D₃ ^ 2 * (1 + ρ ^ 2 * β p ^ 2) ∂(volume.prod (frameVolume e)) ≤
      D₃ ^ 2 * (V + 1) * (ρ ^ 2 * ε ^ 2) := by
    rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun p => ρ ^ 2 * β p ^ 2)
      (hi continuous_const) (hi (by fun_prop)), integral_const_mul, setIntegral_const, smul_eq_mul,
      mul_one, ← hV, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D₃)
    have h15 : V ≤ V * (ρ ^ 2 * ε ^ 2) := by
      refine le_mul_of_one_le_right (hV ▸ measureReal_nonneg) ?_
      rw [← mul_pow]
      exact one_le_pow₀ hρε
    have h16 := mul_le_mul_of_nonneg_left (by linarith :
      ∫ p in S, β p ^ 2 ∂(volume.prod (frameVolume e)) ≤ ε ^ 2) (sq_nonneg ρ)
    linarith
  have h15 := mul_le_mul_of_nonneg_left h14 (inv_nonneg.2 hε.le)
  have h16 : ε⁻¹ * (D₃ ^ 2 * (V + 1) * (ρ ^ 2 * ε ^ 2)) = D₃ ^ 2 * (V + 1) * ε * ρ ^ 2 := by
    field_simp
  have h17 := mul_le_mul_of_nonneg_left h9 hε.le
  have h18 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ D₁ * ρ ^ 3)
  have h19 : D₁ * ρ ^ 3 * ((2 * D₄ + 1) * (ε / ρ)) = D₁ * (2 * D₄ + 1) * ε * ρ ^ 2 := by
    field_simp
  have hEv : Continuous fun p : ℝ × Y => timeCurvature e A p.1 p.2 ⬝ᵥ v p.2 :=
    hE.continuous.dotProduct hvs.continuous
  have i1 : Integrable (fun p : ℝ × Y => χ p.1 p.2 * deficit κ g ρ σ p.1 p.2 *
      (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2)) (volume.prod (frameVolume e)) :=
    ((hχ.1.continuous.mul hD.continuous).mul hEv).integrable_of_hasCompactSupport
      hχ.2.1.mul_right.mul_right
  have i2 : Integrable (fun p : ℝ × Y => χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖φ p.1 p.2‖ ^ 2 -
      deficit κ g ρ σ p.1 p.2) * (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2))
        (volume.prod (frameVolume e)) :=
    ((hχ.1.continuous.mul ((continuous_const.sub (h7.contMDiff_spinor.continuous.norm.pow 2)).sub
      hD.continuous)).mul hEv).integrable_of_hasCompactSupport hχ.2.1.mul_right.mul_right
  have h20 : ∫ p : ℝ × Y, χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖φ p.1 p.2‖ ^ 2) *
      (timeCurvature e A p.1 p.2 ⬝ᵥ v p.2) ∂(volume.prod (frameVolume e)) = _ :=
    (integral_congr_ae (.of_forall fun p => by ring)).trans (integral_add i1 i2)
  rw [h20]
  rw [abs_le] at h10 h13
  linarith [h10.2, h13.2]

end Deficit

end SeibergWitten.VortexSurface
