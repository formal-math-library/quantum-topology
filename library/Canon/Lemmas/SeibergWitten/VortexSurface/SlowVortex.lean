/-
The explicit vortex along a holomorphic curve changes slowly along the curve.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.FormDerivative

/-!
# The vortex changes slowly along the curve

The connection and the spinor of the vortex of width `ρ⁻¹` along the zeros of a section `σ` are of
size `ρ`, and their derivatives are of size `ρ ^ 2` near the curve. Along a field of planes that is
nearly tangent to the curve they change less: there the derivatives of both are of size `ρ`, as is
the part of the curvature across the planes.

## Main results

* `SeibergWitten.VortexSurface.HasFieldBounds.norm_pathDeriv_le_of_plane`: along the planes the
  section changes slowly.
* `SeibergWitten.VortexSurface.norm_pathDeriv_vortexSpinor_le`: the derivatives of the spinor.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathCurvature_add_le`: the curvature is a
  multiple of the field of planes, up to a term of size `ρ`.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_forall_isSlowAlong`: the vortex changes slowly
  along the curve.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  {t : ℝ} {y : Y} {K C : ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative is adjoint to the normal vector. -/
theorem inner_pathDeriv_eq_inner_normalVector (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h w : ℍ[ℝ]) :
    ⟪pathDeriv e σ t y h, w⟫ = ⟪normalVector e σ t y w, h⟫ := by
  rw [pathDeriv_eq_sum, normalVector, sum_inner, sum_inner]
  simp only [real_inner_smul_left, mul_comm]

/-- Along planes that are nearly tangent to the curve the section changes slowly. -/
theorem HasFieldBounds.norm_pathDeriv_le_of_plane (hK : HasFieldBounds he u v σ P B K)
    (hn1 : direction he u y ⬝ᵥ direction he u y = 1) (hv1 : v t y ⬝ᵥ v t y = 1) (hC : 0 ≤ C)
    {m : Fin 3 → ℝ} (hm1 : m ⬝ᵥ m = 1)
    (hm2 : ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ m - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)
    {h : ℍ[ℝ]} (hh : imQ (v t y) * h = -(h * imQ m)) :
    ‖pathDeriv e σ t y h‖ ≤ (C + K) * ‖σ t y‖ * ‖h‖ := by
  set q := pathDeriv e σ t y h with hq
  set a := alphaPart (v t y) (direction he u y) q with ha
  have hav : imQ (v t y) * a = a * imQ (direction he u y) := imQ_mul_alphaPart hv1 hn1
  have h1 : ‖a‖ ^ 2 = ⟪normalVector e σ t y a, h⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_pathDeriv_eq_inner_normalVector, ← hq]
    exact inner_alphaPart_left hv1 hn1 hav q
  have h2 := hm2 a hav
  set N := normalVector e σ t y a
  have h3 : ⟪N, h⟫ = -⟪N, h⟫ + ⟪imQ (v t y) * (N * imQ m - imQ (v t y) * N), h⟫ := by
    have h4 : ⟪imQ (v t y) * (N * imQ m), h⟫ = ⟪N, h⟫ := by
      rw [inner_imQ_mul, hh, inner_neg_right, neg_neg, inner_mul_imQ_mul_imQ hm1]
    rw [mul_sub, inner_sub_left, h4, ← mul_assoc (imQ (v t y)) (imQ (v t y)),
      imQ_mul_self_of_dotProduct_self hv1, neg_one_mul, inner_neg_left]
    ring
  have h4 : ‖a‖ ≤ C * ‖σ t y‖ * ‖h‖ := by
    have h5 := (le_abs_self _).trans (abs_real_inner_le_norm
      (imQ (v t y) * (N * imQ m - imQ (v t y) * N)) h)
    rw [norm_mul, norm_imQ hv1, one_mul] at h5
    have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
    obtain h0 | h0 := (norm_nonneg a).eq_or_lt
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      have h7 : 0 ≤ C * ‖σ t y‖ * ‖a‖ * ‖h‖ := by positivity
      nlinarith
  have h5 := hK.norm_betaPart_le t y h
  have h6 := norm_add_le_of_le h4 h5
  rw [alphaPart_add_betaPart] at h6
  linarith

/-- The functions of the radius in the derivative of the second part of the spinor. -/
theorem HasRadialBounds.radius_mul_abs_add_le {g : ℂ → ℝ} {δ r : ℝ} (hC : HasRadialBounds g C δ)
    (hr : 0 ≤ r) : r * |Real.exp (-g r) * slope g r + Real.exp (g r) * (2 + r ^ 2 * slope g r)| ≤
      4 * C ^ 2 := by
  have hC0 := hC.nonneg
  have h1 := abs_add_le (Real.exp (-g r) * slope g r) (Real.exp (g r) * (2 + r ^ 2 * slope g r))
  rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp] at h1
  have h2 : |2 + r ^ 2 * slope g r| ≤ 3 * C := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
    linarith [hC.one_le, hC.sq_mul_slope_le hr]
  have h3 := mul_le_mul (hC.radius_mul_exp_le hr) h2 (abs_nonneg _) hC0
  linarith [mul_le_mul_of_nonneg_left h1 hr, hC.radius_mul_exp_neg_mul_slope_le hr]

section Vortex

variable {κ ρ δ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (h1 : 1 ≤ ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
  (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K)

include hg h1 hn hn1 hv hv1 hσ hσv hB hC hK

omit hg h1 hn hv hv1 hσ hB hC hK in
/-- The part of the spinor of the vortex in the second line. -/
theorem betaPart_vortexSpinor
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) (t : ℝ) (y : Y) :
    betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y) =
      (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
        Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • B t y := by
  have h2 (q : ℍ[ℝ]) : q * imQ (direction he u y) * imQ (direction he u y) = -q := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one]
  rw [vortexSpinor, betaPart, mul_add, mul_smul_comm, mul_smul_comm, hσv, hBv, add_mul,
    smul_mul_assoc, smul_mul_assoc, neg_mul, h2, h2]
  module

omit hC hK in
/-- The derivatives of the part of the spinor in the second line. -/
theorem pathDeriv_betaPart_vortexSpinor
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => betaPart (v s z) (direction he u z)
      (vortexSpinor κ g ρ σ B s z)) t y h =
        (√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
          Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • pathDeriv e B t y h -
      (√(κ / 2) * ρ ^ 2 * ⟪pathDeriv e σ t y h, σ t y⟫ *
        (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
          Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))) •
            B t y := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => (fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ])) p.1 p.2 := contMDiff_const
  have h4 := (contMDiff_vortexForm_vortexSpinor (P := fun _ _ => 0) (κ := κ) hg hρ hn hn1 hv hv1
    hσ h3 hB hσv).2.mdifferentiableAt (x := (t, y)) (by simp)
  have h5 := (contMDiff_vortexForm_vortexSpinor (P := fun _ _ => 0) (B := fun _ _ => 0) (κ := κ)
    hg hρ hn hn1 hv hv1 hσ h3 h3 hσv).2.mdifferentiableAt (x := (t, y)) (by simp)
  have h6 := pathDeriv_vortexSpinor (κ := κ) hg hρ hn hn1 hv hv1 hσ hσv hB t y h
  have h7 := pathDeriv_vortexSpinor (B := fun _ _ => 0) (κ := κ) hg hρ hn hn1 hv hv1 hσ hσv h3 t y h
  have h8 : vortexSpinor κ g ρ σ B = fun s z => vortexSpinor κ g ρ σ (fun _ _ => 0) s z +
      betaPart (v s z) (direction he u z) (vortexSpinor κ g ρ σ B s z) := by
    funext s z
    rw [betaPart_vortexSpinor hn1 hσv hBv, vortexSpinor, vortexSpinor, smul_zero, add_zero]
  have h9 : (fun s z => betaPart (v s z) (direction he u z) (vortexSpinor κ g ρ σ B s z)) =
      fun s z => vortexSpinor κ g ρ σ B s z - vortexSpinor κ g ρ σ (fun _ _ => 0) s z := by
    funext s z
    nth_rw 2 [h8]
    rw [add_sub_cancel_left]
  have h10 := pathDeriv_add (e := e) (f := vortexSpinor κ g ρ σ fun _ _ => 0)
    (g := fun s z => betaPart (v s z) (direction he u z) (vortexSpinor κ g ρ σ B s z)) h5
    (by rw [show (fun p : ℝ × Y => betaPart (v p.1 p.2) (direction he u p.2)
      (vortexSpinor κ g ρ σ B p.1 p.2)) = _ from funext fun p => congrFun₂ h9 p.1 p.2]
        exact h4.sub h5) h
  rw [← h8, h6, h7, pathDeriv_const, smul_zero, smul_zero, add_zero, sub_zero, add_sub_assoc,
    add_right_inj] at h10
  exact h10.symm

/-- The derivatives of the part of the spinor in the second line are of size `ρ`. -/
theorem norm_pathDeriv_betaPart_vortexSpinor_le
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : ‖pathDeriv e (fun s z => betaPart (v s z) (direction he u z)
        (vortexSpinor κ g ρ σ B s z)) t y h‖ ≤ √(κ / 2) * (5 * C ^ 2 * K ^ 2) * (ρ * ‖h‖) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  rw [pathDeriv_betaPart_vortexSpinor hg h1 hn hn1 hv hv1 hσ hσv hB hBv]
  refine (norm_sub_le_of_le (r₁ := √(κ / 2) * (C ^ 2 * (K * ‖h‖)))
    (r₂ := √(κ / 2) * (4 * C ^ 2 * (ρ * (K * (K * ‖h‖))))) ?_ ?_).trans ?_
  · rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg hr), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC.one_sub_mul_exp_neg_le_const hr)
      (hK.norm_deriv_spinor_le t y h) (norm_nonneg _) (sq_nonneg C)) (Real.sqrt_nonneg _)
  · rw [norm_smul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs ⟪_, _⟫, Real.norm_eq_abs (_ + _)]
    have h3 := hC.radius_mul_abs_add_le hr
    have hX := abs_nonneg (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
        Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))
    generalize |Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) + _| = X at h3 hX ⊢
    have hB1 := hK.norm_spinor_le t y
    calc _ ≤ √(κ / 2) * ρ ^ 2 * (K * ‖h‖ * ‖σ t y‖) * X * K := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hK.norm_deriv_le t y h) (norm_nonneg _))
      _ = √(κ / 2) * ((ρ * ‖σ t y‖ * X) * (ρ * (K * (K * ‖h‖)))) := by ring
      _ ≤ √(κ / 2) * ((4 * C ^ 2) * (ρ * (K * (K * ‖h‖)))) := by gcongr
  · have a1 : K * ‖h‖ ≤ K ^ 2 * ρ * ‖h‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      nlinarith [mul_le_mul hK.one_le h1 zero_le_one hK0]
    have a2 : √(κ / 2) * (C ^ 2 * (K * ‖h‖)) ≤ √(κ / 2) * (C ^ 2 * (K ^ 2 * ρ * ‖h‖)) := by gcongr
    linarith

/-- The derivatives of the spinor of the vortex are of size `ρ ^ 2` only near the curve and in
directions in which the section changes. -/
theorem norm_pathDeriv_vortexSpinor_le
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : ‖pathDeriv e (vortexSpinor κ g ρ σ B) t y h‖ ≤
      √(2 * κ) * (2 * C ^ 2) * (ρ ^ 2 / (1 + ρ * ‖σ t y‖) * ‖pathDeriv e σ t y h‖) +
        √(κ / 2) * (5 * C ^ 2 * K ^ 2) * (ρ * ‖h‖) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  obtain ⟨q, hq⟩ : ∃ q, q = ρ ^ 2 / (1 + ρ * ‖σ t y‖) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have h2 : ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ≤ C * q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hC.mul_exp_le _ hr) hq0)
    rw [hq]
    field_simp
  rw [pathDeriv_vortexSpinor hg hρ hn hn1 hv hv1 hσ hσv hB, add_sub_assoc,
    ← pathDeriv_betaPart_vortexSpinor hg h1 hn hn1 hv hv1 hσ hσv hB hBv, ← hq]
  refine norm_add_le_of_le ?_
    (norm_pathDeriv_betaPart_vortexSpinor_le hg h1 hn hn1 hv hv1 hσ hσv hB hC hK hBv t y h)
  set D := ‖pathDeriv e σ t y h‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 : ‖pathDeriv e σ t y h + (ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
      ⟪pathDeriv e σ t y h, σ t y⟫) • σ t y‖ ≤ 2 * C * D := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs,
      Real.norm_eq_abs, ← hD]
    have h4 : ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * |⟪pathDeriv e σ t y h, σ t y⟫| * ‖σ t y‖ ≤
        ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (D * ‖σ t y‖) * ‖σ t y‖ := by
      gcongr
      exact abs_real_inner_le_norm _ _
    have h5 := mul_le_mul_of_nonneg_right (hC.sq_mul_slope_le hr) hD0
    have h6 := mul_le_mul_of_nonneg_right hC.one_le hD0
    linarith
  calc _ = √(2 * κ) * ((ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) * ‖pathDeriv e σ t y h +
        (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y⟫) • σ t y‖) := by ring
    _ ≤ √(2 * κ) * ((C * q) * (2 * C * D)) := by gcongr
    _ = _ := by ring

end Vortex

section Slow

variable [CompactSpace Y] {Ω : Set (ℝ × Y)} {κ d : ℝ} {g : ℂ → ℝ} {m : ℝ → Y → Fin 3 → ℝ}
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hσ hg hκ hn hn1 hv hvl hv1

/-- The curvature of the vortex is a multiple of the field of planes, up to a term of size `ρ`. -/
theorem IsNormalSection.exists_norm_pathCurvature_add_le : ∃ D : ℝ, ∀ ρ, 1 ≤ ρ → ∀ t y,
    (t, y) ∈ Ω → ∃ q : ℝ, 0 ≤ q ∧
      ‖pathCurvature he u (vortexForm he u v g ρ P σ) t y + q • imQ (v t y)‖ ≤ D * ρ := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨c, hc, hcσ⟩ := exists_hasBoundedDerivs_vacuumCurvature hn hn1 ⟨hv, hvl⟩ hv1
  obtain ⟨M, hM⟩ := hc.exists_norm_le []
  have hM' (t : ℝ) (y : Y) : ‖imQ (c t y)‖ ≤ ‖imQCLM‖ * |M| :=
    (imQCLM.le_opNorm (c t y)).trans
      (mul_le_mul_of_nonneg_left ((hM t y).trans (le_abs_self M)) (norm_nonneg _))
  obtain ⟨D, hD⟩ := hσ.exists_norm_pathCurvature_vortex_le hn hn1 hv hv1 hg hκ hC hK
    hc.contMDiff.continuous hM' (hcσ σ hσ.contMDiff hσ.imQ_mul)
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨|D| + ‖imQCLM‖ * |M| + κ / 2 * (C ^ 2) ^ 2 * K ^ 2 + 2 * κ * C * K,
    fun ρ h1 t y hp => ?_⟩
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  refine ⟨2 * κ * ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2),
    mul_nonneg (by positivity) (hC.one_sub_nonneg _ hr), ?_⟩
  have h2 := hD ρ hρ t y hp
  have h3 := vortexSpinor_mul_imQ_mul_star (g := g) (ρ := ρ) hκ (hv1 t y) (hσ.imQ_mul t y)
    (hσ.imQ_mul_spinor t y)
  have hb := hC.one_sub_nonneg _ hr
  have hb1 := hC.one_sub_mul_exp_neg_nonneg hr
  have hb2 := hC.one_sub_mul_exp_neg_le_const hr
  have hb3 : ρ * ‖σ t y‖ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) ≤ C := by
    refine (mul_le_mul_of_nonneg_right ?_ hb).trans ((hC.mul_one_sub_le _ hr).trans
      (mul_le_of_le_one_right hC0 (hC.exp_neg_le_one hr)))
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) four_ne_zero)
  set x := (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2
  set E := Real.exp (-g (ρ * ‖σ t y‖ : ℝ))
  have h4 : pathCurvature he u (vortexForm he u v g ρ P σ) t y +
      (2 * κ * ρ ^ 2 * (1 - x)) • imQ (v t y) =
        (pathCurvature he u (vortexForm he u v g ρ P σ) t y - vortexSpinor κ g ρ σ B t y *
          imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) +
            (2 * κ * ρ ^ 2) • imQ (v t y) - imQ (c t y)) + imQ (c t y) -
          (κ / 2 * ((1 - x) * E) ^ 2 * ‖B t y‖ ^ 2) • imQ (v t y) +
            (2 * κ * ρ ^ 2 * (1 - x)) • (B t y * imQ (direction he u y) * star (σ t y)) := by
    rw [h3]
    module
  rw [h4]
  have hB := hK.norm_spinor_le t y
  refine (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (r₁ := |D|) ?_ (hM' t y))
    (r₂ := κ / 2 * (C ^ 2) ^ 2 * K ^ 2) ?_) (r₂ := 2 * κ * C * K * ρ) ?_).trans ?_
  · refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le).trans ?_)
    exact mul_le_of_le_one_right (abs_nonneg D) (hC.exp_neg_le_one hr)
  · rw [norm_smul, norm_imQ (hv1 t y), mul_one, Real.norm_of_nonneg (by positivity)]
    gcongr
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) hb), norm_mul, norm_mul,
      norm_star, norm_imQ (hn1 y), mul_one]
    calc _ = 2 * κ * (ρ * ‖σ t y‖ * (1 - x)) * ‖B t y‖ * ρ := by ring
      _ ≤ 2 * κ * C * K * ρ := by gcongr
  · have h5 : 0 ≤ |D| + ‖imQCLM‖ * |M| + κ / 2 * (C ^ 2) ^ 2 * K ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 h5]

variable (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hml hm1 hm2

/-- **The vortex changes slowly along the curve.** -/
theorem IsNormalSection.exists_forall_isSlowAlong : ∃ K : ℝ, ∀ K', K ≤ K' → ∀ ρ, 1 ≤ ρ →
    IsSlowAlong he u v m (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) K' ρ (vortexForm he u v g ρ P σ)
        (vortexSpinor κ g ρ σ B) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨D₁, hD₁⟩ := hσ.exists_norm_pathCurvature_add_le hg hκ hn hn1 hv hvl hv1
  obtain ⟨D₂, hD₂⟩ := hσ.exists_norm_pathDirac_vortex_le hn hn1 hv hv1 hg hκ hC hK
  obtain ⟨M, hM0, hM⟩ := hσ.exists_abs_inner_pathDeriv_vortexForm_le hg hκ hn hn1 hv hvl hv1
  obtain ⟨C₁, hC₁⟩ := hm2
  choose Cm hCm using hml
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  obtain ⟨E, hE⟩ : ∃ E, E = |C₁| + K := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- derivatives along the planes
  have h1 (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}) (h : ℍ[ℝ])
      (hh : imQ (v t y) * h = -(h * imQ (m t y))) : ‖pathDeriv e σ t y h‖ ≤ E * ‖σ t y‖ * ‖h‖ := by
    rw [hE]
    exact hK.norm_pathDeriv_le_of_plane (hn1 y) (hv1 t y) (abs_nonneg C₁) (hm1 t y hp.1 hp.2)
      (fun w hw => (hC₁ t y hp.1 hp.2 w hw).trans (by gcongr; exact le_abs_self C₁)) hh
  obtain ⟨K', hK'⟩ : ∃ K', ∀ x ∈ ({∑ i, |Cm [i]| + ∑ i, ∑ j, |Cm [i, j]|, 13 * C * K,
      (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K), 11 * C * K + 2 * C * E, M * (1 + E * K),
      √(2 * κ) * (2 * C ^ 2) * E + √(κ / 2) * (5 * C ^ 2 * K ^ 2), √(κ / 2) * (C ^ 2 * K),
      |D₂|, D₁} : Finset ℝ), x ≤ K' := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hK'
  refine ⟨K', fun K'' hK'' ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hb {c x : ℝ} (hc : c ≤ K') (hx : 0 ≤ x) : c * x ≤ K'' * x :=
    mul_le_mul_of_nonneg_right (hc.trans hK'') hx
  have hb1 {c : ℝ} (hc : 0 ≤ c) : c ≤ c * ρ := le_mul_of_one_le_right hc hρ
  have hN (q : ℍ[ℝ]) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, |⟪q, w⟫| ≤ c * ‖w‖) : ‖q‖ ≤ c := by
    rw [← innerSL_apply_norm ℝ q]
    exact (innerSL ℝ q).opNorm_le_bound hc h
  have hq (t : ℝ) (y : Y) : ρ ^ 2 / (1 + ρ * ‖σ t y‖) * ‖σ t y‖ ≤ ρ ∧
      ρ ^ 2 / (1 + ρ * ‖σ t y‖) ^ 2 * ‖σ t y‖ ≤ ρ := by
    have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    constructor
    · linarith
    · linarith [mul_nonneg hρ0.le hr, mul_nonneg hρ0.le (mul_nonneg hr hr)]
  have hA (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}) (h w : ℍ[ℝ])
      (hh : imQ (v t y) * h = -(h * imQ (m t y))) : ρ ^ 2 / (1 + ρ * ‖σ t y‖) ^ 2 *
        (‖pathDeriv e σ t y h‖ * ‖pathDeriv e σ t y w‖) ≤ E * K * (ρ * ‖h‖ * ‖w‖) := by
    have h2 := mul_le_mul (h1 t y hp h hh) (hK.norm_deriv_le t y w) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (hq t y).2
      (show 0 ≤ E * K * ‖h‖ * ‖w‖ by positivity)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    linarith
  refine ⟨fun t y hp => hm1 t y hp.1 hp.2, fun t y i j hp => ⟨?_, ?_⟩,
    fun t y hp => ⟨?_, ?_⟩, fun t y h hp hh => ⟨?_, ?_, ?_, fun i => ?_⟩,
    fun t y i hp => ⟨?_, ?_⟩, fun t y hp => ?_, fun t y hp => ?_⟩
  · refine (hCm [i] t y).trans ((le_abs_self _).trans (le_trans ?_ (a1.trans hK'')))
    refine (Finset.single_le_sum (f := fun i => |Cm [i]|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity))
  · refine (hCm [i, j] t y).trans ((le_abs_self _).trans ?_)
    refine (hb1 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (le_trans ?_ (a1.trans hK''))
      hρ0.le)
    refine (Finset.single_le_sum (f := fun j => |Cm [i, j]|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun i => ∑ j, |Cm [i, j]|)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (by positivity)))
  · refine (hN _ (by positivity) fun w => ?_).trans (hb a2 hρ0.le)
    exact abs_inner_vortexForm_le hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC hK hρ t y w
  · exact (norm_vortexSpinor_le hC hK hρ t y).trans (hb a3 hρ0.le)
  · have h2 := abs_inner_vortexForm_add_le hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC hK t y h
    have h3 : |2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
        ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫| ≤ 2 * C * E * ‖h‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (a := 2 * ρ ^ 2) (by positivity)]
      have h4 : |⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫| ≤
          E * ‖σ t y‖ * ‖h‖ * ‖σ t y‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_mul, norm_imQ (hn1 y), mul_one]
        exact mul_le_mul_of_nonneg_right (h1 t y hp h hh) (norm_nonneg _)
      calc _ ≤ 2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (E * ‖σ t y‖ * ‖h‖ * ‖σ t y‖) := by gcongr
        _ = 2 * ((ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)|) * E * ‖h‖ := by ring
        _ ≤ 2 * C * E * ‖h‖ := by
          gcongr
          exact hC.sq_mul_slope_le (by positivity)
    have h4 := abs_sub_abs_le_abs_add ⟪vortexForm he u v g ρ P σ t y, h⟫
      (2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
        ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫)
    have h5 := hb a4 (norm_nonneg h)
    linarith
  · refine (hN _ (by positivity) fun w => (hM ρ hρ t y hp.1 h w).trans ?_).trans
      ((hb (x := ρ * ‖h‖) a5 (by positivity)).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left (hA t y hp h w hh) hM0
    linarith
  · refine (norm_pathDeriv_vortexSpinor_le hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      hσ.contMDiff_spinor hC hK hσ.imQ_mul_spinor t y h).trans
        (le_trans ?_ ((hb (x := ρ * ‖h‖) a6 (by positivity)).trans_eq (by ring)))
    have h2 : ρ ^ 2 / (1 + ρ * ‖σ t y‖) * ‖pathDeriv e σ t y h‖ ≤ E * (ρ * ‖h‖) := by
      refine (mul_le_mul_of_nonneg_left (h1 t y hp h hh) (by positivity)).trans ?_
      linarith [mul_le_mul_of_nonneg_right (hq t y).1 (show 0 ≤ E * ‖h‖ by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ √(2 * κ) * (2 * C ^ 2) by positivity)]
  · refine (hM ρ hρ t y hp.1 (unit i) h).trans
      (le_trans ?_ ((hb (x := ρ * ‖h‖) a5 (by positivity)).trans_eq (by ring)))
    have h2 := mul_le_mul_of_nonneg_left (hA t y hp h (unit i) hh) hM0
    rw [norm_unit, mul_one, mul_comm ‖pathDeriv e σ t y h‖] at h2
    rw [norm_unit, mul_one]
    linarith
  · rw [betaPart_vortexSpinor hn1 hσ.imQ_mul hσ.imQ_mul_spinor, norm_smul, mul_assoc √(κ / 2),
      norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc,
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg (by positivity))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hC.one_sub_mul_exp_neg_le_const (by positivity))
      (hK.norm_spinor_le t y) (norm_nonneg _) (sq_nonneg C)) (Real.sqrt_nonneg _)).trans
        (a7.trans hK'')
  · refine (norm_pathDeriv_betaPart_vortexSpinor_le hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      hσ.contMDiff_spinor hC hK hσ.imQ_mul_spinor t y (unit i)).trans (le_trans ?_ (hb a6 hρ0.le))
    rw [norm_unit, mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hρ0.le
  · refine (hD₂ ρ hρ0 t y hp.1).trans (((mul_le_mul_of_nonneg_right (le_abs_self D₂)
      (Real.exp_pos _).le).trans ?_).trans (hb a8 hρ0.le))
    exact (mul_le_of_le_one_right (abs_nonneg _) (hC.exp_neg_le_one (by positivity))).trans
      (hb1 (abs_nonneg _))
  · obtain ⟨q, hq0, hq1⟩ := hD₁ ρ hρ t y hp.1
    exact ⟨q, hq0, hq1.trans (hb a9 hρ0.le)⟩

end Slow

end SeibergWitten.VortexSurface
