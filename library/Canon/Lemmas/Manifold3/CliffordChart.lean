/-
The Clifford chart of the 3-sphere: a chart that straightens the Clifford torus and the two
circles of the standard Heegaard diagram of genus one near their crossing.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Clifford chart of the 3-sphere

The Clifford torus `x 0 ^ 2 + x 1 ^ 2 = x 2 ^ 2 + x 3 ^ 2` cuts the unit sphere of `ℝ⁴` into two
solid tori. The map

`(x, y, z) ↦ (σ cos φ cos 2A, σ cos φ sin 2A, τ sin φ cos 2B, τ sin φ sin 2B)`,

with `A = arctan x`, `B = arctan y`, `φ = π / 4 - arctan z / 2` and signs `σ`, `τ`, is a smooth
injective map of `ℝ³` into the sphere which sends the plane `z = 0` into the torus, the lower
half space into the solid torus `x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2`, the first coordinate axis
along a circle in the first two coordinates and the second coordinate axis along a circle in
the last two coordinates.

## Main definitions and results

* `Manifold3.cliffordMap`, `Manifold3.cliffordChart`: the chart, into `ℝ⁴` and into the sphere.
* `Manifold3.cliffordMap_injective`, `Manifold3.contMDiff_cliffordChart`: it is injective and
  smooth.
* `Manifold3.cliffordMap_mem_lower_iff`, `Manifold3.cliffordMap_mem_upper_iff`: the two half
  spaces correspond to the two solid tori.
* `Manifold3.cliffordChart_preserves`: it preserves orientation, for the standard orientations
  of `ℝ³` and of the sphere.
* `Manifold3.cliffordLower`, `Manifold3.cliffordUpper`: the two circles of the standard diagram
  of genus one, in real coordinates.
* `Manifold3.clifford_sphere_lower_eq_upper_iff`: the two circles of the standard diagram of
  genus one meet in one point.
* `Manifold3.exists_clifford_crossing_chart`: at that point they cross transversally, and the
  tangent of the lower circle, the tangent of the upper circle and the normal pointing from the
  lower to the upper solid torus form a positive frame.
-/

open scoped Manifold Real ContDiff
open Module Metric

namespace Manifold3

/-- The latitude of the Clifford chart. -/
noncomputable def cliffordAngle (z : ℝ) : ℝ := π / 4 - Real.arctan z / 2

theorem cliffordAngle_pos (z : ℝ) : 0 < cliffordAngle z := by
  unfold cliffordAngle
  linarith [Real.arctan_lt_pi_div_two z]

theorem cliffordAngle_lt (z : ℝ) : cliffordAngle z < π / 2 := by
  unfold cliffordAngle
  linarith [Real.neg_pi_div_two_lt_arctan z]

theorem cos_cliffordAngle_pos (z : ℝ) : 0 < Real.cos (cliffordAngle z) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [cliffordAngle_pos z, Real.pi_pos], cliffordAngle_lt z⟩

theorem sin_cliffordAngle_pos (z : ℝ) : 0 < Real.sin (cliffordAngle z) :=
  Real.sin_pos_of_pos_of_lt_pi (cliffordAngle_pos z)
    (by linarith [cliffordAngle_lt z, Real.pi_pos])

/-- The Clifford chart as a map into `ℝ⁴`. -/
noncomputable def cliffordMap (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[σ * (Real.cos (cliffordAngle (v 2)) * Real.cos (2 * Real.arctan (v 0))),
    σ * (Real.cos (cliffordAngle (v 2)) * Real.sin (2 * Real.arctan (v 0))),
    τ * (Real.sin (cliffordAngle (v 2)) * Real.cos (2 * Real.arctan (v 1))),
    τ * (Real.sin (cliffordAngle (v 2)) * Real.sin (2 * Real.arctan (v 1)))]

theorem cliffordMap_apply_zero (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 0 =
      σ * (Real.cos (cliffordAngle (v 2)) * Real.cos (2 * Real.arctan (v 0))) := rfl

theorem cliffordMap_apply_one (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 1 =
      σ * (Real.cos (cliffordAngle (v 2)) * Real.sin (2 * Real.arctan (v 0))) := rfl

theorem cliffordMap_apply_two (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 2 =
      τ * (Real.sin (cliffordAngle (v 2)) * Real.cos (2 * Real.arctan (v 1))) := rfl

theorem cliffordMap_apply_three (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 3 =
      τ * (Real.sin (cliffordAngle (v 2)) * Real.sin (2 * Real.arctan (v 1))) := rfl

theorem norm_cliffordMap {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖cliffordMap σ τ v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [cliffordMap, Real.norm_eq_abs, sq_abs]
  simp
  have h1 := Real.cos_sq_add_sin_sq (cliffordAngle (v 2))
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 0))
  have h3 := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 1))
  have hσ' : σ ^ 2 = 1 := by rw [sq]; exact hσ
  have hτ' : τ ^ 2 = 1 := by rw [sq]; exact hτ
  calc _ = σ ^ 2 * Real.cos (cliffordAngle (v 2)) ^ 2 *
        (Real.cos (2 * Real.arctan (v 0)) ^ 2 + Real.sin (2 * Real.arctan (v 0)) ^ 2) +
      τ ^ 2 * Real.sin (cliffordAngle (v 2)) ^ 2 *
        (Real.cos (2 * Real.arctan (v 1)) ^ 2 + Real.sin (2 * Real.arctan (v 1)) ^ 2) := by ring
    _ = 1 := by rw [h2, h3, hσ', hτ']; linarith

theorem contDiff_cliffordMap (σ τ : ℝ) : ContDiff ℝ ∞ (cliffordMap σ τ) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hA : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      2 * Real.arctan (v k) := fun k =>
    contDiff_const.mul (hp k).arctan
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffordAngle (v 2) := by
    unfold cliffordAngle
    exact contDiff_const.sub ((hp 2).arctan.div_const 2)
  fin_cases i
  · exact contDiff_const.mul (hφ.cos.mul (hA 0).cos)
  · exact contDiff_const.mul (hφ.cos.mul (hA 0).sin)
  · exact contDiff_const.mul (hφ.sin.mul (hA 1).cos)
  · exact contDiff_const.mul (hφ.sin.mul (hA 1).sin)

/-- The Clifford chart: a map of `ℝ³` into the unit sphere of `ℝ⁴`. -/
noncomputable def cliffordChart {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨cliffordMap σ τ v, mem_sphere_zero_iff_norm.2 (norm_cliffordMap hσ hτ v)⟩

theorem contMDiff_cliffordChart {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cliffordChart hσ hτ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 (contDiff_cliffordMap σ τ))
    fun v => mem_sphere_zero_iff_norm.2 (norm_cliffordMap hσ hτ v)

theorem cliffordMap_sq_add_lower {σ τ : ℝ} (hσ : σ * σ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 0 ^ 2 + cliffordMap σ τ v 1 ^ 2 = Real.cos (cliffordAngle (v 2)) ^ 2 := by
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 0))
  have hσ' : σ ^ 2 = 1 := by rw [sq]; exact hσ
  simp only [cliffordMap]
  simp
  calc _ = σ ^ 2 * Real.cos (cliffordAngle (v 2)) ^ 2 *
        (Real.cos (2 * Real.arctan (v 0)) ^ 2 + Real.sin (2 * Real.arctan (v 0)) ^ 2) := by ring
    _ = _ := by rw [h2, hσ']; ring

theorem cliffordMap_sq_add_upper {σ τ : ℝ} (hτ : τ * τ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 2 ^ 2 + cliffordMap σ τ v 3 ^ 2 = Real.sin (cliffordAngle (v 2)) ^ 2 := by
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 1))
  have hτ' : τ ^ 2 = 1 := by rw [sq]; exact hτ
  simp only [cliffordMap]
  simp
  calc _ = τ ^ 2 * Real.sin (cliffordAngle (v 2)) ^ 2 *
        (Real.cos (2 * Real.arctan (v 1)) ^ 2 + Real.sin (2 * Real.arctan (v 1)) ^ 2) := by ring
    _ = _ := by rw [h2, hτ']; ring

theorem cos_le_sin_cliffordAngle_iff (z : ℝ) :
    Real.cos (cliffordAngle z) ≤ Real.sin (cliffordAngle z) ↔ z ≤ 0 := by
  have h1 := cliffordAngle_pos z
  have h2 := cliffordAngle_lt z
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_two_sub (cliffordAngle z),
    Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  unfold cliffordAngle
  constructor
  · intro h
    have h3 : Real.arctan z ≤ Real.arctan 0 := by rw [Real.arctan_zero]; linarith
    exact Real.arctan_strictMono.le_iff_le.1 h3
  · intro h
    have := Real.arctan_strictMono.monotone h
    rw [Real.arctan_zero] at this
    linarith

theorem sin_le_cos_cliffordAngle_iff (z : ℝ) :
    Real.sin (cliffordAngle z) ≤ Real.cos (cliffordAngle z) ↔ 0 ≤ z := by
  have h1 := cliffordAngle_pos z
  have h2 := cliffordAngle_lt z
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_two_sub (cliffordAngle z),
    Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  unfold cliffordAngle
  constructor
  · intro h
    have h3 : Real.arctan 0 ≤ Real.arctan z := by rw [Real.arctan_zero]; linarith
    exact Real.arctan_strictMono.le_iff_le.1 h3
  · intro h
    have := Real.arctan_strictMono.monotone h
    rw [Real.arctan_zero] at this
    linarith

/-- The chart sends the lower half space to the solid torus where the first two coordinates are
dominated by the last two. -/
theorem cliffordMap_mem_lower_iff {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 0 ^ 2 + cliffordMap σ τ v 1 ^ 2 ≤
      cliffordMap σ τ v 2 ^ 2 + cliffordMap σ τ v 3 ^ 2 ↔ v 2 ≤ 0 := by
  rw [cliffordMap_sq_add_lower hσ, cliffordMap_sq_add_upper hτ,
    pow_le_pow_iff_left₀ (cos_cliffordAngle_pos _).le (sin_cliffordAngle_pos _).le two_ne_zero,
    cos_le_sin_cliffordAngle_iff]

/-- The chart sends the upper half space to the other solid torus. -/
theorem cliffordMap_mem_upper_iff {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    cliffordMap σ τ v 2 ^ 2 + cliffordMap σ τ v 3 ^ 2 ≤
      cliffordMap σ τ v 0 ^ 2 + cliffordMap σ τ v 1 ^ 2 ↔ 0 ≤ v 2 := by
  rw [cliffordMap_sq_add_lower hσ, cliffordMap_sq_add_upper hτ,
    pow_le_pow_iff_left₀ (sin_cliffordAngle_pos _).le (cos_cliffordAngle_pos _).le two_ne_zero,
    sin_le_cos_cliffordAngle_iff]

theorem cliffordAngle_zero : cliffordAngle 0 = π / 4 := by
  simp [cliffordAngle]

theorem sqrt_two_div_two : √2 / 2 = 1 / √2 := by
  have h : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp
  exact Real.sq_sqrt zero_le_two

/-- The first coordinate axis is sent into the torus, along the first two coordinates. -/
theorem cliffordMap_single_zero (σ τ x : ℝ) :
    cliffordMap σ τ (EuclideanSpace.single 0 x) =
      !₂[σ * Real.cos (2 * Real.arctan x) / √2, σ * Real.sin (2 * Real.arctan x) / √2,
        τ / √2, 0] := by
  ext i
  fin_cases i <;>
    simp [cliffordMap, cliffordAngle_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      sqrt_two_div_two] <;> ring

/-- The second coordinate axis is sent into the torus, along the last two coordinates. -/
theorem cliffordMap_single_one (σ τ y : ℝ) :
    cliffordMap σ τ (EuclideanSpace.single 1 y) =
      !₂[σ / √2, 0, τ * Real.cos (2 * Real.arctan y) / √2,
        τ * Real.sin (2 * Real.arctan y) / √2] := by
  ext i
  fin_cases i <;>
    simp [cliffordMap, cliffordAngle_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      sqrt_two_div_two] <;> ring

theorem sin_two_arctan_div (x : ℝ) :
    Real.sin (2 * Real.arctan x) / (1 + Real.cos (2 * Real.arctan x)) = x := by
  rw [sin_div_one_add_cos (abs_two_arctan_lt_pi x)]
  have : 2 * Real.arctan x / 2 = Real.arctan x := by ring
  rw [this, Real.tan_arctan]

theorem cliffordMap_injective {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1) :
    Function.Injective (cliffordMap σ τ) := by
  intro v w h
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hc : Real.cos (cliffordAngle (v 2)) = Real.cos (cliffordAngle (w 2)) := by
    have h1 := cliffordMap_sq_add_lower (τ := τ) hσ v
    have h2 := cliffordMap_sq_add_lower (τ := τ) hσ w
    rw [h] at h1
    have h3 : Real.cos (cliffordAngle (v 2)) ^ 2 = Real.cos (cliffordAngle (w 2)) ^ 2 :=
      h1.symm.trans h2
    exact (pow_left_inj₀ (cos_cliffordAngle_pos _).le (cos_cliffordAngle_pos _).le
      two_ne_zero).1 h3
  have hπ := Real.pi_pos
  have hφ : cliffordAngle (v 2) = cliffordAngle (w 2) :=
    Real.injOn_cos ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt (v 2)]⟩
      ⟨(cliffordAngle_pos _).le, by linarith [cliffordAngle_lt (w 2)]⟩ hc
  have h2 : v 2 = w 2 := by
    unfold cliffordAngle at hφ
    exact Real.arctan_injective (by linarith)
  have hc0 := (cos_cliffordAngle_pos (w 2)).ne'
  have hs0 := (sin_cliffordAngle_pos (w 2)).ne'
  have e0 : cliffordMap σ τ v 0 = cliffordMap σ τ w 0 := by rw [h]
  have e1 : cliffordMap σ τ v 1 = cliffordMap σ τ w 1 := by rw [h]
  have e2 : cliffordMap σ τ v 2 = cliffordMap σ τ w 2 := by rw [h]
  have e3 : cliffordMap σ τ v 3 = cliffordMap σ τ w 3 := by rw [h]
  rw [cliffordMap_apply_zero, cliffordMap_apply_zero, hφ] at e0
  rw [cliffordMap_apply_one, cliffordMap_apply_one, hφ] at e1
  rw [cliffordMap_apply_two, cliffordMap_apply_two, hφ] at e2
  rw [cliffordMap_apply_three, cliffordMap_apply_three, hφ] at e3
  have c0 := mul_left_cancel₀ hc0 (mul_left_cancel₀ hσ0 e0)
  have s0 := mul_left_cancel₀ hc0 (mul_left_cancel₀ hσ0 e1)
  have c1 := mul_left_cancel₀ hs0 (mul_left_cancel₀ hτ0 e2)
  have s1 := mul_left_cancel₀ hs0 (mul_left_cancel₀ hτ0 e3)
  have h0 : v 0 = w 0 := by
    rw [← sin_two_arctan_div (v 0), ← sin_two_arctan_div (w 0), c0, s0]
  have h1 : v 1 = w 1 := by
    rw [← sin_two_arctan_div (v 1), ← sin_two_arctan_div (w 1), c1, s1]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### The differential of the Clifford chart -/

/-- A coordinate of a partial derivative is the derivative of that coordinate along the
corresponding line. -/
theorem fderiv_single_apply_eq {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f v) (j : Fin 3) (i : Fin 4) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (v + EuclideanSpace.single j t) i) d 0) :
    fderiv ℝ f v (EuclideanSpace.single j 1) i = d := by
  have hlin : HasDerivAt
      (fun t : ℝ => v + (EuclideanSpace.single j t : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h := (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
        (x := 0)).hasDerivAt
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      one_smul] at h
    refine (h.const_add v).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ext k
    simp
  have hs0 : (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    simp
  have hf' : HasFDerivAt f (fderiv ℝ f v)
      (v + (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    rw [hs0, add_zero]
    exact hf.hasFDerivAt
  have hcomp := hf'.comp_hasDerivAt (0 : ℝ) hlin
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  exact hproj.unique h

theorem hasDerivAt_two_arctan_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.arctan (x + t)) (2 / (1 + x ^ 2)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  exact (h1.arctan.const_mul 2).congr_deriv (by ring)

theorem hasDerivAt_cos_two_arctan_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (2 * Real.arctan (x + t)))
      (-Real.sin (2 * Real.arctan x) * (2 / (1 + x ^ 2))) 0 := by
  simpa using (hasDerivAt_two_arctan_add x).cos

theorem hasDerivAt_sin_two_arctan_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (2 * Real.arctan (x + t)))
      (Real.cos (2 * Real.arctan x) * (2 / (1 + x ^ 2))) 0 := by
  simpa using (hasDerivAt_two_arctan_add x).sin

theorem hasDerivAt_cliffordAngle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => cliffordAngle (z + t)) (-(1 / (1 + z ^ 2) / 2)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z
  unfold cliffordAngle
  exact ((h1.arctan.div_const 2).const_sub (π / 4)).congr_deriv (by ring)

theorem hasDerivAt_cos_cliffordAngle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (cliffordAngle (z + t)))
      (Real.sin (cliffordAngle z) * (1 / (1 + z ^ 2) / 2)) 0 := by
  exact (hasDerivAt_cliffordAngle_add z).cos.congr_deriv (by rw [add_zero]; ring)

theorem hasDerivAt_sin_cliffordAngle_add (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (cliffordAngle (z + t)))
      (-Real.cos (cliffordAngle z) * (1 / (1 + z ^ 2) / 2)) 0 := by
  exact (hasDerivAt_cliffordAngle_add z).sin.congr_deriv (by rw [add_zero]; ring)

theorem differentiableAt_cliffordMap (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (cliffordMap σ τ) v :=
  ((contDiff_cliffordMap σ τ).differentiable (by simp)).differentiableAt

/-- The first partial derivative of the Clifford chart. -/
theorem fderiv_cliffordMap_single_zero (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 0 1) =
      !₂[σ * (Real.cos (cliffordAngle (v 2)) *
          (-Real.sin (2 * Real.arctan (v 0)) * (2 / (1 + v 0 ^ 2)))),
        σ * (Real.cos (cliffordAngle (v 2)) *
          (Real.cos (2 * Real.arctan (v 0)) * (2 / (1 + v 0 ^ 2)))), 0, 0] := by
  have hd := differentiableAt_cliffordMap σ τ v
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 0 0 ?_
    refine (((hasDerivAt_cos_two_arctan_add (v 0)).const_mul
      (Real.cos (cliffordAngle (v 2)))).const_mul σ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_zero]
  · refine fderiv_single_apply_eq hd 0 1 ?_
    refine (((hasDerivAt_sin_two_arctan_add (v 0)).const_mul
      (Real.cos (cliffordAngle (v 2)))).const_mul σ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_one]
  · refine fderiv_single_apply_eq hd 0 2 ?_
    refine (hasDerivAt_const (0 : ℝ) (cliffordMap σ τ v 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_two]
  · refine fderiv_single_apply_eq hd 0 3 ?_
    refine (hasDerivAt_const (0 : ℝ) (cliffordMap σ τ v 3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_three]

/-- The second partial derivative of the Clifford chart. -/
theorem fderiv_cliffordMap_single_one (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 1 1) =
      !₂[0, 0, τ * (Real.sin (cliffordAngle (v 2)) *
          (-Real.sin (2 * Real.arctan (v 1)) * (2 / (1 + v 1 ^ 2)))),
        τ * (Real.sin (cliffordAngle (v 2)) *
          (Real.cos (2 * Real.arctan (v 1)) * (2 / (1 + v 1 ^ 2))))] := by
  have hd := differentiableAt_cliffordMap σ τ v
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 1 0 ?_
    refine (hasDerivAt_const (0 : ℝ) (cliffordMap σ τ v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_zero]
  · refine fderiv_single_apply_eq hd 1 1 ?_
    refine (hasDerivAt_const (0 : ℝ) (cliffordMap σ τ v 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_one]
  · refine fderiv_single_apply_eq hd 1 2 ?_
    refine (((hasDerivAt_cos_two_arctan_add (v 1)).const_mul
      (Real.sin (cliffordAngle (v 2)))).const_mul τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_two]
  · refine fderiv_single_apply_eq hd 1 3 ?_
    refine (((hasDerivAt_sin_two_arctan_add (v 1)).const_mul
      (Real.sin (cliffordAngle (v 2)))).const_mul τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_three]

/-- The third partial derivative of the Clifford chart. -/
theorem fderiv_cliffordMap_single_two (σ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 2 1) =
      !₂[σ * (Real.sin (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.cos (2 * Real.arctan (v 0))),
        σ * (Real.sin (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.sin (2 * Real.arctan (v 0))),
        τ * (-Real.cos (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.cos (2 * Real.arctan (v 1))),
        τ * (-Real.cos (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.sin (2 * Real.arctan (v 1)))] := by
  have hd := differentiableAt_cliffordMap σ τ v
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 2 0 ?_
    refine (((hasDerivAt_cos_cliffordAngle_add (v 2)).mul_const
      (Real.cos (2 * Real.arctan (v 0)))).const_mul σ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_zero]
  · refine fderiv_single_apply_eq hd 2 1 ?_
    refine (((hasDerivAt_cos_cliffordAngle_add (v 2)).mul_const
      (Real.sin (2 * Real.arctan (v 0)))).const_mul σ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_one]
  · refine fderiv_single_apply_eq hd 2 2 ?_
    refine (((hasDerivAt_sin_cliffordAngle_add (v 2)).mul_const
      (Real.cos (2 * Real.arctan (v 1)))).const_mul τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_two]
  · refine fderiv_single_apply_eq hd 2 3 ?_
    refine (((hasDerivAt_sin_cliffordAngle_add (v 2)).mul_const
      (Real.sin (2 * Real.arctan (v 1)))).const_mul τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
    simp [cliffordMap_apply_three]

/-- The determinant of four vectors of `ℝ⁴` in the standard basis, expanded along the first
coordinate. -/
theorem det_basisFun_fin_four (a b c d : EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, c, d] =
      a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - c 1 * (b 2 * d 3 - b 3 * d 2) +
        d 1 * (b 2 * c 3 - b 3 * c 2)) -
      b 0 * (a 1 * (c 2 * d 3 - c 3 * d 2) - c 1 * (a 2 * d 3 - a 3 * d 2) +
        d 1 * (a 2 * c 3 - a 3 * c 2)) +
      c 0 * (a 1 * (b 2 * d 3 - b 3 * d 2) - b 1 * (a 2 * d 3 - a 3 * d 2) +
        d 1 * (a 2 * b 3 - a 3 * b 2)) -
      d 0 * (a 1 * (b 2 * c 3 - b 3 * c 2) - b 1 * (a 2 * c 3 - a 3 * c 2) +
        c 1 * (a 2 * b 3 - a 3 * b 2)) := by
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove]
  ring

/-- The Clifford chart preserves orientation, for the standard orientations of `ℝ³` and of the
3-sphere. -/
theorem cliffordChart_preserves {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (cliffordChart hσ hτ) := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (cliffordChart hσ hτ) v :=
    (contMDiff_cliffordChart hσ hτ).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons ((cliffordChart hσ hτ v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((cliffordChart hσ hτ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![cliffordMap σ τ v, fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 0 1),
        fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 1 1),
        fderiv ℝ (cliffordMap σ τ) v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, det_basisFun_fin_four, fderiv_cliffordMap_single_zero,
    fderiv_cliffordMap_single_one, fderiv_cliffordMap_single_two]
  simp only [cliffordMap_apply_zero, cliffordMap_apply_one, cliffordMap_apply_two,
    cliffordMap_apply_three]
  simp
  have hcf := cos_cliffordAngle_pos (v 2)
  have hsf := sin_cliffordAngle_pos (v 2)
  have hA : 0 < 2 / (1 + v 0 ^ 2) := by positivity
  have hB : 0 < 2 / (1 + v 1 ^ 2) := by positivity
  have hF : 0 < (1 + v 2 ^ 2)⁻¹ / 2 := by positivity
  have ha := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 0))
  have hb := Real.cos_sq_add_sin_sq (2 * Real.arctan (v 1))
  have hc := Real.cos_sq_add_sin_sq (cliffordAngle (v 2))
  refine lt_of_lt_of_eq (?_ : 0 < (σ * σ) * (τ * τ) *
    (Real.cos (cliffordAngle (v 2)) * Real.sin (cliffordAngle (v 2))) *
    (Real.cos (2 * Real.arctan (v 0)) ^ 2 + Real.sin (2 * Real.arctan (v 0)) ^ 2) *
    (Real.cos (2 * Real.arctan (v 1)) ^ 2 + Real.sin (2 * Real.arctan (v 1)) ^ 2) *
    (Real.cos (cliffordAngle (v 2)) ^ 2 + Real.sin (cliffordAngle (v 2)) ^ 2) *
    (2 / (1 + v 0 ^ 2)) * (2 / (1 + v 1 ^ 2)) * ((1 + v 2 ^ 2)⁻¹ / 2)) (by ring)
  rw [hσ, hτ, ha, hb, hc]
  simp only [one_mul, mul_one]
  exact mul_pos (mul_pos (mul_pos (mul_pos hcf hsf) hA) hB) hF

/-! ### The crossing of the standard diagram of genus one -/

theorem circle_re_mul_self {a : Circle} (ha : (a : ℂ).im = 0) : (a : ℂ).re * (a : ℂ).re = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply, ha] at h
  simpa using h

theorem circle_mul_exp_re {b : Circle} (hb : (b : ℂ).im = 0) (θ : ℝ) :
    ((b * Circle.exp θ : Circle) : ℂ).re = (b : ℂ).re * Real.cos θ := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_mul_I, Complex.mul_re, hb]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem circle_mul_exp_im {b : Circle} (hb : (b : ℂ).im = 0) (θ : ℝ) :
    ((b * Circle.exp θ : Circle) : ℂ).im = (b : ℂ).re * Real.sin θ := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_mul_I, Complex.mul_im, hb]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem norm_clifford_point (u a : Circle) :
    ‖(!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2] :
      EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  have hu := Circle.normSq_coe u
  have ha := Circle.normSq_coe a
  rw [Complex.normSq_apply] at hu ha
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, h2]
  linarith

/-- The circle `u ↦ (u / √2, a / √2)` on the Clifford torus of the 3-sphere, in real
coordinates: the lower circle of the standard diagram of genus one. -/
noncomputable def cliffordLower (a u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2],
    mem_sphere_zero_iff_norm.2 (norm_clifford_point u a)⟩

/-- The circle `u ↦ (b / √2, u / √2)` on the Clifford torus of the 3-sphere, in real
coordinates: the upper circle of the standard diagram of genus one. -/
noncomputable def cliffordUpper (b u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2],
    mem_sphere_zero_iff_norm.2 (norm_clifford_point b u)⟩

theorem coe_cliffordLower (a u : Circle) :
    (cliffordLower a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2] := rfl

theorem coe_cliffordUpper (b u : Circle) :
    (cliffordUpper b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := rfl

theorem circle_exp_pi_re : (Circle.exp π : ℂ).re = -1 := by
  simp [Circle.coe_exp]

theorem circle_exp_pi_im : (Circle.exp π : ℂ).im = 0 := by
  simp [Circle.coe_exp]

/-- The two circles of the standard diagram of genus one of the 3-sphere, in real coordinates,
meet exactly in one point. -/
theorem clifford_sphere_lower_eq_upper_iff (a b : Circle)
    {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2])
    (u v : Circle) : α u = β v ↔ u = b ∧ v = a := by
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [← Subtype.coe_inj, hα, hβ]
  constructor
  · intro h
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h
    have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at e0 e1 e2 e3
    exact ⟨Circle.ext (Complex.ext ((div_left_inj' h2).1 e0) ((div_left_inj' h2).1 e1)),
      Circle.ext (Complex.ext ((div_left_inj' h2).1 e2).symm ((div_left_inj' h2).1 e3).symm)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The crossing of the standard diagram of genus one of the 3-sphere is transverse and
positive: the Clifford chart straightens the Clifford torus, the lower circle
`u ↦ (u / √2, a / √2)` and the upper circle `u ↦ (b / √2, u / √2)` near their common point, for
real points `a`, `b` of the circle, and it preserves orientation. -/
theorem exists_clifford_crossing_chart (a b : Circle) (ha : (a : ℂ).im = 0)
    (hb : (b : ℂ).im = 0) {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
      ψ 0 = α b ∧ ψ 0 = β a ∧
      (∀ v, ψ v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ↔
        v 2 ≤ 0) ∧
      (∀ v, ψ v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ↔
        0 ≤ v 2) ∧
      (∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ x * θ ∧ ψ !₂[x, 0, 0] = α (b * Circle.exp θ)) ∧
      (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ y * θ ∧ ψ !₂[0, y, 0] = β (a * Circle.exp θ)) := by
  have hσ := circle_re_mul_self hb
  have hτ := circle_re_mul_self ha
  have h0 : cliffordMap (b : ℂ).re (a : ℂ).re 0 =
      !₂[(b : ℂ).re / √2, 0, (a : ℂ).re / √2, 0] := by
    have h := cliffordMap_single_zero (b : ℂ).re (a : ℂ).re 0
    have hs0 : (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext k
      simp
    rw [hs0] at h
    rw [h]
    simp
  refine ⟨cliffordChart hσ hτ, contMDiff_cliffordChart hσ hτ, fun v w h =>
    cliffordMap_injective hσ hτ (congrArg Subtype.val h), cliffordChart_preserves hσ hτ, ?_, ?_,
    fun v => cliffordMap_mem_lower_iff hσ hτ v, fun v => cliffordMap_mem_upper_iff hσ hτ v,
    fun x => ⟨2 * Real.arctan x, abs_two_arctan_lt_pi x, mul_two_arctan_nonneg x, ?_⟩,
    fun y => ⟨2 * Real.arctan y, abs_two_arctan_lt_pi y, mul_two_arctan_nonneg y, ?_⟩⟩
  · refine Subtype.ext ?_
    rw [hα, hb, ha, zero_div]
    exact h0
  · refine Subtype.ext ?_
    rw [hβ, hb, ha, zero_div]
    exact h0
  · refine Subtype.ext ?_
    rw [hα, ha, circle_mul_exp_re hb, circle_mul_exp_im hb, vec_eq_single_zero]
    exact (cliffordMap_single_zero _ _ x).trans (by simp)
  · refine Subtype.ext ?_
    rw [hβ, hb, circle_mul_exp_re ha, circle_mul_exp_im ha, vec_eq_single_one]
    exact (cliffordMap_single_one _ _ y).trans (by simp)

end Manifold3
