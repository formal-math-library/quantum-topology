/-
Sheared crossing charts of the Clifford torus of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.ProjectiveChart
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sheared crossing charts of the Clifford torus

The Clifford chart of the 3-sphere (`Manifold3.cliffordChart`) straightens the Clifford torus
and two circles that run along its two angle coordinates. A circle of a Heegaard diagram on the
torus that is a straight line of another slope near a crossing needs a sheared chart: this file
composes the Clifford chart with a map of `ℝ³` that shrinks the first two coordinates to a short
interval and then applies an affine map with positive determinant to them, read in the angle
coordinates of the torus.

## Main definitions and results

* `Manifold3.shearAngle`: the angle `θ₀ + a r(x) + b r(y)`, with `r = shrink / 8`.
* `Manifold3.shearFlat`: the map of `ℝ³` whose composite with the Clifford chart gives the point
  `(x, y, z)` the angles `θ₀ + a r(x) + b r(y)` and `φ₀ + c r(x) + d r(y)`.
* `Manifold3.shearFlat_preserves`: it preserves orientation when `a d - b c` is positive.
* `Manifold3.exists_sheared_clifford_chart`: the sheared crossing chart.
-/

open scoped Manifold Real ContDiff
open Module Metric

namespace Manifold3

/-- The angle of a sheared chart: an affine function of the shrunk coordinates. -/
noncomputable def shearAngle (θ₀ a b x y : ℝ) : ℝ := θ₀ + a * (shrink x / 8) + b * (shrink y / 8)

/-- The angle of a sheared chart stays in a window of half width `1` around `0`. -/
theorem abs_shearAngle_le {θ₀ a b : ℝ} (hθ : |θ₀| ≤ 1 / 2) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (x y : ℝ) : |shearAngle θ₀ a b x y| ≤ 1 := by
  have h1 : ∀ (c : ℝ), |c| ≤ 2 → ∀ z : ℝ, |c * (shrink z / 8)| ≤ 1 / 4 := fun c hc z => by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hz := (abs_shrink_lt_one z).le
    calc |c| * (|shrink z| / 8) ≤ 2 * (1 / 8) :=
          mul_le_mul hc (by linarith) (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  unfold shearAngle
  have h4 := abs_add_three θ₀ (a * (shrink x / 8)) (b * (shrink y / 8))
  linarith [h1 a ha x, h1 b hb y]

/-- The cosine of half the angle of a sheared chart does not vanish. -/
theorem cos_shearAngle_half_ne_zero {θ₀ a b : ℝ} (hθ : |θ₀| ≤ 1 / 2) (ha : |a| ≤ 2)
    (hb : |b| ≤ 2) (x y : ℝ) : Real.cos (shearAngle θ₀ a b x y / 2) ≠ 0 := by
  have h := abs_le.1 (abs_shearAngle_le hθ ha hb x y)
  have hπ := Real.pi_gt_three
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

/-- Twice the arc tangent of the tangent of half the angle of a sheared chart is the angle. -/
theorem two_arctan_tan_shearAngle {θ₀ a b : ℝ} (hθ : |θ₀| ≤ 1 / 2) (ha : |a| ≤ 2)
    (hb : |b| ≤ 2) (x y : ℝ) :
    2 * Real.arctan (Real.tan (shearAngle θ₀ a b x y / 2)) = shearAngle θ₀ a b x y := by
  have h := abs_le.1 (abs_shearAngle_le hθ ha hb x y)
  have hπ := Real.pi_gt_three
  rw [Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- The map of `ℝ³` which, after the Clifford chart, gives the torus the angle coordinates
`θ₀ + a r(x) + b r(y)` and `φ₀ + c r(x) + d r(y)`, with `r = shrink / 8`. -/
noncomputable def shearFlat (θ₀ φ₀ a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.tan (shearAngle θ₀ a b (v 0) (v 1) / 2), Real.tan (shearAngle φ₀ c d (v 0) (v 1) / 2),
    v 2]

/-- The map `Manifold3.shearFlat` is smooth when its angles stay in the window. -/
theorem contDiff_shearFlat {θ₀ φ₀ a b c d : ℝ} (hθ : |θ₀| ≤ 1 / 2) (hφ : |φ₀| ≤ 1 / 2)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2) :
    ContDiff ℝ ∞ (shearFlat θ₀ φ₀ a b c d) := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hA : ∀ t p q : ℝ, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      shearAngle t p q (v 0) (v 1) / 2 := fun t p q => by
    unfold shearAngle
    exact ((contDiff_const.add (contDiff_const.mul ((contDiff_shrink.comp (hp 0)).div_const 8))).add
      (contDiff_const.mul ((contDiff_shrink.comp (hp 1)).div_const 8))).div_const 2
  have hT : ∀ t p q : ℝ, |t| ≤ 1 / 2 → |p| ≤ 2 → |q| ≤ 2 →
      ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
        Real.tan (shearAngle t p q (v 0) (v 1) / 2) := fun t p q ht hp' hq =>
    contDiff_iff_contDiffAt.2 fun v =>
      ContDiffAt.comp (g := Real.tan)
        (f := fun v : EuclideanSpace ℝ (Fin 3) => shearAngle t p q (v 0) (v 1) / 2) v
        (Real.contDiffAt_tan.2 (cos_shearAngle_half_ne_zero ht hp' hq _ _))
        (hA t p q).contDiffAt
  fin_cases i
  · exact hT θ₀ a b hθ ha hb
  · exact hT φ₀ c d hφ hc hd
  · exact hp 2

/-- The map `Manifold3.shearFlat` is injective when the determinant `a d - b c` of its affine
part does not vanish. -/
theorem shearFlat_injective {θ₀ φ₀ a b c d : ℝ} (hθ : |θ₀| ≤ 1 / 2) (hφ : |φ₀| ≤ 1 / 2)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (shearFlat θ₀ φ₀ a b c d) := by
  intro v w h
  have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => 2 * Real.arctan (u 0)) h
  have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => 2 * Real.arctan (u 1)) h
  have e2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  change v 2 = w 2 at e2
  simp only [shearFlat, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  change 2 * Real.arctan (Real.tan (shearAngle θ₀ a b (v 0) (v 1) / 2)) =
    2 * Real.arctan (Real.tan (shearAngle θ₀ a b (w 0) (w 1) / 2)) at e0
  change 2 * Real.arctan (Real.tan (shearAngle φ₀ c d (v 0) (v 1) / 2)) =
    2 * Real.arctan (Real.tan (shearAngle φ₀ c d (w 0) (w 1) / 2)) at e1
  rw [two_arctan_tan_shearAngle hθ ha hb, two_arctan_tan_shearAngle hθ ha hb] at e0
  rw [two_arctan_tan_shearAngle hφ hc hd, two_arctan_tan_shearAngle hφ hc hd] at e1
  unfold shearAngle at e0 e1
  have h0 : (a * d - b * c) * (shrink (v 0) - shrink (w 0)) = 0 := by
    linear_combination 8 * d * e0 - 8 * b * e1
  have h1 : (a * d - b * c) * (shrink (v 1) - shrink (w 1)) = 0 := by
    linear_combination 8 * a * e1 - 8 * c * e0
  have h0' := shrink_injective (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hdet))
  have h1' := shrink_injective (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hdet))
  ext i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact e2

/-- The map `shearFlat` preserves the standard orientation of `ℝ³` when the matrix of the shear
has positive determinant. -/
theorem shearFlat_preserves {θ₀ φ₀ a b c d : ℝ} (hθ : |θ₀| ≤ 1 / 2) (hφ : |φ₀| ≤ 1 / 2)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2) (hdet : 0 < a * d - b * c) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (shearFlat θ₀ φ₀ a b c d) := by
  intro v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hdiff : DifferentiableAt ℝ (shearFlat θ₀ φ₀ a b c d) v :=
    ((contDiff_shearFlat hθ hφ ha hb hc hd).differentiable (by simp)).differentiableAt
  have hc0 : ∀ r : ℝ, HasDerivAt (fun _ : ℝ => r) 0 0 := fun r => hasDerivAt_const 0 r
  have hid : ∀ r : ℝ, HasDerivAt (fun t : ℝ => r + t) 1 0 := fun r => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add r
  -- the derivatives of the two tangents along the first two axes
  have hT0 : ∀ t p q : ℝ, |t| ≤ 1 / 2 → |p| ≤ 2 → |q| ≤ 2 →
      HasDerivAt (fun s : ℝ => Real.tan (shearAngle t p q (v 0 + s) (v 1) / 2))
        (1 / Real.cos (shearAngle t p q (v 0) (v 1) / 2) ^ 2 *
          (p * (1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)) / 8) / 2)) 0 := by
    intro t p q ht hp hq
    have h1 : HasDerivAt (fun s : ℝ => shearAngle t p q (v 0 + s) (v 1) / 2)
        (p * (1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)) / 8) / 2) 0 :=
      (((((hasDerivAt_shrink_add (v 0)).div_const 8).const_mul p).const_add t).add_const
        (q * (shrink (v 1) / 8))).div_const 2
    have h2 := (Real.hasDerivAt_tan (cos_shearAngle_half_ne_zero ht hp hq _ _)).comp 0 h1
    simpa [Function.comp_def] using h2
  have hT1 : ∀ t p q : ℝ, |t| ≤ 1 / 2 → |p| ≤ 2 → |q| ≤ 2 →
      HasDerivAt (fun s : ℝ => Real.tan (shearAngle t p q (v 0) (v 1 + s) / 2))
        (1 / Real.cos (shearAngle t p q (v 0) (v 1) / 2) ^ 2 *
          (q * (1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)) / 8) / 2)) 0 := by
    intro t p q ht hp hq
    have h1 : HasDerivAt (fun s : ℝ => shearAngle t p q (v 0) (v 1 + s) / 2)
        (q * (1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)) / 8) / 2) 0 :=
      ((((hasDerivAt_shrink_add (v 1)).div_const 8).const_mul q).const_add
        (t + p * (shrink (v 0) / 8))).div_const 2
    have h2 := (Real.hasDerivAt_tan (cos_shearAngle_half_ne_zero ht hp hq _ _)).comp 0 h1
    simpa [Function.comp_def] using h2
  obtain ⟨K₁, hK₁, hK₁'⟩ : ∃ K : ℝ, 0 < K ∧
      K = 1 / Real.cos (shearAngle θ₀ a b (v 0) (v 1) / 2) ^ 2 :=
    ⟨_, one_div_pos.2 (sq_pos_iff.2 (cos_shearAngle_half_ne_zero hθ ha hb _ _)), rfl⟩
  obtain ⟨K₂, hK₂, hK₂'⟩ : ∃ K : ℝ, 0 < K ∧
      K = 1 / Real.cos (shearAngle φ₀ c d (v 0) (v 1) / 2) ^ 2 :=
    ⟨_, one_div_pos.2 (sq_pos_iff.2 (cos_shearAngle_half_ne_zero hφ hc hd _ _)), rfl⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s : ℝ, 0 < s ∧ s = 1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)) :=
    ⟨_, one_div_pos.2 (mul_pos (by positivity) (sqrt_one_add_sq_pos (v 0))), rfl⟩
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s : ℝ, 0 < s ∧ s = 1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)) :=
    ⟨_, one_div_pos.2 (mul_pos (by positivity) (sqrt_one_add_sq_pos (v 1))), rfl⟩
  rw [← hs₀'] at hT0
  rw [← hs₁'] at hT1
  have e0 : fderiv ℝ (shearFlat θ₀ φ₀ a b c d) v (EuclideanSpace.single 0 1) =
      !₂[K₁ * (a * (s₀ / 8) / 2), K₂ * (c * (s₀ / 8) / 2), 0] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hdiff 0 0 ?_
      rw [hK₁']
      simpa [shearFlat] using hT0 θ₀ a b hθ ha hb
    · refine fderiv_single_apply_eq_self hdiff 0 1 ?_
      rw [hK₂']
      simpa [shearFlat] using hT0 φ₀ c d hφ hc hd
    · refine fderiv_single_apply_eq_self hdiff 0 2 ?_
      simpa [shearFlat] using hc0 (v 2)
  have e1 : fderiv ℝ (shearFlat θ₀ φ₀ a b c d) v (EuclideanSpace.single 1 1) =
      !₂[K₁ * (b * (s₁ / 8) / 2), K₂ * (d * (s₁ / 8) / 2), 0] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hdiff 1 0 ?_
      rw [hK₁']
      simpa [shearFlat] using hT1 θ₀ a b hθ ha hb
    · refine fderiv_single_apply_eq_self hdiff 1 1 ?_
      rw [hK₂']
      simpa [shearFlat] using hT1 φ₀ c d hφ hc hd
    · refine fderiv_single_apply_eq_self hdiff 1 2 ?_
      simpa [shearFlat] using hc0 (v 2)
  have e2 : fderiv ℝ (shearFlat θ₀ φ₀ a b c d) v (EuclideanSpace.single 2 1) = !₂[0, 0, 1] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hdiff 2 0 ?_
      simpa [shearFlat] using hc0 (Real.tan (shearAngle θ₀ a b (v 0) (v 1) / 2))
    · refine fderiv_single_apply_eq_self hdiff 2 1 ?_
      simpa [shearFlat] using hc0 (Real.tan (shearAngle φ₀ c d (v 0) (v 1) / 2))
    · refine fderiv_single_apply_eq_self hdiff 2 2 ?_
      simpa [shearFlat] using hid (v 2)
  have hfun : (fun j : Fin 3 => fderiv ℝ (shearFlat θ₀ φ₀ a b c d) v
      (EuclideanSpace.single j (1 : ℝ))) =
      ![!₂[K₁ * (a * (s₀ / 8) / 2), K₂ * (c * (s₀ / 8) / 2), 0],
        !₂[K₁ * (b * (s₁ / 8) / 2), K₂ * (d * (s₁ / 8) / 2), 0], !₂[0, 0, 1]] := by
    funext j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
  rw [hfun, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  have h := mul_pos (mul_pos (mul_pos hK₁ hK₂) (mul_pos hs₀ hs₁)) hdet
  nlinarith [h]

/-- A sheared crossing chart of the Clifford torus of the 3-sphere: a smooth injective map of
`ℝ³` into the sphere which preserves orientation, sends the lower half space to the solid torus
`x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2` and the upper half space to the other one, and gives the
point `(x, y, 0)` of the plane the angles `θ₀ + a r(x) + b r(y)` and `φ₀ + c r(x) + d r(y)` on
the torus, with `r = shrink / 8`. The matrix of the shear has positive determinant. -/
theorem exists_sheared_clifford_chart {θ₀ φ₀ a b c d : ℝ} (hθ : |θ₀| ≤ 1 / 2)
    (hφ : |φ₀| ≤ 1 / 2) (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2)
    (hdet : 0 < a * d - b * c) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
      (∀ v, ψ v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ↔
        v 2 ≤ 0) ∧
      (∀ v, ψ v ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ↔
        0 ≤ v 2) ∧
      ∀ x y : ℝ, (ψ !₂[x, y, 0] : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (shearAngle θ₀ a b x y) / √2, Real.sin (shearAngle θ₀ a b x y) / √2,
          Real.cos (shearAngle φ₀ c d x y) / √2, Real.sin (shearAngle φ₀ c d x y) / √2] := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (shearFlat θ₀ φ₀ a b c d) :=
    contMDiff_iff_contDiff.2 (contDiff_shearFlat hθ hφ ha hb hc hd)
  refine ⟨cliffordChart h1 h1 ∘ shearFlat θ₀ φ₀ a b c d, (contMDiff_cliffordChart h1 h1).comp hsm,
    fun v w h => shearFlat_injective hθ hφ ha hb hc hd hdet.ne'
      (cliffordMap_injective h1 h1 (congrArg Subtype.val h)),
    fun v => (cliffordChart_preserves h1 h1 (shearFlat θ₀ φ₀ a b c d v)).comp
      (shearFlat_preserves hθ hφ ha hb hc hd hdet v)
      ((contMDiff_cliffordChart h1 h1).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)),
    fun v => cliffordMap_mem_lower_iff h1 h1 (shearFlat θ₀ φ₀ a b c d v),
    fun v => cliffordMap_mem_upper_iff h1 h1 (shearFlat θ₀ φ₀ a b c d v), fun x y => ?_⟩
  change cliffordMap 1 1 (shearFlat θ₀ φ₀ a b c d !₂[x, y, 0]) = _
  have hv : shearFlat θ₀ φ₀ a b c d !₂[x, y, 0] =
      !₂[Real.tan (shearAngle θ₀ a b x y / 2), Real.tan (shearAngle φ₀ c d x y / 2), 0] := rfl
  rw [hv]
  ext i
  fin_cases i <;>
    simp [cliffordMap, cliffordAngle_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      sqrt_two_div_two, two_arctan_tan_shearAngle hθ ha hb, two_arctan_tan_shearAngle hφ hc hd]
      <;> ring

end Manifold3
