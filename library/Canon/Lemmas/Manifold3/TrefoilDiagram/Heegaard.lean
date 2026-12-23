/-
The circles of the genus one diagram of the trefoil form a Heegaard diagram of the three-sphere.
-/
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.TrefoilDiagram.Profile

/-!
# The sheared circles form a Heegaard diagram

The lower circle of the trefoil diagram is the image of the standard lower circle
`u ↦ (u / √2, -1 / √2)` under a shear of the three-sphere that turns the second complex
coordinate by an angle depending on the first, and the upper circle is the image of the
standard upper circle under the shear with the two coordinates exchanged.  Both shears are
homeomorphisms of the sphere that keep the two solid tori, so the sheared circles form a
Heegaard diagram on the Clifford splitting.

## Main results

* `Manifold3.TrefoilDiagram.isHeegaardDiagram`: the sheared circles form a Heegaard diagram of
  genus one of the three-sphere.
-/

open Real Metric Set Topology

namespace Manifold3

namespace TrefoilDiagram

/-- The shear of `ℝ⁴ = ℂ²` that turns the second complex coordinate by `σ` times the angle
`shearAngle (√2 Im z₁)`. -/
noncomputable def shearMap (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1,
    x 2 * cos (σ * shearAngle (√2 * x 1)) - x 3 * sin (σ * shearAngle (√2 * x 1)),
    x 2 * sin (σ * shearAngle (√2 * x 1)) + x 3 * cos (σ * shearAngle (√2 * x 1))]

/-- The shear is continuous. -/
theorem continuous_shearMap (σ : ℝ) : Continuous (shearMap σ) := by
  have hφ : Continuous fun x : EuclideanSpace ℝ (Fin 4) => σ * shearAngle (√2 * x 1) := by
    unfold shearAngle
    exact continuous_const.mul (continuous_const.mul (continuous_profile.comp (by fun_prop)))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simp
    fun_prop
  · simp
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 2).mul
      (continuous_cos.comp hφ)).sub ((by fun_prop : Continuous fun x :
        EuclideanSpace ℝ (Fin 4) => x 3).mul (continuous_sin.comp hφ))
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 2).mul
      (continuous_sin.comp hφ)).add ((by fun_prop : Continuous fun x :
        EuclideanSpace ℝ (Fin 4) => x 3).mul (continuous_cos.comp hφ))

/-- The shear keeps the squared norms of the two complex coordinates. -/
theorem shearMap_sq (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shearMap σ x 0 ^ 2 + shearMap σ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 ∧
      shearMap σ x 2 ^ 2 + shearMap σ x 3 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  refine ⟨rfl, ?_⟩
  change (x 2 * cos (σ * shearAngle (√2 * x 1)) - x 3 * sin (σ * shearAngle (√2 * x 1))) ^ 2 +
    (x 2 * sin (σ * shearAngle (√2 * x 1)) + x 3 * cos (σ * shearAngle (√2 * x 1))) ^ 2 = _
  nlinarith [sin_sq_add_cos_sq (σ * shearAngle (√2 * x 1))]

/-- The shears by opposite angles undo each other. -/
theorem shearMap_neg_shearMap (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shearMap (-σ) (shearMap σ x) = x := by
  have h1 : shearMap σ x 1 = x 1 := rfl
  ext i
  fin_cases i
  · rfl
  · rfl
  · change shearMap σ x 2 * cos (-σ * shearAngle (√2 * shearMap σ x 1)) -
      shearMap σ x 3 * sin (-σ * shearAngle (√2 * shearMap σ x 1)) = x 2
    rw [h1, neg_mul, cos_neg, sin_neg]
    change (x 2 * cos (σ * shearAngle (√2 * x 1)) - x 3 * sin (σ * shearAngle (√2 * x 1))) *
      cos (σ * shearAngle (√2 * x 1)) -
      (x 2 * sin (σ * shearAngle (√2 * x 1)) + x 3 * cos (σ * shearAngle (√2 * x 1))) *
      -sin (σ * shearAngle (√2 * x 1)) = x 2
    linear_combination x 2 * sin_sq_add_cos_sq (σ * shearAngle (√2 * x 1))
  · change shearMap σ x 2 * sin (-σ * shearAngle (√2 * shearMap σ x 1)) +
      shearMap σ x 3 * cos (-σ * shearAngle (√2 * shearMap σ x 1)) = x 3
    rw [h1, neg_mul, cos_neg, sin_neg]
    change (x 2 * cos (σ * shearAngle (√2 * x 1)) - x 3 * sin (σ * shearAngle (√2 * x 1))) *
      -sin (σ * shearAngle (√2 * x 1)) +
      (x 2 * sin (σ * shearAngle (√2 * x 1)) + x 3 * cos (σ * shearAngle (√2 * x 1))) *
      cos (σ * shearAngle (√2 * x 1)) = x 3
    linear_combination x 3 * sin_sq_add_cos_sq (σ * shearAngle (√2 * x 1))

/-- The shear maps the unit sphere into itself. -/
theorem shearMap_mem_sphere (σ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    shearMap σ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  refine mem_sphere_fin_four ?_
  have h := sphere_fin_four_sq x
  have h2 := (shearMap_sq σ (x : EuclideanSpace ℝ (Fin 4))).2
  change (x.1 2 * cos (σ * shearAngle (√2 * x.1 1)) -
      x.1 3 * sin (σ * shearAngle (√2 * x.1 1))) ^ 2 +
    (x.1 2 * sin (σ * shearAngle (√2 * x.1 1)) +
      x.1 3 * cos (σ * shearAngle (√2 * x.1 1))) ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 at h2
  linarith

/-- The shear of the three-sphere that turns the second complex coordinate by `σ` times the
angle `shearAngle (√2 Im z₁)`. -/
noncomputable def shear (σ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨shearMap σ x, shearMap_mem_sphere σ x⟩
  invFun x := ⟨shearMap (-σ) x, shearMap_mem_sphere (-σ) x⟩
  left_inv x := Subtype.ext (shearMap_neg_shearMap σ x)
  right_inv x := Subtype.ext (by
    have h := shearMap_neg_shearMap (-σ) (x : EuclideanSpace ℝ (Fin 4))
    rwa [neg_neg] at h)
  continuous_toFun := ((continuous_shearMap σ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shearMap (-σ)).comp continuous_subtype_val).subtype_mk _

/-- A homeomorphism that keeps a set, in both directions, maps it onto itself. -/
private theorem image_eq_of_forall_mem_iff {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X)
    {H : Set X}
    (h : ∀ x, e x ∈ H ↔ x ∈ H) : e '' H = H := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx
  · intro hy
    exact ⟨e.symm y, (h _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩

/-- **The circles of the trefoil diagram form a Heegaard diagram** of genus one on the Clifford
splitting of the three-sphere. -/
theorem isHeegaardDiagram :
    IsHeegaardDiagram 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (fun _ => lowerCircle) (fun _ => upperCircle) := by
  obtain ⟨α, β, hα, hβ⟩ := exists_clifford_circles (Circle.exp π) (Circle.exp π)
  have hd := isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα hβ
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  -- the two shears keep the two solid tori
  have hL : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((shear 1 x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (shear 1 x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
        = (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) ∧
      ((shear 1 x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (shear 1 x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
        = (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) :=
    fun x => shearMap_sq 1 x
  let U := Kirby.swapSphere.trans ((shear 1).trans Kirby.swapSphere)
  have hU : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((U x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (U x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
        = (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) ∧
      ((U x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (U x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
        = (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) := by
    intro x
    have h := shearMap_sq 1 (Kirby.swapSphere x : EuclideanSpace ℝ (Fin 4))
    have e : (U x : EuclideanSpace ℝ (Fin 4)) =
        !₂[shearMap 1 (Kirby.swapSphere x) 2, shearMap 1 (Kirby.swapSphere x) 3,
          shearMap 1 (Kirby.swapSphere x) 0, shearMap 1 (Kirby.swapSphere x) 1] :=
      Kirby.coe_swapSphere _
    have e' : (Kirby.swapSphere x : EuclideanSpace ℝ (Fin 4)) = !₂[x.1 2, x.1 3, x.1 0, x.1 1] :=
      Kirby.coe_swapSphere x
    rw [e]
    rw [e'] at h
    exact ⟨h.2, h.1⟩
  have d1 := hd.map_lower (shear 1)
    (image_eq_of_forall_mem_iff _ fun x => by
      simp only [mem_ofPred_eq, (hL x).1, (hL x).2])
    (image_eq_of_forall_mem_iff _ fun x => by
      simp only [mem_ofPred_eq, (hL x).1, (hL x).2])
  have d2 := (d1.symm.map_lower U
    (image_eq_of_forall_mem_iff _ fun x => by
      simp only [mem_ofPred_eq, (hU x).1, (hU x).2])
    (image_eq_of_forall_mem_iff _ fun x => by
      simp only [mem_ofPred_eq, (hU x).1, (hU x).2])).symm
  have e1 : (fun _ : Fin 1 => lowerCircle) = fun i u => shear 1 (α i u) := by
    funext i u
    apply Subtype.ext
    change _ = shearMap 1 (α i u)
    rw [hα, circle_exp_pi_re, circle_exp_pi_im]
    ext j
    fin_cases j
    · rfl
    · rfl
    · change -cos (shearAngle (u : ℂ).im) / √2 =
        -1 / √2 * cos (1 * shearAngle (√2 * ((u : ℂ).im / √2))) -
          0 / √2 * sin (1 * shearAngle (√2 * ((u : ℂ).im / √2)))
      rw [mul_div_cancel₀ _ hs2, one_mul]
      ring
    · change -sin (shearAngle (u : ℂ).im) / √2 =
        -1 / √2 * sin (1 * shearAngle (√2 * ((u : ℂ).im / √2))) +
          0 / √2 * cos (1 * shearAngle (√2 * ((u : ℂ).im / √2)))
      rw [mul_div_cancel₀ _ hs2, one_mul]
      ring
  have e2 : (fun _ : Fin 1 => upperCircle) = fun j u => U (β j u) := by
    funext j u
    apply Subtype.ext
    have hsw : (Kirby.swapSphere (β j u) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0 / √2] := by
      rw [Kirby.coe_swapSphere, hβ, circle_exp_pi_re, circle_exp_pi_im]
      rfl
    have hU' : (U (β j u) : EuclideanSpace ℝ (Fin 4)) =
        !₂[shearMap 1 (Kirby.swapSphere (β j u)) 2, shearMap 1 (Kirby.swapSphere (β j u)) 3,
          shearMap 1 (Kirby.swapSphere (β j u)) 0, shearMap 1 (Kirby.swapSphere (β j u)) 1] :=
      Kirby.coe_swapSphere _
    rw [hU', hsw]
    ext k
    fin_cases k
    · change -cos (shearAngle (u : ℂ).im) / √2 =
        -1 / √2 * cos (1 * shearAngle (√2 * ((u : ℂ).im / √2))) -
          0 / √2 * sin (1 * shearAngle (√2 * ((u : ℂ).im / √2)))
      rw [mul_div_cancel₀ _ hs2, one_mul]
      ring
    · change -sin (shearAngle (u : ℂ).im) / √2 =
        -1 / √2 * sin (1 * shearAngle (√2 * ((u : ℂ).im / √2))) +
          0 / √2 * cos (1 * shearAngle (√2 * ((u : ℂ).im / √2)))
      rw [mul_div_cancel₀ _ hs2, one_mul]
      ring
    · rfl
    · rfl
  rw [e1, e2]
  exact d2

end TrefoilDiagram

end Manifold3
