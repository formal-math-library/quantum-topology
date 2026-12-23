/-
The finger diagram of the 3-sphere: a Heegaard diagram of genus one with crossings of both signs.
-/
import Canon.Lemmas.Manifold3.ShearedChart
import Canon.Lemmas.Manifold3.ProjectiveCircles
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.HeegaardFloer.CliffordTorus

/-!
# The finger diagram of the 3-sphere

On the Clifford torus of the unit sphere of `ℝ⁴`, with the angles `θ` and `φ`, the standard
Heegaard diagram of genus one of the 3-sphere consists of a circle `φ = const` and a circle
`θ = const`, which cross once. Pushing each circle across the other by a finger move gives the
graphs `φ = f θ` and `θ = f φ` of the profile `f = HeegaardFloer.fingerAngle`: two circles that
cross three times, with the signs `1, -1, 1`. This file proves that these two circles form a
Heegaard diagram of the 3-sphere and computes its code (`Manifold3.IsHeegaardCode`), so that
invariants read off Heegaard codes can be tested on a diagram with crossings of both signs.

## Main results

* `Manifold3.isHeegaardDiagram_finger_sphere`: the two circles form a Heegaard diagram of genus
  one of the 3-sphere.
* `Manifold3.isHeegaardCrossing_finger`: the three crossings, with their signs.
* `Manifold3.isHeegaardCode_finger`: the lower circle reads the crossings `0, 1, 2`, the upper
  circle reads them `2, 1, 0`, and the signs are `1, -1, 1`.
* `Manifold3.exists_isHeegaardCode_finger`: circles with this code exist.
-/

open scoped Manifold Real ContDiff
open Module Metric Set HeegaardFloer

namespace Manifold3

/-! ### The two circles of the finger diagram are attaching circles -/

section Complex

variable {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The lower circle of the finger diagram, the graph of the profile over the first angle, is an
attaching circle of the solid torus `‖p.1‖ ≤ ‖p.2‖`: it is the image of a standard circle under
a homeomorphism of the sphere that keeps the two solid tori. -/
theorem isAttachingCircles_fingerLower
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) =
      ((u : ℂ) / √2, Complex.exp (fingerShear ((u : ℂ) / √2) * Complex.I) / √2)) :
    IsAttachingCircles
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} γ := by
  have h0 : ∀ i u, (fingerTwist.symm (γ i u) : ℂ × ℂ) =
      ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2) := by
    intro i u
    rw [coe_fingerTwist_symm, hγ]
    refine Prod.ext rfl ?_
    simp only
    rw [div_mul_eq_mul_div, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Circle.coe_one]
  have h := (isAttachingCircles_clifford 1 h0).image fingerTwist
  rw [image_setOf_norm_eq fingerTwist norm_fingerTwist fun x y => x ≤ y,
    image_setOf_norm_eq fingerTwist norm_fingerTwist fun x y => y ≤ x] at h
  have e1 : (fun i => fingerTwist ∘ fun u => fingerTwist.symm (γ i u)) = γ :=
    funext fun i => funext fun u => fingerTwist.apply_symm_apply _
  rw [e1] at h
  exact h

/-- The upper circle of the finger diagram, the graph of the profile over the second angle, is
an attaching circle of the solid torus `‖p.2‖ ≤ ‖p.1‖`. -/
theorem isAttachingCircles_fingerUpper
    (hγ : ∀ j u, (γ j u : ℂ × ℂ) =
      (Complex.exp (fingerShear ((u : ℂ) / √2) * Complex.I) / √2, (u : ℂ) / √2)) :
    IsAttachingCircles
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} γ := by
  have h0 : ∀ j u, (fingerTwistUpper.symm (γ j u) : ℂ × ℂ) =
      (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2) := by
    intro j u
    rw [coe_fingerTwistUpper_symm, hγ]
    refine Prod.ext ?_ rfl
    simp only
    rw [div_mul_eq_mul_div, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Circle.coe_one]
  have h := (isAttachingCircles_clifford_swap 1 h0).image fingerTwistUpper
  rw [image_setOf_norm_eq fingerTwistUpper norm_fingerTwistUpper fun x y => y ≤ x,
    image_setOf_norm_eq fingerTwistUpper norm_fingerTwistUpper fun x y => x ≤ y] at h
  have e1 : (fun j => fingerTwistUpper ∘ fun u => fingerTwistUpper.symm (γ j u)) = γ :=
    funext fun j => funext fun u => fingerTwistUpper.apply_symm_apply _
  rw [e1] at h
  exact h

end Complex

/-! ### The finger diagram on the unit sphere of `ℝ⁴` -/

section Finger

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A point of the Clifford torus of the unit sphere of `ℝ⁴` with the angles `θ` and `φ` is, in
complex coordinates, the point `HeegaardFloer.cliffordPoint` of these angles. -/
theorem complexCoord_eq_cliffordPoint
    {e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (he : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (e x : ℂ × ℂ) = ((⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {θ φ : ℝ}
    (hx : (x : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos θ / √2, Real.sin θ / √2, Real.cos φ / √2, Real.sin φ / √2]) :
    e x = cliffordPoint ⟨θ, φ⟩ := by
  refine Subtype.ext ?_
  rw [he, hx]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simp [cliffordPoint_fst, Complex.exp_ofReal_mul_I_re]
  · simp [cliffordPoint_fst, Complex.exp_ofReal_mul_I_im]
  · simp [cliffordPoint_snd, Complex.exp_ofReal_mul_I_re]
  · simp [cliffordPoint_snd, Complex.exp_ofReal_mul_I_im]

/-- Complex coordinates of the sphere in which the two circles of the finger diagram, the graphs
of the profile `HeegaardFloer.fingerAngle` over the first and over the second angle of the
Clifford torus, become the circles of `HeegaardFloer`. -/
theorem exists_finger_complexCoord
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2]) :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      e.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∧
      e.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ∧
      (∀ i (s : ℝ), e (α i (Circle.exp s)) = cliffordPoint ⟨s - π, fingerAngle (s - π)⟩) ∧
      (∀ j (s : ℝ), e (β j (Circle.exp s)) = cliffordPoint ⟨fingerAngle (s - π), s - π⟩) ∧
      (∀ i u, (e (α i (Circle.exp π * u)) : ℂ × ℂ) =
        ((u : ℂ) / √2, Complex.exp (fingerShear ((u : ℂ) / √2) * Complex.I) / √2)) ∧
      ∀ j u, (e (β j (Circle.exp π * u)) : ℂ × ℂ) =
        (Complex.exp (fingerShear ((u : ℂ) / √2) * Complex.I) / √2, (u : ℂ) / √2) := by
  obtain ⟨e, he, -, h1, h2⟩ := exists_homeomorph_sphere_complexSphere_neg
  have hA : ∀ i (s : ℝ), e (α i (Circle.exp s)) = cliffordPoint ⟨s - π, fingerAngle (s - π)⟩ :=
    fun i s => complexCoord_eq_cliffordPoint he (hα i s)
  have hB : ∀ j (s : ℝ), e (β j (Circle.exp s)) = cliffordPoint ⟨fingerAngle (s - π), s - π⟩ :=
    fun j s => complexCoord_eq_cliffordPoint he (hβ j s)
  refine ⟨e, h1, h2, hA, hB, fun i u => ?_, fun j u => ?_⟩
  · rw [← Circle.exp_arg u, ← Circle.exp_add, hA, add_sub_cancel_left, Circle.coe_exp,
      fingerShear_exp_div]
    rfl
  · rw [← Circle.exp_arg u, ← Circle.exp_add, hB, add_sub_cancel_left, Circle.coe_exp,
      fingerShear_exp_div]
    rfl

/-- The finger diagram on the Clifford torus of the unit sphere of `ℝ⁴` is a Heegaard diagram of
genus one of the 3-sphere: the lower circle is the graph `φ = f θ` and the upper circle is the
graph `θ = f φ` of the profile `f = HeegaardFloer.fingerAngle`, in the angles `θ`, `φ` of the
torus, each circle being based at the point of angle `-π`. -/
theorem isHeegaardDiagram_finger_sphere
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2]) :
    IsHeegaardDiagram 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β := by
  obtain ⟨e, h1, h2, -, -, hα₀, hβ₀⟩ := exists_finger_complexCoord hα hβ
  have ha := (((isAttachingCircles_fingerLower hα₀).comp_mul (Circle.exp π)⁻¹).image e.symm)
  have hb := (((isAttachingCircles_fingerUpper hβ₀).comp_mul (Circle.exp π)⁻¹).image e.symm)
  rw [h1, h2] at ha
  rw [h1, h2] at hb
  have e1 : (fun i => e.symm ∘ fun u => e (α i (Circle.exp π * ((Circle.exp π)⁻¹ * u)))) = α :=
    funext fun i => funext fun u => by simp
  have e2 : (fun j => e.symm ∘ fun u => e (β j (Circle.exp π * ((Circle.exp π)⁻¹ * u)))) = β :=
    funext fun j => funext fun u => by simp
  rw [e1] at ha
  rw [e2] at hb
  exact isHeegaardDiagram_iff.2 ⟨isHeegaardSplitting_clifford_sphere, ha, hb⟩

/-- The product of a real number and its image under `shrink` is not negative. -/
theorem mul_shrink_nonneg (x : ℝ) : 0 ≤ x * shrink x :=
  mul_nonneg_of_shrink_mul_nonneg (mul_self_nonneg (shrink x))

/-- A crossing of the finger diagram from a sheared chart. Suppose that near the angle `θ₀` the
profile is the affine function `θ₀ + r ↦ φ₀ + c r`, and near the angle `φ₀` the affine function
`φ₀ + d r ↦ θ₀ + b r`, where `d` is the sign `ε`, and that `d - b c` is positive. Then the lower
and the upper circle cross at the point of angles `(θ₀, φ₀)` with sign `ε`. -/
theorem isHeegaardCrossing_finger_of_affine
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2])
    {θ₀ φ₀ b c : ℝ} (ε : ℤˣ) (hθ : |θ₀| ≤ 1 / 2) (hφ : |φ₀| ≤ 1 / 2) (hb : |b| ≤ 2)
    (hc : |c| ≤ 2) (hdet : 0 < 1 * (((ε : ℤ) : ℝ)) - b * c)
    (hx : ∀ r : ℝ, |r| ≤ 1 / 8 → fingerAngle (θ₀ + r) = φ₀ + c * r)
    (hy : ∀ r : ℝ, |r| ≤ 1 / 8 → fingerAngle (φ₀ + ((ε : ℤ) : ℝ) * r) = θ₀ + b * r) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (α 0) (β 0) (Circle.exp (π + θ₀)) (Circle.exp (π + φ₀)) ε := by
  have hε : (((ε : ℤ) : ℝ)) = 1 ∨ (((ε : ℤ) : ℝ)) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hd : |(((ε : ℤ) : ℝ))| ≤ 2 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hd2 : (((ε : ℤ) : ℝ)) * (((ε : ℤ) : ℝ)) = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hr : ∀ z : ℝ, |shrink z / 8| ≤ 1 / 8 := fun z => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [(abs_shrink_lt_one z).le]
  have hπ := Real.pi_gt_three
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := exists_sheared_clifford_chart hθ hφ
    (by norm_num : |(1 : ℝ)| ≤ 2) hb hc hd hdet
  have h00 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> simp
  have hx0 := hx 0 (by norm_num)
  have hy0 := hy 0 (by norm_num)
  rw [add_zero, mul_zero, add_zero] at hx0
  rw [mul_zero, add_zero, mul_zero, add_zero] at hy0
  refine (isHeegaardDiagram_finger_sphere hα hβ).isHeegaardCrossing 0 0
    ⟨ψ, h1, h2, h3, ?_, ?_, h4, h5, fun x => ⟨shrink x / 8, ?_, ?_, ?_⟩,
    fun y => ⟨((ε : ℤ) : ℝ) * (shrink y / 8), ?_, ?_, ?_⟩⟩
  · refine Subtype.ext ?_
    rw [h00, h6, hα, add_sub_cancel_left, hx0]
    simp [shearAngle, shrink_zero]
  · refine Subtype.ext ?_
    rw [h00, h6, hβ, add_sub_cancel_left, hy0]
    simp [shearAngle, shrink_zero]
  · exact lt_of_le_of_lt (hr x) (by linarith)
  · have h := mul_shrink_nonneg x
    have e : x * (shrink x / 8) = x * shrink x / 8 := by ring
    rw [e]
    positivity
  · refine Subtype.ext ?_
    have e : π + θ₀ + shrink x / 8 - π = θ₀ + shrink x / 8 := by ring
    rw [h6, ← Circle.exp_add, hα, e, hx _ (hr x)]
    simp [shearAngle, shrink_zero]
  · rw [abs_mul]
    rcases hε with h | h <;> rw [h] <;> simp <;> linarith [hr y]
  · have h := mul_shrink_nonneg y
    have e : ((ε : ℤ) : ℝ) * y * (((ε : ℤ) : ℝ) * (shrink y / 8)) =
        ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * (y * shrink y / 8) := by ring
    rw [e, hd2, one_mul]
    positivity
  · refine Subtype.ext ?_
    have e : π + φ₀ + ((ε : ℤ) : ℝ) * (shrink y / 8) - π =
        φ₀ + ((ε : ℤ) : ℝ) * (shrink y / 8) := by ring
    rw [h6, ← Circle.exp_add, hβ, e, hy _ (hr y)]
    simp [shearAngle, shrink_zero]

/-- The three crossings of the finger diagram of the 3-sphere, at the points of angles
`(-1/2, 1/2)`, `(0, 0)` and `(1/2, -1/2)` of the Clifford torus, for the standard orientation of
the sphere: the two outer ones have sign `1`, the middle one, where both circles have slope `-2`,
has sign `-1`. -/
theorem isHeegaardCrossing_finger
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2]) (p : Fin 3) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (α 0) (β 0) (Circle.exp (π + (fingerCenter p).re)) (Circle.exp (π + (fingerCenter p).im))
      ((![1, -1, 1] : Fin 3 → ℤˣ) p) := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · have h := isHeegaardCrossing_finger_of_affine hα hβ (θ₀ := -(1 / 2)) (φ₀ := 1 / 2) (b := 0)
      (c := 0) 1 (by rw [abs_neg]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun r hr => by
        rw [fingerAngle_of_ge (by linarith [(abs_le.1 hr).1]) (by linarith [(abs_le.1 hr).2])]
        ring)
      (fun r hr => by
        rw [fingerAngle_of_le (by norm_num; linarith [(abs_le.1 hr).1])
          (by norm_num; linarith [(abs_le.1 hr).2])]
        ring)
    simpa [fingerCenter_zero] using h
  · have h := isHeegaardCrossing_finger_of_affine hα hβ (θ₀ := 0) (φ₀ := 0) (b := 2)
      (c := -2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun r hr => by
        rw [fingerAngle_of_abs_le_quarter (by rw [zero_add]; linarith)]
        ring)
      (fun r hr => by
        rw [fingerAngle_of_abs_le_quarter (by norm_num; linarith)]
        norm_num)
    simpa [fingerCenter_one] using h
  · have h := isHeegaardCrossing_finger_of_affine hα hβ (θ₀ := 1 / 2) (φ₀ := -(1 / 2)) (b := 0)
      (c := 0) 1 (by norm_num) (by rw [abs_neg]; norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun r hr => by
        rw [fingerAngle_of_le (by linarith [(abs_le.1 hr).1]) (by linarith [(abs_le.1 hr).2])]
        ring)
      (fun r hr => by
        rw [fingerAngle_of_ge (by norm_num; linarith [(abs_le.1 hr).1])
          (by norm_num; linarith [(abs_le.1 hr).2])]
        ring)
    simpa [fingerCenter_two] using h

/-- The profile of the finger exchanges the two angles of each of the three crossing points,
which lie in the window of half width `1 / 2`. -/
theorem fingerAngle_fingerCenter (p : Fin 3) :
    |(fingerCenter p).re| ≤ 1 / 2 ∧ |(fingerCenter p).im| ≤ 1 / 2 ∧
      fingerAngle (fingerCenter p).re = (fingerCenter p).im ∧
      fingerAngle (fingerCenter p).im = (fingerCenter p).re := by
  obtain rfl | rfl | rfl := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) p
  · rw [fingerCenter_zero]
    refine ⟨by simp [abs_of_pos], by simp [abs_of_pos], ?_, ?_⟩
    · exact fingerAngle_of_ge (by norm_num) (by norm_num)
    · exact fingerAngle_of_le (by norm_num) (by norm_num)
  · rw [fingerCenter_one]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simpa using fingerAngle_of_abs_le_quarter (x := 0) (by norm_num)
    · simpa using fingerAngle_of_abs_le_quarter (x := 0) (by norm_num)
  · rw [fingerCenter_two]
    refine ⟨by simp [abs_of_pos], by simp [abs_of_pos], ?_, ?_⟩
    · exact fingerAngle_of_le (by norm_num) (by norm_num)
    · exact fingerAngle_of_ge (by norm_num) (by norm_num)

/-- The code of the finger diagram of the 3-sphere. On the Clifford torus of the unit sphere of
`ℝ⁴`, with angles `θ` and `φ`, let the lower circle be the graph `φ = f θ` and the upper circle
the graph `θ = f φ` of the profile `f = HeegaardFloer.fingerAngle`, both based at the angle `-π`.
The two circles cross three times; the lower circle meets the crossings in the order `0, 1, 2`,
the upper circle in the order `2, 1, 0`, and for the standard orientation of the sphere the
signs are `1, -1, 1`: a Heegaard diagram of the 3-sphere with crossings of both signs. -/
theorem isHeegaardCode_finger
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2]) :
    IsHeegaardCode (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![1, -1, 1] := by
  obtain ⟨e, -, -, hA, hB, hα₀, hβ₀⟩ := exists_finger_complexCoord hα hβ
  have hπ := Real.pi_gt_three
  have hPα : ∀ p : Fin 3, e (α 0 (Circle.exp (π + (fingerCenter p).re))) =
      cliffordPoint (fingerCenter p) := fun p => by
    rw [hA, add_sub_cancel_left, (fingerAngle_fingerCenter p).2.2.1]
  refine ⟨isHeegaardDiagram_finger_sphere hα hβ, fun _ => 0, fun _ => 0,
    fun p => π + (fingerCenter p).re, fun p => π + (fingerCenter p).im, fun p => ?_,
    fun p => isHeegaardCrossing_finger hα hβ p, fun x y h => ?_, fun i₀ j₀ u v huv => ?_,
    fun i₀ => ⟨?_, fun x => ?_⟩, fun j₀ => ⟨?_, fun x => ?_⟩⟩
  · obtain ⟨h1, h2, -, -⟩ := fingerAngle_fingerCenter p
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have h' := congrArg e h
    simp only at h'
    rw [hPα, hPα] at h'
    exact injective_cliffordPoint_fingerCenter h'
  · set u' : Circle := (Circle.exp π)⁻¹ * u with hu'
    set v' : Circle := (Circle.exp π)⁻¹ * v with hv'
    have hu : Circle.exp π * u' = u := by rw [hu', mul_inv_cancel_left]
    have hv : Circle.exp π * v' = v := by rw [hv', mul_inv_cancel_left]
    obtain ⟨z, hz⟩ := exists_cliffordPoint_eq_fingerLower
      (α := fun i u => e (α i (Circle.exp π * u))) hα₀ i₀ u'
    simp only [hu] at hz
    have h1 : OnFinger z.re z.im :=
      (cliffordPoint_mem_range_fingerLower (α := fun i u => e (α i (Circle.exp π * u))) hα₀ z).1
        ⟨(i₀, u'), by simp only [Function.uncurry_apply_pair, hu, hz]⟩
    have h2 : OnFinger z.im z.re :=
      (cliffordPoint_mem_range_fingerUpper (β := fun j u => e (β j (Circle.exp π * u))) hβ₀ z).1
        ⟨(j₀, v'), by simp only [Function.uncurry_apply_pair, hv, hz, huv]⟩
    obtain ⟨p, hp⟩ := (onFinger_and_onFinger_iff_exists z).1 ⟨h1, h2⟩
    exact ⟨p, e.injective (by rw [hPα p, hp, hz])⟩
  · simp [fingerCenter]
    norm_num
  · have hi : (0 : Fin 1) = i₀ := Subsingleton.elim _ _
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := (by decide : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2) x
    simpa [hi] using hx
  · simp [fingerCenter]
    norm_num
  · have hj : (0 : Fin 1) = j₀ := Subsingleton.elim _ _
    have hx : x = 2 ∨ x = 1 ∨ x = 0 := (by decide : ∀ p : Fin 3, p = 2 ∨ p = 1 ∨ p = 0) x
    simpa [hj] using hx

/-- The profile `HeegaardFloer.fingerAngle` at the argument of the point `exp (s i)` of the
circle, shifted by `π`, is the profile at `s - π`. -/
theorem fingerAngle_arg_exp_sub_pi (s : ℝ) :
    fingerAngle (Complex.arg (Circle.exp s : ℂ) - π) = fingerAngle (s - π) := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I]
  have h := toIocMod_sub_self_eq_mul Real.two_pi_pos (-π) s
  have e : toIocMod Real.two_pi_pos (-π) s - π =
      s - π + ((-toIocDiv Real.two_pi_pos (-π) s : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linarith
  rw [e, fingerAngle_add_int_mul]

/-- The two circles of the finger diagram exist: there are maps of the circle into the unit
sphere of `ℝ⁴` with the coordinates of the graphs of the profile `HeegaardFloer.fingerAngle`
over the first and over the second angle of the Clifford torus. -/
theorem exists_finger_circles :
    ∃ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
          Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2]) ∧
      ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (fingerAngle (s - π)) / √2, Real.sin (fingerAngle (s - π)) / √2,
          Real.cos (s - π) / √2, Real.sin (s - π) / √2] := by
  refine ⟨fun _ u => cliffordLower (Circle.exp (fingerAngle (Complex.arg (u : ℂ) - π)))
      (Circle.exp (-π) * u),
    fun _ u => cliffordUpper (Circle.exp (fingerAngle (Complex.arg (u : ℂ) - π)))
      (Circle.exp (-π) * u), fun _ s => ?_, fun _ s => ?_⟩
  · rw [coe_cliffordLower, fingerAngle_arg_exp_sub_pi, ← Circle.exp_add, Circle.coe_exp,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_add_eq_sub]
  · rw [coe_cliffordUpper, fingerAngle_arg_exp_sub_pi, ← Circle.exp_add, Circle.coe_exp,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_add_eq_sub]

/-- The 3-sphere has a Heegaard diagram of genus one with three crossings, read `0, 1, 2` along
the lower circle and `2, 1, 0` along the upper circle, whose signs for the standard orientation
are `1, -1, 1`: the finger diagram. -/
theorem exists_isHeegaardCode_finger :
    ∃ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsHeegaardCode (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        α β (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![1, -1, 1] := by
  obtain ⟨α, β, hα, hβ⟩ := exists_finger_circles
  exact ⟨α, β, isHeegaardCode_finger hα hβ⟩

end Finger

end Manifold3
