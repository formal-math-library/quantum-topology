/-
Crossing charts of the standard diagram of genus one of real projective three-space.
-/
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Manifold3.HeegaardCode

/-!
# The two crossings of the standard diagram of real projective three-space

The Clifford chart of the 3-sphere (`Manifold3.cliffordChart`) has opposite points in its image,
so its composite with the projection onto real projective three-space is not injective. This
file shrinks the first two coordinate axes of `ℝ³` to open intervals first; the image of the
shrunk chart lies in an open half of the sphere, and its composite with the projection is a
chart of real projective three-space.

## Main definitions and results

* `Manifold3.shrink`, `Manifold3.axisShrink`: the map `x ↦ x / √(1 + x²)` of the line onto the
  open interval `(-1, 1)`, and the map of `ℝ³` which applies it to the first two coordinates.
* `Manifold3.axisShrink_preserves`: the latter preserves the standard orientation.
* `Manifold3.exists_clifford_crossing_chart_pos`: a crossing chart of the standard diagram of
  genus one of the 3-sphere whose image lies in an open half of the sphere.
* `Manifold3.isHeegaardCrossing_projectiveCover`,
  `Manifold3.isHeegaardCrossing_projectiveCover_exp_pi`: the images in real projective
  three-space of a lower and an upper circle of the Clifford torus cross with sign `1` at the
  images of the two points `(b, a) / √2` and `(-b, a) / √2`.
-/

open scoped Manifold Real ContDiff
open Module Metric Set

noncomputable section

namespace Manifold3

/-! ### Shrinking the line to an interval -/

/-- The map `x ↦ x / √(1 + x²)` of the real line onto the open interval `(-1, 1)`. -/
def shrink (x : ℝ) : ℝ := x / √(1 + x ^ 2)

theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem shrink_zero : shrink 0 = 0 := by simp [shrink]

theorem abs_shrink_lt_one (x : ℝ) : |shrink x| < 1 := by
  have h := sqrt_one_add_sq_pos x
  rw [shrink, abs_div, abs_of_pos h, div_lt_one h]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [sq_abs]
  linarith

/-- The map `shrink` is injective: `x` is recovered from `shrink x`. -/
theorem shrink_div_sqrt (x : ℝ) : shrink x / √(1 - shrink x ^ 2) = x := by
  have h := sqrt_one_add_sq_pos x
  have h2 : (√(1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 - shrink x ^ 2 = (1 / √(1 + x ^ 2)) ^ 2 := by
    rw [shrink, div_pow, div_pow, h2]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity), shrink]
  field_simp

theorem shrink_injective : Function.Injective shrink := fun x y h => by
  rw [← shrink_div_sqrt x, ← shrink_div_sqrt y, h]

/-- `shrink x` has the sign of `x`. -/
theorem mul_nonneg_of_shrink_mul_nonneg {x θ : ℝ} (h : 0 ≤ shrink x * θ) : 0 ≤ x * θ := by
  have hs := sqrt_one_add_sq_pos x
  have h1 : x * θ = √(1 + x ^ 2) * (shrink x * θ) := by
    rw [shrink]
    field_simp
  rw [h1]
  exact mul_nonneg hs.le h

theorem hasDerivAt_shrink (x : ℝ) :
    HasDerivAt shrink (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
  have hs := sqrt_one_add_sq_pos x
  have h2 : (√(1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h3 := h1.sqrt (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  have h4 := (hasDerivAt_id x).div h3 hs.ne'
  refine h4.congr_deriv ?_
  simp only [id]
  field_simp
  rw [h2]
  ring

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  unfold shrink
  refine contDiff_id.div ?_ fun x => (sqrt_one_add_sq_pos x).ne'
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity

/-- The map of `ℝ³` which shrinks the first two coordinates to the interval `(-1, 1)`. -/
def axisShrink (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[shrink (v 0), shrink (v 1), v 2]

theorem axisShrink_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    axisShrink v 0 = shrink (v 0) := rfl

theorem axisShrink_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    axisShrink v 1 = shrink (v 1) := rfl

theorem axisShrink_apply_two (v : EuclideanSpace ℝ (Fin 3)) : axisShrink v 2 = v 2 := rfl

theorem axisShrink_zero : axisShrink 0 = 0 := by
  ext i
  fin_cases i <;> simp [axisShrink, shrink_zero]

theorem axisShrink_injective : Function.Injective axisShrink := fun v w h => by
  ext i
  fin_cases i
  · exact shrink_injective (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h)
  · exact shrink_injective (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h)
  · have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    exact h2

theorem contDiff_axisShrink : ContDiff ℝ ∞ axisShrink := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  fin_cases i
  · exact contDiff_shrink.comp (hp 0)
  · exact contDiff_shrink.comp (hp 1)
  · exact hp 2

theorem axisShrink_single_zero (x : ℝ) :
    axisShrink (EuclideanSpace.single 0 x) = EuclideanSpace.single 0 (shrink x) := by
  ext i
  fin_cases i <;> simp [axisShrink, shrink_zero]

theorem axisShrink_single_one (y : ℝ) :
    axisShrink (EuclideanSpace.single 1 y) = EuclideanSpace.single 1 (shrink y) := by
  ext i
  fin_cases i <;> simp [axisShrink, shrink_zero]

/-- A coordinate of a partial derivative of a map of `ℝ³` is the derivative of that coordinate
along the corresponding line. -/
theorem fderiv_single_apply_eq_self {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f v) (j i : Fin 3) {d : ℝ}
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

theorem hasDerivAt_shrink_add (x : ℝ) :
    HasDerivAt (fun t : ℝ => shrink (x + t)) (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) 0 := by
  have h := hasDerivAt_shrink x
  rw [← add_zero x] at h
  simpa using h.comp_const_add x 0

/-- The map `axisShrink` preserves the standard orientation of `ℝ³`. -/
theorem axisShrink_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      axisShrink := by
  intro v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd : DifferentiableAt ℝ axisShrink v :=
    (contDiff_axisShrink.differentiable (by simp)).differentiableAt
  have hc : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 0 := fun c => hasDerivAt_const 0 c
  have hid : ∀ c : ℝ, HasDerivAt (fun t : ℝ => c + t) 1 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add c
  have e0 : fderiv ℝ axisShrink v (EuclideanSpace.single 0 1) =
      !₂[1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)), 0, 0] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hd 0 0 ?_
      simpa [axisShrink] using hasDerivAt_shrink_add (v 0)
    · refine fderiv_single_apply_eq_self hd 0 1 ?_
      simpa [axisShrink] using hc (shrink (v 1))
    · refine fderiv_single_apply_eq_self hd 0 2 ?_
      simpa [axisShrink] using hc (v 2)
  have e1 : fderiv ℝ axisShrink v (EuclideanSpace.single 1 1) =
      !₂[0, 1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)), 0] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hd 1 0 ?_
      simpa [axisShrink] using hc (shrink (v 0))
    · refine fderiv_single_apply_eq_self hd 1 1 ?_
      simpa [axisShrink] using hasDerivAt_shrink_add (v 1)
    · refine fderiv_single_apply_eq_self hd 1 2 ?_
      simpa [axisShrink] using hc (v 2)
  have e2 : fderiv ℝ axisShrink v (EuclideanSpace.single 2 1) = !₂[0, 0, 1] := by
    ext i
    fin_cases i
    · refine fderiv_single_apply_eq_self hd 2 0 ?_
      simpa [axisShrink] using hc (shrink (v 0))
    · refine fderiv_single_apply_eq_self hd 2 1 ?_
      simpa [axisShrink] using hc (shrink (v 1))
    · refine fderiv_single_apply_eq_self hd 2 2 ?_
      simpa [axisShrink] using hid (v 2)
  have hfun : (fun j : Fin 3 => fderiv ℝ axisShrink v (EuclideanSpace.single j (1 : ℝ))) =
      ![!₂[1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)), 0, 0],
        !₂[0, 1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)), 0], !₂[0, 0, 1]] := by
    funext j
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
  rw [hfun, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  have h0 := sqrt_one_add_sq_pos (v 0)
  have h1 := sqrt_one_add_sq_pos (v 1)
  positivity

/-! ### A crossing chart of the 3-sphere in an open half of the sphere -/

theorem cos_two_arctan_shrink_pos (x : ℝ) : 0 < Real.cos (2 * Real.arctan (shrink x)) := by
  have h := abs_lt.1 (abs_shrink_lt_one x)
  have h1 : Real.arctan (shrink x) < π / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono h.2
  have h2 : -(π / 4) < Real.arctan (shrink x) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_strictMono h.1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The crossing of the standard diagram of genus one of the 3-sphere, with a chart whose image
lies in the open half of the sphere where the first coordinate has the sign of `b`: the Clifford
chart after `Manifold3.axisShrink`. The other conclusions are those of
`Manifold3.exists_clifford_crossing_chart`. -/
theorem exists_clifford_crossing_chart_pos (a b : Circle) (ha : (a : ℂ).im = 0)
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
      (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ y * θ ∧ ψ !₂[0, y, 0] = β (a * Circle.exp θ)) ∧
      ∀ v, 0 < (b : ℂ).re * (ψ v : EuclideanSpace ℝ (Fin 4)) 0 := by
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
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ axisShrink := contMDiff_iff_contDiff.2 contDiff_axisShrink
  refine ⟨cliffordChart hσ hτ ∘ axisShrink, (contMDiff_cliffordChart hσ hτ).comp hsm,
    fun v w h => axisShrink_injective (cliffordMap_injective hσ hτ (congrArg Subtype.val h)),
    fun v => (cliffordChart_preserves hσ hτ (axisShrink v)).comp (axisShrink_preserves v)
      ((contMDiff_cliffordChart hσ hτ).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)), ?_, ?_,
    fun v => cliffordMap_mem_lower_iff hσ hτ (axisShrink v),
    fun v => cliffordMap_mem_upper_iff hσ hτ (axisShrink v),
    fun x => ⟨2 * Real.arctan (shrink x), abs_two_arctan_lt_pi _,
      mul_nonneg_of_shrink_mul_nonneg (mul_two_arctan_nonneg _), ?_⟩,
    fun y => ⟨2 * Real.arctan (shrink y), abs_two_arctan_lt_pi _,
      mul_nonneg_of_shrink_mul_nonneg (mul_two_arctan_nonneg _), ?_⟩, fun v => ?_⟩
  · refine Subtype.ext ?_
    rw [hα, hb, ha, zero_div, Function.comp_apply, axisShrink_zero]
    exact h0
  · refine Subtype.ext ?_
    rw [hβ, hb, ha, zero_div, Function.comp_apply, axisShrink_zero]
    exact h0
  · refine Subtype.ext ?_
    rw [hα, ha, circle_mul_exp_re hb, circle_mul_exp_im hb, vec_eq_single_zero,
      Function.comp_apply, axisShrink_single_zero]
    exact (cliffordMap_single_zero _ _ _).trans (by simp)
  · refine Subtype.ext ?_
    rw [hβ, hb, circle_mul_exp_re ha, circle_mul_exp_im ha, vec_eq_single_one,
      Function.comp_apply, axisShrink_single_one]
    exact (cliffordMap_single_one _ _ _).trans (by simp)
  · change 0 < (b : ℂ).re * cliffordMap (b : ℂ).re (a : ℂ).re (axisShrink v) 0
    rw [cliffordMap_apply_zero, ← mul_assoc, hσ, one_mul, axisShrink_apply_zero]
    exact mul_pos (cos_cliffordAngle_pos _) (cos_two_arctan_shrink_pos _)

/-! ### The two crossings in real projective three-space -/

/-- The solid torus `x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2` of the 3-sphere is invariant under
the antipodal map. -/
theorem neg_mem_cliffordLowerTorus {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}) :
    -x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  simpa [coe_neg_sphere] using hx

/-- The solid torus `x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2` of the 3-sphere is invariant under
the antipodal map. -/
theorem neg_mem_cliffordUpperTorus {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}) :
    -x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  simpa [coe_neg_sphere] using hx

/-- The opposite of a point of an upper circle of the Clifford torus lies on the opposite upper
circle. -/
theorem neg_cliffordUpper (b u : Circle) :
    -cliffordUpper b u = cliffordUpper (b * Circle.exp π) (u * Circle.exp π) := by
  apply Subtype.ext
  rw [coe_neg_sphere, coe_cliffordUpper, coe_cliffordUpper]
  ext i
  fin_cases i <;> simp [Circle.coe_mul, Circle.coe_exp, neg_div]

/-- The images in real projective three-space of the lower circle `u ↦ (c u, a) / √2` and of the
upper circle `u ↦ (b, d u) / √2` of the Clifford torus, for real points `a`, `b` of the circle,
cross at the image of the point `(b, a) / √2` with sign `1`, for the orientation of real
projective three-space coming from the standard orientation of the sphere. -/
theorem isHeegaardCrossing_projectiveCover (a b c d : Circle) (ha : (a : ℂ).im = 0)
    (hb : (b : ℂ).im = 0)
    (hsp : ∃ g : ℕ, IsHeegaardSplitting g
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}))
    (hα : Topology.IsEmbedding fun u : Circle => projectiveCover (cliffordLower a (c * u)))
    (hβ : Topology.IsEmbedding fun u : Circle => projectiveCover (cliffordUpper b (d * u)))
    (hrα : Set.range (fun u : Circle => projectiveCover (cliffordLower a (c * u))) ⊆
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}) ∩
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}))
    (hrβ : Set.range (fun u : Circle => projectiveCover (cliffordUpper b (d * u))) ⊆
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}) ∩
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})) :
    IsHeegaardCrossing projectiveOrientation
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun u => projectiveCover (cliffordLower a (c * u)))
      (fun u => projectiveCover (cliffordUpper b (d * u))) (c⁻¹ * b) (d⁻¹ * a) 1 := by
  obtain ⟨ψ, hsm, hinj, hor, h0a, h0b, hH₁, hH₂, hx, hy, hpos⟩ :=
    exists_clifford_crossing_chart_pos a b ha hb (α := cliffordLower a) (β := cliffordUpper b)
      (coe_cliffordLower a) (coe_cliffordUpper b)
  have hq : ContMDiff (𝓡 3) (𝓡 3) ∞ projectiveCover := contMDiff_projectiveCover.of_le (by simp)
  refine ⟨⟨inferInstance, hsp⟩, hα, hβ, hrα, hrβ, projectiveCover ∘ ψ, hq.comp hsm,
    fun v w h => hinj ?_,
    fun v => (preserves_projectiveCover (ψ v)).comp (hor v) (hq.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)), ?_, ?_,
    fun v => (projectiveCover_mem_image_iff fun x => neg_mem_cliffordLowerTorus).trans (hH₁ v),
    fun v => (projectiveCover_mem_image_iff fun x => neg_mem_cliffordUpperTorus).trans (hH₂ v),
    fun x => ?_, fun y => ?_⟩
  · rcases projectiveCover_eq_iff.1 h with h1 | h1
    · exact h1.symm
    · exfalso
      have h2 := hpos w
      rw [h1, coe_neg_sphere] at h2
      have h3 := hpos v
      simp only [PiLp.neg_apply] at h2
      linarith
  · change projectiveCover (ψ 0) = projectiveCover (cliffordLower a (c * (c⁻¹ * b)))
    rw [mul_inv_cancel_left, h0a]
  · change projectiveCover (ψ 0) = projectiveCover (cliffordUpper b (d * (d⁻¹ * a)))
    rw [mul_inv_cancel_left, h0b]
  · obtain ⟨θ, hθ, hxθ, he⟩ := hx x
    refine ⟨θ, hθ, hxθ, ?_⟩
    change projectiveCover (ψ !₂[x, 0, 0]) =
      projectiveCover (cliffordLower a (c * (c⁻¹ * b * Circle.exp θ)))
    rw [mul_assoc, mul_inv_cancel_left, he]
  · obtain ⟨θ, hθ, hyθ, he⟩ := hy y
    refine ⟨θ, hθ, by simpa using hyθ, ?_⟩
    change projectiveCover (ψ !₂[0, y, 0]) =
      projectiveCover (cliffordUpper b (d * (d⁻¹ * a * Circle.exp θ)))
    rw [mul_assoc, mul_inv_cancel_left, he]

/-- The images in real projective three-space of the lower circle `u ↦ (c u, a) / √2` and of the
upper circle `u ↦ (b, d u) / √2` of the Clifford torus, for real points `a`, `b` of the circle,
cross a second time, at the image of the point `(-b, a) / √2`, which is also the image of
`(b, -a) / √2`, again with sign `1`. -/
theorem isHeegaardCrossing_projectiveCover_exp_pi (a b c d : Circle) (ha : (a : ℂ).im = 0)
    (hb : (b : ℂ).im = 0)
    (hsp : ∃ g : ℕ, IsHeegaardSplitting g
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}))
    (hα : Topology.IsEmbedding fun u : Circle => projectiveCover (cliffordLower a (c * u)))
    (hβ : Topology.IsEmbedding fun u : Circle => projectiveCover (cliffordUpper b (d * u)))
    (hrα : Set.range (fun u : Circle => projectiveCover (cliffordLower a (c * u))) ⊆
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}) ∩
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}))
    (hrβ : Set.range (fun u : Circle => projectiveCover (cliffordUpper b (d * u))) ⊆
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}) ∩
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})) :
    IsHeegaardCrossing projectiveOrientation
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun u => projectiveCover (cliffordLower a (c * u)))
      (fun u => projectiveCover (cliffordUpper b (d * u)))
      (c⁻¹ * (b * Circle.exp π)) (d⁻¹ * (a * Circle.exp π)) 1 := by
  have hb' : ((b * Circle.exp π : Circle) : ℂ).im = 0 := by
    rw [circle_mul_exp_im hb]
    simp
  have hfun : (fun u : Circle =>
        projectiveCover (cliffordUpper (b * Circle.exp π) (d * Circle.exp π * u))) =
      fun u : Circle => projectiveCover (cliffordUpper b (d * u)) := by
    funext u
    rw [← projectiveCover_neg (cliffordUpper b (d * u)), neg_cliffordUpper]
    congr 2
    rw [mul_assoc, mul_comm (Circle.exp π) u, ← mul_assoc]
  have h := isHeegaardCrossing_projectiveCover a (b * Circle.exp π) c (d * Circle.exp π) ha hb'
    hsp hα (by rw [hfun]; exact hβ) hrα (by rw [hfun]; exact hrβ)
  rw [hfun] at h
  have ht : (d * Circle.exp π)⁻¹ * a = d⁻¹ * (a * Circle.exp π) := by
    have hpi : (Circle.exp π)⁻¹ = Circle.exp π := by
      rw [← Circle.exp_neg]
      apply Circle.ext
      simp [Circle.coe_exp]
    rw [mul_inv, hpi, mul_assoc, mul_comm (Circle.exp π) a]
  rw [ht] at h
  exact h

end Manifold3

end
