/-
The two closed hemispheres of the unit sphere of three-space, parametrised by the closed unit disc.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Circle

/-!
# Hemispheres of the two-sphere

The unit sphere of `EuclideanSpace ℝ (Fin 3)` is the union of its upper and lower closed
hemispheres, each a copy of the closed unit disc of `ℂ` under
`z ↦ (re z, im z, ± √(1 - |z|²))`. The two copies meet exactly along the equator, the image of the
unit circle, where the two parametrisations agree. So the sphere is the double of the disc.

## Main statements

* `Complex.hemisphere ε`: the parametrisation, for a sign `ε : ℤˣ`.
* `Complex.hemisphere_eq_iff`: `hemisphere ε z = hemisphere ε' z'` exactly when `z = z'` and either
  `ε = ε'` or `z` lies on the unit circle.
* `Complex.exists_hemisphere_eq`: every point of the sphere lies on a hemisphere.
* `Complex.isClosedEmbedding_hemisphere`: each parametrisation is a closed embedding.
* `Complex.hemisphereProd ε`: the product of `hemisphere ε` with the identity of the circle, which
  maps the solid torus `D² × S¹` onto a closed half of `S² × S¹`; the two halves cover `S² × S¹`
  and meet in the image of the boundary torus (`Complex.range_hemisphereProd_union`,
  `Complex.range_hemisphereProd_inter`).
-/

open Metric Set

namespace Complex

/-- The point `(re z, im z, ε √(1 - |z|²))` lies on the unit sphere when `|z| ≤ 1` and
`ε = ± 1`. -/
theorem hemisphere_mem_sphere (ε : ℤˣ) (z : closedBall (0 : ℂ) 1) :
    !₂[(z : ℂ).re, (z : ℂ).im, ((ε : ℤ) : ℝ) * √(1 - ‖(z : ℂ)‖ ^ 2)] ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have hε : ((ε : ℤ) : ℝ) ^ 2 = 1 := by
    have h2 : ((ε : ℤ)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, Int.units_sq ε]; rfl
    exact_mod_cast h2
  rw [mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h3 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp
  rw [mul_pow, hε, Real.sq_sqrt h1]
  linarith

/-- The closed hemisphere of the unit sphere of three-space over the closed unit disc:
`z ↦ (re z, im z, ε √(1 - |z|²))`, the upper one for `ε = 1` and the lower one for `ε = -1`. -/
noncomputable def hemisphere (ε : ℤˣ) (z : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, ((ε : ℤ) : ℝ) * √(1 - ‖(z : ℂ)‖ ^ 2)], hemisphere_mem_sphere ε z⟩

/-- The first coordinate of a point of a hemisphere is the real part of its parameter. -/
theorem hemisphere_apply_zero (ε : ℤˣ) (z : closedBall (0 : ℂ) 1) :
    (hemisphere ε z : EuclideanSpace ℝ (Fin 3)) 0 = (z : ℂ).re := rfl

/-- The second coordinate of a point of a hemisphere is the imaginary part of its parameter. -/
theorem hemisphere_apply_one (ε : ℤˣ) (z : closedBall (0 : ℂ) 1) :
    (hemisphere ε z : EuclideanSpace ℝ (Fin 3)) 1 = (z : ℂ).im := rfl

/-- The third coordinate of a point of a hemisphere is the height `ε √(1 - |z|²)`. -/
theorem hemisphere_apply_two (ε : ℤˣ) (z : closedBall (0 : ℂ) 1) :
    (hemisphere ε z : EuclideanSpace ℝ (Fin 3)) 2 = ((ε : ℤ) : ℝ) * √(1 - ‖(z : ℂ)‖ ^ 2) := rfl

/-- The hemisphere parametrisations are continuous. -/
theorem continuous_hemisphere (ε : ℤˣ) : Continuous (hemisphere ε) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    fun_prop

/-- Two points of the hemispheres coincide exactly when they have the same parameter and either
lie on the same hemisphere or on the equator, the image of the unit circle. -/
theorem hemisphere_eq_iff {ε ε' : ℤˣ} {z z' : closedBall (0 : ℂ) 1} :
    hemisphere ε z = hemisphere ε' z' ↔ z = z' ∧ (ε = ε' ∨ ‖(z : ℂ)‖ = 1) := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  constructor
  · intro h
    have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 0) h
    have h1' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 1) h
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
    simp only [hemisphere_apply_zero, hemisphere_apply_one, hemisphere_apply_two] at h0 h1' h2
    have hzz : z = z' := Subtype.ext (Complex.ext h0 h1')
    subst hzz
    refine ⟨rfl, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · exact Or.inl rfl
    · right
      simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg] at h2
      have h3 : √(1 - ‖(z : ℂ)‖ ^ 2) = 0 := by linarith
      rw [Real.sqrt_eq_zero h1] at h3
      nlinarith [norm_nonneg (z : ℂ)]
    · right
      simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg] at h2
      have h3 : √(1 - ‖(z : ℂ)‖ ^ 2) = 0 := by linarith
      rw [Real.sqrt_eq_zero h1] at h3
      nlinarith [norm_nonneg (z : ℂ)]
    · exact Or.inl rfl
  · rintro ⟨rfl, h | h⟩
    · rw [h]
    · apply Subtype.ext
      simp only [hemisphere, h]
      simp

/-- Each hemisphere parametrisation is injective. -/
theorem hemisphere_injective (ε : ℤˣ) : Function.Injective (hemisphere ε) :=
  fun _ _ h => (hemisphere_eq_iff.mp h).1

/-- Each hemisphere parametrisation is a closed embedding of the disc into the sphere. -/
theorem isClosedEmbedding_hemisphere (ε : ℤˣ) : Topology.IsClosedEmbedding (hemisphere ε) :=
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  (continuous_hemisphere ε).isClosedEmbedding (hemisphere_injective ε)

/-- Every point of the unit sphere of three-space lies on the upper or on the lower closed
hemisphere. -/
theorem exists_hemisphere_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (ε : ℤˣ) (z : closedBall (0 : ℂ) 1), hemisphere ε z = x := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  set a := (x : EuclideanSpace ℝ (Fin 3)) 0 with ha
  set b := (x : EuclideanSpace ℝ (Fin 3)) 1 with hb
  set c := (x : EuclideanSpace ℝ (Fin 3)) 2 with hc
  have hn : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hmem : (⟨a, b⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    have : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ≤ 1 := by rw [hn]; nlinarith [sq_nonneg c]
    nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]
  have hs : √(1 - ‖(⟨a, b⟩ : ℂ)‖ ^ 2) = |c| := by
    rw [hn, show 1 - (a ^ 2 + b ^ 2) = c ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 c with h | h
  · refine ⟨1, ⟨_, hmem⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · change ((1 : ℤˣ) : ℤ) * √(1 - ‖(⟨a, b⟩ : ℂ)‖ ^ 2) = c
      rw [hs, abs_of_nonneg h]; simp
  · refine ⟨-1, ⟨_, hmem⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (((-1 : ℤˣ) : ℤ) : ℝ) * √(1 - ‖(⟨a, b⟩ : ℂ)‖ ^ 2) = c
      rw [hs, abs_of_nonpos h]; simp

/-- The product of a hemisphere parametrisation with the identity of the circle: it maps the
solid torus `D² × S¹` onto the closed half of `S² × S¹` lying over a hemisphere. -/
noncomputable def hemisphereProd (ε : ℤˣ) (x : closedBall (0 : ℂ) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (hemisphere ε x.1, x.2)

/-- Two points of the halves of `S² × S¹` coincide exactly when they have the same parameter and
either lie on the same half or on the image of the boundary torus. -/
theorem hemisphereProd_eq_iff {ε ε' : ℤˣ} {x y : closedBall (0 : ℂ) 1 × Circle} :
    hemisphereProd ε x = hemisphereProd ε' y ↔ x = y ∧ (ε = ε' ∨ ‖(x.1 : ℂ)‖ = 1) := by
  simp only [hemisphereProd, Prod.ext_iff, hemisphere_eq_iff]
  tauto

/-- Each half of `S² × S¹` is the image of the solid torus under a closed embedding. -/
theorem isClosedEmbedding_hemisphereProd (ε : ℤˣ) :
    Topology.IsClosedEmbedding (hemisphereProd ε) :=
  (isClosedEmbedding_hemisphere ε).prodMap Topology.IsClosedEmbedding.id

/-- The two halves cover `S² × S¹`. -/
theorem range_hemisphereProd_union :
    range (hemisphereProd 1) ∪ range (hemisphereProd (-1)) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨ε, z, hz⟩ := exists_hemisphere_eq p.1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl ⟨(z, p.2), Prod.ext hz rfl⟩
  · exact Or.inr ⟨(z, p.2), Prod.ext hz rfl⟩

/-- The two halves of `S² × S¹` meet exactly in the image of the boundary torus `∂D² × S¹`, under
either parametrisation. -/
theorem range_hemisphereProd_inter (ε : ℤˣ) :
    range (hemisphereProd 1) ∩ range (hemisphereProd (-1)) =
      hemisphereProd ε '' {x | ‖(x.1 : ℂ)‖ = 1} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨rfl, h | h⟩ := hemisphereProd_eq_iff.mp hy
    · exact absurd h (by decide)
    · exact ⟨y, h, hemisphereProd_eq_iff.mpr ⟨rfl, Or.inr h⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hemisphereProd_eq_iff.mpr ⟨rfl, Or.inr hx⟩⟩,
      ⟨x, hemisphereProd_eq_iff.mpr ⟨rfl, Or.inr hx⟩⟩⟩

end Complex
