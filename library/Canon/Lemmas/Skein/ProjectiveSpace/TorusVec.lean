/-
Unit vectors of four-space and the points of real projective three-space on them.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Lemmas.Skein.ProjectiveSpace.Point

/-!
# Points of projective space on unit vectors

The vectors `Skein.RP3.torusVec θ a b = (cos θ · a, sin θ · b)` of `ℝ⁴ = ℂ²` are unit vectors.
For unit vectors the point `Skein.RP3.point v` of projective space is the class of `v` itself.

## Main results

* `Skein.RP3.coe_unitize_of_norm_eq_one`: a unit vector is the unit vector on its ray.
* `Skein.RP3.point_eq_point_iff_of_norm_eq_one`: two unit vectors give the same point exactly
  when they are equal or opposite.
* `Skein.RP3.norm_torusVec`, `Skein.RP3.torusVec_neg`, `Skein.RP3.torusVec_exp`: the vectors
  `(cos θ · a, sin θ · b)`.
* `Skein.RP3.injective_mfderiv_point_comp`: a smooth map into `ℝ⁴` with values unit vectors
  gives a map into projective space whose differential is injective wherever that of the map
  into `ℝ⁴` is.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- A unit vector is not zero. -/
theorem ne_zero_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) : v ≠ 0 := by
  rintro rfl
  simp at hv

/-- A unit vector is the unit vector on its ray. -/
theorem coe_unitize_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    (unitize v : EuclideanSpace ℝ (Fin 4)) = v := by
  rw [coe_unitize (ne_zero_of_norm_eq_one hv), hv, inv_one, one_smul]

/-- Two unit vectors give the same point of projective space exactly when they are equal or
opposite. -/
theorem point_eq_point_iff_of_norm_eq_one {v v' : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) : point v = point v' ↔ v' = v ∨ v' = -v := by
  have h1 := point_coe ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  have h2 := point_coe ⟨v', mem_sphere_zero_iff_norm.2 hv'⟩
  simp only at h1 h2
  rw [h1, h2, Manifold3.projectiveCover_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- The vector `(cos θ · a, sin θ · b)` is a unit vector. -/
theorem norm_torusVec (θ : ℝ) (a b : Circle) : ‖torusVec θ a b‖ = 1 := by
  have ha : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (a : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hb : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (b : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four]
  simp only [torusVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination Real.cos θ ^ 2 * ha + Real.sin θ ^ 2 * hb + Real.sin_sq_add_cos_sq θ

/-- Changing the signs of the two points of the circle changes the sign of the vector. -/
theorem torusVec_neg (θ : ℝ) (a b : Circle) : torusVec θ (-a) (-b) = -torusVec θ a b := by
  ext i
  fin_cases i <;> simp [torusVec]

/-- The vector `(cos θ · e^{ix}, sin θ · e^{iy})` in coordinates. -/
theorem torusVec_exp (θ x y : ℝ) :
    torusVec θ (Circle.exp x) (Circle.exp y) =
      !₂[Real.cos θ * Real.cos x, Real.cos θ * Real.sin x, Real.sin θ * Real.cos y,
        Real.sin θ * Real.sin y] := by
  simp [torusVec, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth map into `ℝ⁴` whose values are unit vectors gives a map into projective space whose
differential is injective wherever that of the map into `ℝ⁴` is. -/
theorem injective_mfderiv_point_comp {g : M → EuclideanSpace ℝ (Fin 4)}
    (hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ g) (hn : ∀ p, ‖g p‖ = 1) {p : M}
    (hinj : Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g p)) :
    Injective (mfderiv I (𝓡 3) (fun p => point (g p)) p) := by
  set G : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => ⟨g p, mem_sphere_zero_iff_norm.2 (hn p)⟩ with hG
  have h1 : ContMDiff I (𝓡 3) ∞ G := ContMDiff.codRestrict_sphere hg _
  have h2 : (fun p => point (g p)) = Manifold3.projectiveCover ∘ G := by
    funext p
    exact point_coe (G p)
  have hGd : MDifferentiableAt I (𝓡 3) G p := h1.mdifferentiableAt (by simp)
  have hπ := isLocalDiffeomorph_projectiveCover (G p)
  have hπd : MDifferentiableAt (𝓡 3) (𝓡 3) Manifold3.projectiveCover (G p) :=
    hπ.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  -- the differential of the map into the sphere is injective
  have h3 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g p =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (G p)).comp (mfderiv I (𝓡 3) G p) :=
    mfderiv_comp p hval hGd
  have hGinj : Injective (mfderiv I (𝓡 3) G p) := by
    intro v w hvw
    apply hinj
    rw [h3]
    show (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (G p))
        (mfderiv I (𝓡 3) G p v) = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (G p))
        (mfderiv I (𝓡 3) G p w)
    rw [hvw]
  -- the projection is a local diffeomorphism
  have hπinj : Injective (mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (G p)) :=
    (hπ.mfderivToContinuousLinearEquiv (by simp)).injective
  have h4 : mfderiv I (𝓡 3) (Manifold3.projectiveCover ∘ G) p =
      (mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (G p)).comp (mfderiv I (𝓡 3) G p) :=
    mfderiv_comp p hπd hGd
  rw [h2, h4]
  exact hπinj.comp hGinj

end Skein.RP3
