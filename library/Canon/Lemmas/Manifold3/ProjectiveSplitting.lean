/-
The Heegaard splitting of genus one of real projective three-space.
-/
import Canon.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.LensSpace.Projective
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.ProjectiveCover

/-!
# The two solid tori of real projective three-space

The Clifford torus cuts the unit sphere of `EuclideanSpace ℝ (Fin 4)` into the two solid tori
`x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2` and `x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2`, both invariant
under the antipodal map. Their images in real projective three-space are again solid tori, and
form a Heegaard splitting of genus one.

## Main definitions and results

* `Manifold3.complexSphereHomeomorph`: the unit sphere of `ℂ²` is the unit sphere of `ℝ⁴`,
  through the real and imaginary parts of the two coordinates.
* `Manifold3.isHeegaardSplitting_projectiveCover`: the Heegaard splitting of genus one of real
  projective three-space.
* `Manifold3.exists_homeomorph_projectiveCover_core`: the image of the circle `w = 0` is a core
  circle of the solid torus `‖w‖ ≤ ‖z‖`.
-/

open Metric Set Topology
open scoped Real

noncomputable section

namespace Manifold3

theorem norm_sq_fin_four (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

theorem norm_sq_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The unit sphere of `ℂ²` is the unit sphere of `ℝ⁴`: a point `(z, w)` goes to
`(re z, im z, re w, im w)`. -/
def complexSphereHomeomorph :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨!₂[((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
      ((x : EuclideanSpace ℂ (Fin 2)) 1).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).im], by
    have h := ComplexSphere.norm_sq_add x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sq_fin_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith⟩
  invFun y := ComplexSphere.mk ⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩
    ⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ (by
      have h : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      have h2 := norm_sq_fin_four (y : EuclideanSpace ℝ (Fin 4))
      rw [h, one_pow] at h2
      rw [norm_sq_complex_mk, norm_sq_complex_mk]
      linarith)
  left_inv x := ComplexSphere.ext (by simp) (by simp)
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (ComplexSphere.continuous_coord 0)
    · exact Complex.continuous_im.comp (ComplexSphere.continuous_coord 0)
    · exact Complex.continuous_re.comp (ComplexSphere.continuous_coord 1)
    · exact Complex.continuous_im.comp (ComplexSphere.continuous_coord 1)
  continuous_invFun := by
    have hc : ∀ i : Fin 4, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (y : EuclideanSpace ℝ (Fin 4)) i := fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hmk : ∀ i j : Fin 4, Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨(y : EuclideanSpace ℝ (Fin 4)) i, (y : EuclideanSpace ℝ (Fin 4)) j⟩ : ℂ) := fun i j =>
      Complex.equivRealProdCLM.symm.continuous.comp ((hc i).prodMk (hc j))
    fin_cases i
    · exact hmk 0 1
    · exact hmk 2 3

theorem coe_complexSphereHomeomorph (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) =
      !₂[((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
        ((x : EuclideanSpace ℂ (Fin 2)) 1).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).im] :=
  rfl

theorem complexSphereHomeomorph_neg (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    complexSphereHomeomorph (-x) = -complexSphereHomeomorph x := by
  apply Subtype.ext
  rw [coe_neg_sphere, coe_complexSphereHomeomorph, coe_complexSphereHomeomorph, coe_neg_sphere]
  ext i
  fin_cases i <;> simp

theorem norm_sq_coord_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 =
      (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
  rw [coe_complexSphereHomeomorph, Complex.sq_norm, Complex.normSq_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem norm_sq_coord_one (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 =
      (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
  rw [coe_complexSphereHomeomorph, Complex.sq_norm, Complex.normSq_apply]
  simp only [Matrix.cons_val]
  ring

/-- The projection of the unit sphere of `ℂ²` onto real projective three-space is a quotient
map. -/
theorem isQuotientMap_projectiveCover_comp :
    IsQuotientMap (projectiveCover ∘ complexSphereHomeomorph) :=
  isQuotientMap_projectiveCover.comp complexSphereHomeomorph.isQuotientMap

/-- The fibres of the projection of the unit sphere of `ℂ²` onto real projective three-space are
the orbits of `(z, w) ↦ (-z, -w)`, written with the primitive square root of unity
`exp (2πi / 2)`. -/
theorem projectiveCover_comp_eq_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (projectiveCover ∘ complexSphereHomeomorph) x =
      (projectiveCover ∘ complexSphereHomeomorph) y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / (2 : ℕ)) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / (2 : ℕ)) ^ (1 * k) : Circle) *
            (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [ComplexSphere.exists_zpow_iff_eq_or_eq_neg Circle.coe_exp_two_pi_div_two odd_one,
    Function.comp_apply, Function.comp_apply, projectiveCover_eq_iff,
    ← complexSphereHomeomorph_neg, complexSphereHomeomorph.injective.eq_iff,
    complexSphereHomeomorph.injective.eq_iff]

/-- The piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²`, in the coordinates of `ℝ⁴`. -/
theorem image_complexSphereHomeomorph_setOf_norm_le :
    complexSphereHomeomorph ''
      {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext y
  obtain ⟨x, rfl⟩ := complexSphereHomeomorph.surjective y
  simp only [mem_preimage, mem_ofPred_eq, Homeomorph.symm_apply_apply]
  rw [← norm_sq_coord_zero, ← norm_sq_coord_one,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- The piece `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²`, in the coordinates of `ℝ⁴`. -/
theorem image_complexSphereHomeomorph_setOf_norm_ge :
    complexSphereHomeomorph ''
      {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext y
  obtain ⟨x, rfl⟩ := complexSphereHomeomorph.surjective y
  simp only [mem_preimage, mem_ofPred_eq, Homeomorph.symm_apply_apply]
  rw [← norm_sq_coord_zero, ← norm_sq_coord_one,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- The images in real projective three-space of the two solid tori of the Clifford torus of
the 3-sphere form a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting_projectiveCover :
    IsHeegaardSplitting 1
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}) := by
  have hq := isQuotientMap_projectiveCover_comp
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div 2 two_ne_zero
  have hpq : IsCoprime ((2 : ℕ) : ℤ) 1 := isCoprime_one_right
  have hfib := projectiveCover_comp_eq_iff
  obtain ⟨f, hf⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_frontier hq hζ two_ne_zero hpq
    hfib
  obtain ⟨e₂, he₂⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap_frontier hq hζ two_ne_zero
    hpq hfib
  have h : IsHeegaardSplitting 1
      (projectiveCover ∘ complexSphereHomeomorph ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
      (projectiveCover ∘ complexSphereHomeomorph ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :=
    ⟨ComplexSphere.image_union_image_eq_univ hq.surjective,
      ⟨e₁.trans f.symm, fun P => by rw [he₁ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩,
      ⟨e₂.trans f.symm, fun P => by rw [he₂ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩⟩
  rw [image_comp, image_comp, image_complexSphereHomeomorph_setOf_norm_le,
    image_complexSphereHomeomorph_setOf_norm_ge] at h
  exact h

/-- The image in real projective three-space of the circle `w = 0` of the 3-sphere is a core
circle of the solid torus formed by the image of the piece `‖w‖ ≤ ‖z‖`: some homeomorphism of
this solid torus onto `closedBall (0 : ℂ) 1 × Circle` carries it onto `{0} × Circle`. -/
theorem exists_homeomorph_projectiveCover_core :
    ∃ e : (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}) ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      projectiveCover '' {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
        Subtype.val '' (e ⁻¹' {p | (p.1 : ℂ) = 0}) := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div 2 two_ne_zero
  have hpq : IsCoprime ((2 : ℕ) : ℤ) 1 := isCoprime_one_right
  obtain ⟨e, he⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap
    isQuotientMap_projectiveCover_comp hζ two_ne_zero hpq projectiveCover_comp_eq_iff
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hset : projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} =
      projectiveCover ∘ complexSphereHomeomorph ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
    rw [image_comp, image_complexSphereHomeomorph_setOf_norm_ge]
  -- the circle `w = 0` in the coordinates of `ℂ²`
  have hcoord : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ((complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
        (complexSphereHomeomorph x : EuclideanSpace ℝ (Fin 4)) 3 = 0) ↔
      (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := fun x => by
    rw [coe_complexSphereHomeomorph, Complex.ext_iff]
    simp
  refine ⟨(Homeomorph.setCongr hset).trans e, ?_⟩
  ext P
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := complexSphereHomeomorph.surjective y
    have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := (hcoord x).1 hy
    have hle : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      rw [hx1, norm_zero]
      exact norm_nonneg _
    have h := he x hle
    rw [hx1, norm_zero, mul_zero, norm_eq_zero] at h
    exact ⟨⟨projectiveCover (complexSphereHomeomorph x),
      hset ▸ mem_image_of_mem (projectiveCover ∘ complexSphereHomeomorph) hle⟩, h, rfl⟩
  · rintro ⟨⟨P, hP⟩, hP0, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hset ▸ hP
    have h := he x hx
    have hP' : ((e ⟨(projectiveCover ∘ complexSphereHomeomorph) x,
        mem_image_of_mem _ hx⟩).1 : ℂ) = 0 := hP0
    rw [hP', norm_zero] at h
    have h3 : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 0 := by
      rcases mul_eq_zero.mp h.symm with h4 | h4
      · exact absurd h4 h2
      · exact h4
    exact ⟨complexSphereHomeomorph x, (hcoord x).2 (norm_eq_zero.mp h3), rfl⟩

end Manifold3
