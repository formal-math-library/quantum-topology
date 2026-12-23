import Canon.Lemmas.SingularHomology.SphereSquare
import Canon.Lemmas.SingularHomology.CirclePower

/-!
# The squaring map of the circle on the first homology

The unit circle of the Euclidean plane is the circle of the complex numbers of norm one, by
`(x, y) ↦ x + i y`, and this identification carries the squaring map `SphereSquare.squareMap 0`
to the map `u ↦ u ^ 2`.  So the squaring map of the circle acts on the first singular homology
with coefficients in a free module of rank one as the multiplication by `2`.

## Main definitions and results

* `SphereSquare.circleHomeomorph`: the homeomorphism of the unit circle of the plane with
  `Circle`.
* `SphereSquare.circleHomeomorph_squareMap`: it carries the squaring map to `u ↦ u ^ 2`.
* `SphereSquare.singularHomology_map_squareMap_zero`: the squaring map of the circle induces
  `2 • 𝟙` on `H₁`.
-/

open Metric CategoryTheory AlgebraicTopology

namespace SphereSquare

/-- The homeomorphism of the unit circle of the Euclidean plane with the circle of the complex
numbers of norm one, `(x, y) ↦ x + i y`. -/
noncomputable def circleHomeomorph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle where
  toFun p := ⟨Complex.orthonormalBasisOneI.repr.symm p.1, mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 p.2)⟩
  invFun u := ⟨Complex.orthonormalBasisOneI.repr (u : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe u)⟩
  left_inv p := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  right_inv u := Circle.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  continuous_toFun := Continuous.subtype_mk
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val) _

/-- As a complex number, the image under `circleHomeomorph` of a point `p` of the unit circle of the
Euclidean plane is the number whose coordinates in the basis `1, i` are those of `p`. -/
theorem coe_circleHomeomorph (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (circleHomeomorph p : ℂ) = Complex.orthonormalBasisOneI.repr.symm p.1 :=
  rfl

/-- The identification of the unit circle of the plane with `Circle` carries the squaring map to
the map `u ↦ u ^ 2`. -/
theorem circleHomeomorph_squareMap (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleHomeomorph (squareMap 0 p) = circleHomeomorph p ^ (2 : ℤ) := by
  refine Circle.ext ?_
  have hz : Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 (sq 0 (WithLp.ofLp p.1))) =
      Complex.orthonormalBasisOneI.repr.symm p.1 ^ 2 := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
    change ((p.1 0 ^ 2 - p.1 1 ^ 2 : ℝ) : ℂ) + ((2 * p.1 0 * p.1 1 : ℝ) : ℂ) * Complex.I =
      ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I) ^ 2
    push_cast
    linear_combination (-(p.1 1 : ℂ) ^ 2) * Complex.I_sq
  have hn : ‖WithLp.toLp 2 (sq 0 (WithLp.ofLp p.1))‖ = 1 := by
    rw [← LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm, hz, norm_pow,
      LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [Circle.coe_zpow, coe_circleHomeomorph, coe_circleHomeomorph, coe_squareMap, hn, inv_one,
    one_smul, hz]
  rfl

/-- The squaring map of the circle acts on the first singular homology with coefficients in a free
module of rank one as the multiplication by `2`. -/
theorem singularHomology_map_squareMap_zero {R : Type} [CommRing R] {A : ModuleCat.{0} R}
    (φ : A ≃ₗ[R] R) :
    ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj A).map
      (TopCat.ofHom (squareMap 0)) = (2 : ℤ) • 𝟙 _ := by
  have hfac : TopCat.ofHom (squareMap 0) =
      TopCat.ofHom (circleHomeomorph : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)) ≫
        TopCat.ofHom (⟨fun u : Circle => u ^ (2 : ℤ), continuous_zpow 2⟩ : C(Circle, Circle)) ≫
          TopCat.ofHom
            (circleHomeomorph.symm : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TopCat.hom_ext (ContinuousMap.ext fun p =>
      ((circleHomeomorph.symm_apply_eq).2 (circleHomeomorph_squareMap p).symm).symm)
  have hpow : ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj A).map
      (TopCat.ofHom (⟨fun u : Circle => u ^ (2 : ℤ), continuous_zpow 2⟩ : C(Circle, Circle))) =
        (2 : ℤ) • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun a =>
      Hurewicz.circle_zpow_map φ 2 a)
  have hid : TopCat.ofHom
      (circleHomeomorph : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)) ≫
        TopCat.ofHom
          (circleHomeomorph.symm : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 𝟙 _ :=
    TopCat.hom_ext (ContinuousMap.ext fun p => circleHomeomorph.symm_apply_apply p)
  rw [hfac, Functor.map_comp, Functor.map_comp, hpow, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, ← Functor.map_comp, hid,
    CategoryTheory.Functor.map_id]

end SphereSquare
