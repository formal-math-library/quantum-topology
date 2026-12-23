/-
The solid torus as the exterior of the unknot.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.Published5.SolidTorusLevels.Heights
import Canon.Published5.UnknotExterior

/-!
# The solid torus as the exterior of the unknot

The unknot is the great circle of the 3-sphere where the second complex coordinate vanishes.  The
points on the rays through `(z, v)`, for `z` on the unit circle, form a tubular neighbourhood, and
its exterior is homeomorphic to the solid torus.

## Main definitions and results

* `Published5.SolidTorusLevels.unknotTube`: the tubular neighbourhood.
* `Published5.SolidTorusLevels.isOpenEmbedding_unknotTube`: it is an open embedding.
* `Published5.SolidTorusLevels.solidTorusHomeomorph`: the homeomorphism of the solid torus with the
  exterior.
-/

open Metric Set Topology

noncomputable section

namespace Published5.SolidTorusLevels

open TorusKnotLevels (Sphere direction)

/-- The point of the 3-sphere on the ray from the origin through the point `(z, v)` of `ℂ²`. -/
def unknotTube (p : Circle × ℂ) : Sphere :=
  ⟨(√(1 + ‖p.2‖ ^ 2))⁻¹ • !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, p.2.re, p.2.im], by
    have h : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_add,
      zCoord_smul_vec, wCoord_smul_vec, norm_mul, norm_mul, Circle.norm_coe, mul_pow, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]
    field_simp⟩

theorem zCoord_unknotTube (p : Circle × ℂ) :
    zCoord (unknotTube p) = ((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * (p.1 : ℂ) :=
  zCoord_smul_vec _ _ _

theorem wCoord_unknotTube (p : Circle × ℂ) :
    wCoord (unknotTube p) = ((√(1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * p.2 :=
  wCoord_smul_vec _ _ _

theorem sqrt_pos (v : ℂ) : 0 < (√(1 + ‖v‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem continuous_unknotTube : Continuous unknotTube := by
  have h : ∀ p : Circle × ℂ, √(1 + ‖p.2‖ ^ 2) ≠ 0 := fun p => (inv_pos.1 (sqrt_pos p.2)).ne'
  exact ((Continuous.inv₀ (by fun_prop) h).smul (by fun_prop)).subtype_mk _

theorem norm_zCoord_unknotTube (p : Circle × ℂ) :
    ‖zCoord (unknotTube p)‖ = (√(1 + ‖p.2‖ ^ 2))⁻¹ := by
  rw [zCoord_unknotTube, TorusKnotLevels.norm_mul_circle (sqrt_pos _).le]

theorem continuous_zCoord : Continuous fun x : Sphere => zCoord x := by
  unfold zCoord
  fun_prop

theorem continuous_wCoord : Continuous fun x : Sphere => wCoord x := by
  unfold wCoord
  fun_prop

/-- The tubular neighbourhood consists of the points whose first complex coordinate is not zero. -/
def unknotTubeHomeomorph : Circle × ℂ ≃ₜ {x : Sphere | zCoord x ≠ 0} where
  toFun p := ⟨unknotTube p, norm_ne_zero_iff.1 (by
    rw [norm_zCoord_unknotTube]
    exact (sqrt_pos _).ne')⟩
  invFun x := (direction (zCoord x.1), wCoord x.1 / ‖zCoord x.1‖)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · show direction (zCoord (unknotTube p)) = p.1
      rw [zCoord_unknotTube, TorusKnotLevels.direction_mul_circle (sqrt_pos _)]
    · show wCoord (unknotTube p) / (‖zCoord (unknotTube p)‖ : ℂ) = p.2
      rw [norm_zCoord_unknotTube, wCoord_unknotTube, mul_div_cancel_left₀ _
        (Complex.ofReal_ne_zero.2 (sqrt_pos _).ne')]
  right_inv x := by
    have h1 := norm_sq_add_norm_sq x.1
    have h2 : 0 < ‖zCoord x.1‖ := norm_pos_iff.2 x.2
    have h3 : √(1 + ‖wCoord x.1 / (‖zCoord x.1‖ : ℂ)‖ ^ 2) = ‖zCoord x.1‖⁻¹ := by
      rw [norm_div, Complex.norm_real, norm_norm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
        (by positivity)]
      field_simp
      linarith
    refine Subtype.ext (ext_coords ?_ ?_)
    · rw [zCoord_unknotTube, h3, inv_inv, TorusKnotLevels.norm_mul_direction]
    · rw [wCoord_unknotTube, h3, inv_inv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h2.ne')]
  continuous_toFun := continuous_unknotTube.subtype_mk _
  continuous_invFun := by
    have h1 := continuous_zCoord.comp (continuous_subtype_val (p := fun x : Sphere => zCoord x ≠ 0))
    have h2 := continuous_wCoord.comp (continuous_subtype_val (p := fun x : Sphere => zCoord x ≠ 0))
    exact (TorusKnotLevels.continuousOn_direction.comp_continuous h1 fun x => x.2).prodMk
      (h2.div (Complex.continuous_ofReal.comp h1.norm) fun x =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))

theorem isOpenEmbedding_unknotTube : IsOpenEmbedding unknotTube :=
  (isOpen_ne_fun continuous_zCoord continuous_const).isOpenEmbedding_subtypeVal.comp
    unknotTubeHomeomorph.isOpenEmbedding

/-- The exterior of this neighbourhood is the exterior of the unknot. -/
theorem neighbourhoodExterior_unknotTube :
    Knot.neighbourhoodExterior unknotTube = unknotExterior := by
  ext x
  refine not_congr ⟨?_, fun hx => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 := norm_sq_add_norm_sq (unknotTube p)
    have h2 : ‖wCoord (unknotTube p)‖ = ‖zCoord (unknotTube p)‖ * ‖p.2‖ := by
      rw [norm_zCoord_unknotTube, wCoord_unknotTube, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sqrt_pos _).le]
    have h3 : ‖p.2‖ < 1 := hp
    have h4 : 0 < ‖zCoord (unknotTube p)‖ := by
      rw [norm_zCoord_unknotTube]
      exact sqrt_pos _
    show ‖wCoord (unknotTube p)‖ ^ 2 < 1 / 2
    have h5 : ‖p.2‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.2]
    rw [h2] at h1 ⊢
    nlinarith [pow_pos h4 2]
  · have h1 := norm_sq_add_norm_sq x
    have h2 : ‖wCoord x‖ ^ 2 < 1 / 2 := hx
    have h3 : ‖wCoord x‖ < ‖zCoord x‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      linarith
    have h4 : 0 < ‖zCoord x‖ := (norm_nonneg _).trans_lt h3
    refine ⟨unknotTubeHomeomorph.symm ⟨x, norm_pos_iff.1 h4⟩, ?_,
      congrArg Subtype.val (unknotTubeHomeomorph.apply_symm_apply ⟨x, norm_pos_iff.1 h4⟩)⟩
    show ‖wCoord x / (‖zCoord x‖ : ℂ)‖ < 1
    rwa [norm_div, Complex.norm_real, norm_norm, div_lt_one h4]

/-- The solid torus is the exterior of the unknot. -/
def solidTorusHomeomorph : SolidTorus ≃ₜ Knot.neighbourhoodExterior unknotTube :=
  unknotExteriorHomeomorph.symm.trans (.setCongr neighbourhoodExterior_unknotTube.symm)

/-- The boundary torus in the coordinates of the neighbourhood. -/
theorem solidTorusHomeomorph_boundaryTorus (p : Circle × Circle) :
    (solidTorusHomeomorph (boundaryTorus p) : Sphere) = unknotTube (p.1, p.2) := by
  show rayPoint (p.1 : ℂ) p.2 = unknotTube (p.1, p.2)
  refine ext_coords ?_ ?_
  · rw [zCoord_rayPoint, zCoord_unknotTube, Circle.norm_coe, Circle.norm_coe]
  · rw [wCoord_rayPoint, wCoord_unknotTube, Circle.norm_coe, Circle.norm_coe]

end Published5.SolidTorusLevels
