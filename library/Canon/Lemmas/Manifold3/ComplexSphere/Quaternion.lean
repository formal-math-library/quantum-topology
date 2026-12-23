import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Topology.HomotopicPointwise
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The unit sphere of `ℂ²` as the group of unit quaternions

The map `(z, w) ↦ z + w j` identifies the unit sphere of `ℂ²` with the topological group of unit
quaternions.  The rotation `(z, w) ↦ (z, η w)` is then an automorphism of the group, and a
rotation `(z, w) ↦ (a z, b w)` commutes with the multiplication from the right up to the
automorphism of `η = b / a`: the quotient `x⁻¹ y` of two points turns into its image under that
automorphism when both points are rotated.

## Main definitions

* `Manifold3.ComplexSphere.toQuaternion`: the homeomorphism `(z, w) ↦ z + w j`.
* `Manifold3.ComplexSphere.twist η`: the automorphism of the group of unit quaternions that
  corresponds to `(z, w) ↦ (z, η w)`.

## Main results

* `Manifold3.ComplexSphere.toQuaternion_rot_mul_twist`,
  `Manifold3.ComplexSphere.inv_toQuaternion_rot_mul`: the behaviour of rotations.
* `Manifold3.ComplexSphere.rot_homotopic_id`: the rotations are homotopic to the identity.
-/

open Metric
open scoped Quaternion

namespace Manifold3.ComplexSphere

/-- The map `(z, w) ↦ z + w j` from `ℂ²` to the quaternions. -/
def quaternionOfPair (x : EuclideanSpace ℂ (Fin 2)) : ℍ[ℝ] :=
  ⟨(x 0).re, (x 0).im, (x 1).re, (x 1).im⟩

/-- The map `(z, w) ↦ z + w j` preserves the norm. -/
theorem norm_quaternionOfPair (x : EuclideanSpace ℂ (Fin 2)) : ‖quaternionOfPair x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq ‖quaternionOfPair x‖,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [quaternionOfPair]
  ring

/-- The inverse `z + w j ↦ (z, w)` of `quaternionOfPair`. -/
def pairOfQuaternion (g : ℍ[ℝ]) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![⟨g.re, g.imI⟩, ⟨g.imJ, g.imK⟩]

/-- The two maps between `ℂ²` and the quaternions are inverse to each other. -/
theorem quaternionOfPair_pairOfQuaternion (g : ℍ[ℝ]) :
    quaternionOfPair (pairOfQuaternion g) = g :=
  rfl

/-- The identification of the unit sphere of `ℂ²` with the unit quaternions,
`(z, w) ↦ z + w j`. -/
noncomputable def toQuaternion :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : ℍ[ℝ]) 1 where
  toFun x := ⟨quaternionOfPair x, by
    rw [mem_sphere_zero_iff_norm, norm_quaternionOfPair, mem_sphere_zero_iff_norm.1 x.2]⟩
  invFun g := ⟨pairOfQuaternion g, by
    rw [mem_sphere_zero_iff_norm, ← norm_quaternionOfPair, quaternionOfPair_pairOfQuaternion,
      mem_sphere_zero_iff_norm.1 g.2]⟩
  left_inv x := ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
  right_inv g := Subtype.ext rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i : Fin 2, Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        (x : EuclideanSpace ℂ (Fin 2)) i := fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_subtype_val
    have h := Quaternion.linearIsometryEquivTuple.symm.continuous.comp
      ((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp
        (continuous_pi (f := fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
          ![((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
            ((x : EuclideanSpace ℂ (Fin 2)) 1).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).im])
          fun i => by
            fin_cases i
            exacts [Complex.continuous_re.comp (hc 0), Complex.continuous_im.comp (hc 0),
              Complex.continuous_re.comp (hc 1), Complex.continuous_im.comp (hc 1)]))
    exact h
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Quaternion.continuous_re.comp continuous_subtype_val).prodMk
          (Quaternion.continuous_imI.comp continuous_subtype_val))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Quaternion.continuous_imJ.comp continuous_subtype_val).prodMk
          (Quaternion.continuous_imK.comp continuous_subtype_val))

/-- The unit quaternions are path-connected. -/
theorem pathConnectedSpace_unitQuaternion : PathConnectedSpace (sphere (0 : ℍ[ℝ]) 1) := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
  norm_num

/-- The product of quaternions in complex coordinates:
`(z + w j) (c + d j) = (z c - w (conj d)) + (z d + w (conj c)) j`. -/
theorem quaternionOfPair_mul (x y : EuclideanSpace ℂ (Fin 2)) :
    quaternionOfPair x * quaternionOfPair y =
      quaternionOfPair (WithLp.toLp 2
        ![x 0 * y 0 - x 1 * (starRingEnd ℂ) (y 1), x 0 * y 1 + x 1 * (starRingEnd ℂ) (y 0)]) := by
  ext
  · rw [Quaternion.re_mul]; simp [quaternionOfPair]; ring
  · rw [Quaternion.imI_mul]; simp [quaternionOfPair]; ring
  · rw [Quaternion.imJ_mul]; simp [quaternionOfPair]; ring
  · rw [Quaternion.imK_mul]; simp [quaternionOfPair]; ring

/-- The product of two points of the sphere in coordinates. -/
theorem toQuaternion_symm_mul (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (toQuaternion.symm (toQuaternion x * toQuaternion y) : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2
        ![(x : EuclideanSpace ℂ (Fin 2)) 0 * (y : EuclideanSpace ℂ (Fin 2)) 0 -
            (x : EuclideanSpace ℂ (Fin 2)) 1 *
              (starRingEnd ℂ) ((y : EuclideanSpace ℂ (Fin 2)) 1),
          (x : EuclideanSpace ℂ (Fin 2)) 0 * (y : EuclideanSpace ℂ (Fin 2)) 1 +
            (x : EuclideanSpace ℂ (Fin 2)) 1 *
              (starRingEnd ℂ) ((y : EuclideanSpace ℂ (Fin 2)) 0)] := by
  change pairOfQuaternion (quaternionOfPair (x : EuclideanSpace ℂ (Fin 2)) *
    quaternionOfPair (y : EuclideanSpace ℂ (Fin 2))) = _
  rw [quaternionOfPair_mul]
  ext i
  fin_cases i <;> rfl

/-- Rotations commute with the multiplication from the right up to the rotation `(1, b / a)`:
`(a z, b w) (c, (b / a) d) = (a u, b v)` when `(z, w) (c, d) = (u, v)`. -/
theorem toQuaternion_rot_mul (a b : Circle) (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    toQuaternion (rot a b x) * toQuaternion (rot 1 (b / a) y) =
      toQuaternion (rot a b (toQuaternion.symm (toQuaternion x * toQuaternion y))) := by
  rw [← toQuaternion.symm.injective.eq_iff, toQuaternion.symm_apply_apply]
  have ha : (a : ℂ) * (starRingEnd ℂ) a = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; rfl
  have hb : (b : ℂ) * (starRingEnd ℂ) b = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; rfl
  have hd : ((b / a : Circle) : ℂ) = b * (starRingEnd ℂ) a := by
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  apply ext <;>
    simp only [toQuaternion_symm_mul, rot_zero, rot_one, hd, Circle.coe_one, one_mul, map_mul,
      Complex.conj_conj, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination
      (-(a : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1 *
        (starRingEnd ℂ) ((y : EuclideanSpace ℂ (Fin 2)) 1)) * hb
  · linear_combination
      ((b : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0 * (y : EuclideanSpace ℂ (Fin 2)) 1) * ha

/-- The automorphism of the group of unit quaternions that corresponds to the rotation
`(z, w) ↦ (z, η w)` of the unit sphere of `ℂ²`. -/
noncomputable def twist (η : Circle) : sphere (0 : ℍ[ℝ]) 1 →* sphere (0 : ℍ[ℝ]) 1 :=
  MonoidHom.mk' (fun g => toQuaternion (rot 1 η (toQuaternion.symm g))) fun g h => by
    have h' := toQuaternion_rot_mul 1 η (toQuaternion.symm g) (toQuaternion.symm h)
    rw [div_one, toQuaternion.apply_symm_apply, toQuaternion.apply_symm_apply] at h'
    exact h'.symm

/-- The automorphism `twist η` in coordinates. -/
theorem twist_toQuaternion (η : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    twist η (toQuaternion x) = toQuaternion (rot 1 η x) :=
  congrArg (fun y => toQuaternion (rot 1 η y)) (toQuaternion.symm_apply_apply x)

/-- The automorphism `twist η` is continuous. -/
theorem continuous_twist (η : Circle) : Continuous (twist η) :=
  toQuaternion.continuous.comp ((rot 1 η).continuous.comp toQuaternion.symm.continuous)

/-- The automorphism of the product of two parameters is the composite of the two
automorphisms. -/
theorem twist_mul (η η' : Circle) (g : sphere (0 : ℍ[ℝ]) 1) :
    twist (η * η') g = twist η (twist η' g) := by
  obtain ⟨x, rfl⟩ := toQuaternion.surjective g
  rw [twist_toQuaternion, twist_toQuaternion, twist_toQuaternion, ← rot_mul, one_mul]

/-- The automorphism of the parameter `1` is the identity. -/
theorem twist_one (g : sphere (0 : ℍ[ℝ]) 1) : twist 1 g = g := by
  obtain ⟨x, rfl⟩ := toQuaternion.surjective g
  rw [twist_toQuaternion, rot_one_one]

/-- A rotated point times a twisted quaternion is the rotated product. -/
theorem toQuaternion_rot_mul_twist (a b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (g : sphere (0 : ℍ[ℝ]) 1) :
    toQuaternion (rot a b x) * twist (b / a) g =
      toQuaternion (rot a b (toQuaternion.symm (toQuaternion x * g))) := by
  obtain ⟨y, rfl⟩ := toQuaternion.surjective g
  rw [twist_toQuaternion, toQuaternion_rot_mul]

/-- The quotient `x⁻¹ y` of two rotated points is the twist of their quotient. -/
theorem inv_toQuaternion_rot_mul (a b : Circle)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (toQuaternion (rot a b x))⁻¹ * toQuaternion (rot a b y) =
      twist (b / a) ((toQuaternion x)⁻¹ * toQuaternion y) := by
  rw [inv_mul_eq_iff_eq_mul, toQuaternion_rot_mul_twist, mul_inv_cancel_left,
    toQuaternion.symm_apply_apply]

/-- The rotations of the unit sphere of `ℂ²` are homotopic to the identity. -/
theorem rot_homotopic_id (a b : Circle) :
    ((rot a b : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).Homotopic (ContinuousMap.id _) := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  refine ⟨{ toFun := fun p => rot (Circle.exp ((1 - (p.1 : ℝ)) * α))
              (Circle.exp ((1 - (p.1 : ℝ)) * β)) p.2
            continuous_toFun := ?_
            map_zero_left := fun x => by simp
            map_one_left := fun x => by simp }⟩
  have hc : ∀ i : Fin 2, Continuous fun p : unitInterval ×
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => (p.2 : EuclideanSpace ℂ (Fin 2)) i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp
      (continuous_subtype_val.comp continuous_snd)
  have he : ∀ γ : ℝ, Continuous fun p : unitInterval ×
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ((Circle.exp ((1 - (p.1 : ℝ)) * γ) : Circle) : ℂ) := fun γ =>
    continuous_subtype_val.comp (Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const))
  rw [continuous_induced_rng, ← (PiLp.homeomorph 2 fun _ : Fin 2 => ℂ).comp_continuous_iff]
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (he α).mul (hc 0)
  · exact (he β).mul (hc 1)

end Manifold3.ComplexSphere
