/-
Tubes about a point of the sphere, carried around a circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Two tubes about `S¹ × {N}` in `S¹ × S²`

In `S¹ × S²` let `N` be the pole of the round sphere.  The stereographic tube about `S¹ × {N}`
and the same tube turned once along the circle have pushoffs that are homotopic in the whole
complement of `S¹ × {N}`, the complement of `N` in the sphere being a plane, although they turn
differently about the curve inside the upper hemispheres.

## Main statements

* `TopManifold.SphereTube.exists_homotopy_compl`: the pushoffs are homotopic off the curve.
* `TopManifold.SphereTube.planar_ne_zero`: above the equator and off the pole the horizontal
  coordinate does not vanish.
-/

open scoped unitInterval

noncomputable section

namespace TopManifold.SphereTube

/-- The round sphere in `ℂ × ℝ`. -/
abbrev RoundSphere : Type := {p : ℂ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

/-- The complex coordinate of a fibre vector. -/
def coordinate : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The two stereographic parametrisations: `e = 1` sends `0` to the pole, `e = -1` to the
antipode. -/
def stereo (e : ℝ) (he : e ^ 2 = 1) (z : ℂ) : RoundSphere :=
  ⟨((2 / (1 + ‖z‖ ^ 2)) • z, e * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2))), by
    have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    dsimp only
    rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, he, one_mul]
    field_simp
    ring⟩

theorem continuous_stereo (e : ℝ) (he : e ^ 2 = 1) : Continuous (stereo e he) := by
  have h : ∀ z : ℂ, (1 + ‖z‖ ^ 2) ≠ 0 := fun z => ne_of_gt (by positivity)
  unfold stereo
  exact (((continuous_const.div (by fun_prop) h).smul continuous_id).prodMk
    (continuous_const.mul ((Continuous.div (by fun_prop) (by fun_prop)) h))).subtype_mk _

/-- The parametrisation sending `0` to the pole. -/
def north : ℂ → RoundSphere := stereo 1 (by norm_num)

/-- The parametrisation sending `0` to the antipode of the pole. -/
def south : ℂ → RoundSphere := stereo (-1) (by norm_num)

/-- The pole. -/
def pole : RoundSphere := north 0

/-- The stereographic tube about the pole, over the circle. -/
def tube (s : Circle) (v : EuclideanSpace ℝ (Fin 2)) : Circle × RoundSphere :=
  (s, north (coordinate v))

/-- The tube turned once along the circle. -/
def turnedTube (s : Circle) (v : EuclideanSpace ℝ (Fin 2)) : Circle × RoundSphere :=
  (s, north (s * coordinate v))

theorem tube_zero (s : Circle) : tube s 0 = (s, pole) := by simp [tube, pole]

theorem turnedTube_zero (s : Circle) : turnedTube s 0 = (s, pole) := by simp [turnedTube, pole]

/-- Inversion exchanges the two parametrisations. -/
theorem stereo_inv {z : ℂ} (hz : z ≠ 0) :
    south ((‖z‖ ^ 2)⁻¹ • z) = north z := by
  have h : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [north, south, stereo, smul_smul]
    congr 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  · simp only [north, south, stereo]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring

/-- The second parametrisation misses the pole. -/
theorem south_ne_pole (z : ℂ) : south z ≠ pole := fun h => by
  have h2 : -1 * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) =
      1 * ((1 - ‖(0 : ℂ)‖ ^ 2) / (1 + ‖(0 : ℂ)‖ ^ 2)) := congrArg (fun p => p.1.2) h
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  field_simp at h2
  simp at h2
  nlinarith

/-- The pushoffs are homotopic in the complement of the curve. -/
theorem exists_homotopy_compl {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ H : C(Circle × I, Circle × RoundSphere),
      (∀ s, H (s, 0) = tube s v ∧ H (s, 1) = turnedTube s v) ∧
        ∀ p, H p ∈ (Set.range fun s => tube s 0)ᶜ := by
  have hc : coordinate v ≠ 0 := fun h => hv (coordinate.map_eq_zero_iff.1 h)
  set a : ℂ := (‖coordinate v‖ ^ 2)⁻¹ • coordinate v with ha
  refine ⟨⟨fun p : Circle × I => (p.1, south
    ((1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • ((p.1 : ℂ) * a))),
    continuous_fst.prodMk ((continuous_stereo (-1) _).comp (by fun_prop : Continuous fun p : Circle × I =>
      (1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • ((p.1 : ℂ) * a)))⟩, fun s => ⟨?_, ?_⟩, ?_⟩
  · show (s, south ((1 - ((0 : I) : ℝ)) • a + ((0 : I) : ℝ) • ((s : ℂ) * a))) = _
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, ha, stereo_inv hc]
    rfl
  · show (s, south ((1 - ((1 : I) : ℝ)) • a + ((1 : I) : ℝ) • ((s : ℂ) * a))) = _
    have hs : (s : ℂ) * coordinate v ≠ 0 := mul_ne_zero (by simp) hc
    have : (s : ℂ) * a = (‖(s : ℂ) * coordinate v‖ ^ 2)⁻¹ • ((s : ℂ) * coordinate v) := by
      rw [norm_mul, Circle.norm_coe, one_mul, ha, mul_smul_comm]
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, this, stereo_inv hs]
    rfl
  · rintro p ⟨s, hs⟩
    exact south_ne_pole _ ((congrArg Prod.snd hs).symm.trans (congrArg Prod.snd (tube_zero s)))

/-- The upper hemispheres, one over each point of the circle. -/
def upper : Set (Circle × RoundSphere) := {p | 0 < p.2.1.2}

theorem isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const (by fun_prop)

theorem range_tube_zero_subset : (Set.range fun s => tube s 0) ⊆ upper := by
  rintro _ ⟨s, rfl⟩
  simp [upper, tube, north, stereo]

/-- The horizontal coordinate. -/
def planar (p : Circle × RoundSphere) : ℂ := p.2.1.1

theorem continuous_planar : Continuous planar := by unfold planar; fun_prop

/-- Above the equator and off the curve the horizontal coordinate does not vanish. -/
theorem planar_ne_zero {p : Circle × RoundSphere} (hu : p ∈ upper)
    (hp : p ∉ Set.range fun s => tube s 0) : planar p ≠ 0 := fun h => by
  refine hp ⟨p.1, ?_⟩
  dsimp only
  rw [tube_zero]
  refine Prod.ext rfl (Subtype.ext ?_)
  have h2 := p.2.2
  rw [show p.2.1.1 = 0 from h] at h2
  have h3 : p.2.1.2 = 1 := by
    have : 0 < p.2.1.2 := hu
    simp at h2
    rcases h2 with h2 | h2 <;> linarith
  exact Prod.ext ((show p.2.1.1 = 0 from h).symm ▸ by simp [pole, north, stereo])
    (by rw [h3]; simp [pole, north, stereo])

/-- The horizontal coordinates of the two pushoffs differ by the point of the circle. -/
theorem planar_turnedTube (s t : Circle) (v : EuclideanSpace ℝ (Fin 2)) :
    planar (turnedTube s v) = (s : ℂ) * planar (tube t v) := by
  simp [planar, turnedTube, tube, north, stereo, mul_left_comm, Circle.norm_coe]

end TopManifold.SphereTube

end
