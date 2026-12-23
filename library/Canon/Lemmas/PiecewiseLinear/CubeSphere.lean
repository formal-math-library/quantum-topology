/-
The radial projections between the round 3-sphere and the boundary of the cube.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The round 3-sphere and the boundary of the cube

The unit sphere of `Fin 4 → ℝ` for its maximum norm is the boundary of the cube `[-1, 1]⁴`.  Radial
projection identifies it with the unit sphere of Euclidean `4`-space.  This file gives the two
projections, shows that they are inverse homeomorphisms, and carries maps of the boundary of the
cube, possibly depending on a time in the unit interval, over to the round sphere.

* `Knot.cubeNormalize`, `Knot.roundNormalize`: the two radial projections.
* `Knot.cubeLift φ`: the family of maps of the round sphere that reads as `φ` on the cube.
* `Knot.isHomeomorph_cubeLift`, `Knot.image_cubeLift`: when a time of the family is a
  homeomorphism, and what it does to the preimage of a subset of the boundary of the cube.
-/

namespace Knot

open Metric

/-- Division of a point of `ℝ⁴` by the largest absolute value of its coordinates. -/
noncomputable def cubeNormalize (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => y i / max (max |y 0| |y 1|) (max |y 2| |y 3|)

/-- The largest absolute value of the coordinates is the norm of `Fin 4 → ℝ`. -/
theorem max_abs_eq_norm (y : Fin 4 → ℝ) : max (max |y 0| |y 1|) (max |y 2| |y 3|) = ‖y‖ := by
  apply le_antisymm
  · simp only [max_le_iff, ← Real.norm_eq_abs]
    exact ⟨⟨norm_le_pi_norm y 0, norm_le_pi_norm y 1⟩, norm_le_pi_norm y 2, norm_le_pi_norm y 3⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs]

/-- A point of `ℝ⁴` has maximum norm `1` exactly when all its coordinates have absolute value at
most `1` and one of them has absolute value `1`. -/
theorem norm_eq_one_iff (y : Fin 4 → ℝ) : ‖y‖ = 1 ↔ (∀ i, |y i| ≤ 1) ∧ ∃ i, |y i| = 1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · rw [← h, ← Real.norm_eq_abs]
      exact norm_le_pi_norm y i
    · have hm := max_abs_eq_norm y
      rw [h] at hm
      rcases max_choice (max |y 0| |y 1|) (max |y 2| |y 3|) with h1 | h1
      · rcases max_choice |y 0| |y 1| with h2 | h2
        · exact ⟨0, h2.symm.trans (h1.symm.trans hm)⟩
        · exact ⟨1, h2.symm.trans (h1.symm.trans hm)⟩
      · rcases max_choice |y 2| |y 3| with h2 | h2
        · exact ⟨2, h2.symm.trans (h1.symm.trans hm)⟩
        · exact ⟨3, h2.symm.trans (h1.symm.trans hm)⟩
  · rintro ⟨h1, i, hi⟩
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      exact h1 j
    · rw [← hi, ← Real.norm_eq_abs]
      exact norm_le_pi_norm y i

/-- The coordinates of the projection to the cube. -/
theorem cubeNormalize_apply (y : Fin 4 → ℝ) (i : Fin 4) : cubeNormalize y i = y i / ‖y‖ := by
  rw [← max_abs_eq_norm]
  rfl

/-- The projection to the cube is the division by the maximum norm. -/
theorem cubeNormalize_eq (y : Fin 4 → ℝ) : cubeNormalize y = ‖y‖⁻¹ • y := by
  funext i
  simp [cubeNormalize, max_abs_eq_norm, div_eq_inv_mul]

/-- The projection of a nonzero point lies on the boundary of the cube. -/
theorem norm_cubeNormalize {y : Fin 4 → ℝ} (hy : y ≠ 0) : ‖cubeNormalize y‖ = 1 := by
  rw [cubeNormalize_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- The projection to the cube fixes the boundary of the cube. -/
theorem cubeNormalize_of_norm_eq_one {y : Fin 4 → ℝ} (hy : ‖y‖ = 1) : cubeNormalize y = y := by
  rw [cubeNormalize_eq, hy, inv_one, one_smul]

/-- The projection to the cube does not change under positive rescaling. -/
theorem cubeNormalize_smul {c : ℝ} (hc : 0 < c) (y : Fin 4 → ℝ) :
    cubeNormalize (c • y) = cubeNormalize y := by
  rw [cubeNormalize_eq, cubeNormalize_eq, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv, mul_assoc, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- A point of the round sphere has a nonzero coordinate vector. -/
theorem ofLp_ne_zero_of_mem_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)).ofLp ≠ 0 := by
  intro h
  have hx : (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
    ext i; simpa using congrFun h i
  have := x.2
  simp [hx] at this

/-- The projection of a point of the round sphere lies on the boundary of the cube. -/
theorem norm_cubeNormalize_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp‖ = 1 :=
  norm_cubeNormalize (ofLp_ne_zero_of_mem_sphere x)

/-- Division of a nonzero point of `ℝ⁴` by its Euclidean norm, a point of the round sphere.  The
origin is sent to the first basis vector. -/
noncomputable def roundNormalize (y : Fin 4 → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖WithLp.toLp 2 y‖⁻¹ • WithLp.toLp 2 y, by
    have h' : WithLp.toLp 2 y ≠ 0 := fun h0 => h (by simpa using congrArg WithLp.ofLp h0)
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h')]⟩

/-- The coordinates of the projection of a nonzero point to the round sphere. -/
theorem coe_roundNormalize {y : Fin 4 → ℝ} (hy : y ≠ 0) :
    (roundNormalize y : EuclideanSpace ℝ (Fin 4)) = ‖WithLp.toLp 2 y‖⁻¹ • WithLp.toLp 2 y := by
  simp [roundNormalize, hy]

/-- The projection to the round sphere fixes the round sphere. -/
theorem roundNormalize_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    roundNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp = x := by
  apply Subtype.ext
  rw [coe_roundNormalize (ofLp_ne_zero_of_mem_sphere x)]
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  simp [hx]

/-- The projection to the round sphere does not change under positive rescaling. -/
theorem roundNormalize_smul {c : ℝ} (hc : 0 < c) {y : Fin 4 → ℝ} (hy : y ≠ 0) :
    roundNormalize (c • y) = roundNormalize y := by
  apply Subtype.ext
  rw [coe_roundNormalize hy, coe_roundNormalize (smul_ne_zero hc.ne' hy)]
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv, mul_assoc, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Going to the cube and back to the round sphere is the identity. -/
theorem roundNormalize_cubeNormalize_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    roundNormalize (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) = x := by
  have h := ofLp_ne_zero_of_mem_sphere x
  rw [cubeNormalize_eq, roundNormalize_smul (inv_pos.mpr (norm_pos_iff.mpr h)) h,
    roundNormalize_coe]

/-- Going to the round sphere and then to the cube is the projection to the cube. -/
theorem cubeNormalize_roundNormalize {y : Fin 4 → ℝ} (hy : y ≠ 0) :
    cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp = cubeNormalize y := by
  rw [coe_roundNormalize hy]
  have h' : WithLp.toLp 2 y ≠ 0 := fun h0 => hy (by simpa using congrArg WithLp.ofLp h0)
  exact cubeNormalize_smul (inv_pos.mpr (norm_pos_iff.mpr h')) y

/-- Going to the round sphere and back to the cube is the identity on the boundary of the cube. -/
theorem cubeNormalize_roundNormalize_of_norm_eq_one {y : Fin 4 → ℝ} (hy : ‖y‖ = 1) :
    cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp = y := by
  have h0 : y ≠ 0 := fun h => by simp [h] at hy
  rw [cubeNormalize_roundNormalize h0, cubeNormalize_of_norm_eq_one hy]

/-- The projection of the round sphere to the cube is injective. -/
theorem injective_cubeNormalize_coe :
    Function.Injective fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp := by
  intro x x' h
  rw [← roundNormalize_cubeNormalize_coe x, ← roundNormalize_cubeNormalize_coe x']
  exact congrArg roundNormalize h

/-- The projection of the round sphere to the cube has the boundary of the cube as its image. -/
theorem range_cubeNormalize_coe :
    (Set.range fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) = sphere (0 : Fin 4 → ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simpa using norm_cubeNormalize_coe x
  · intro hy
    exact ⟨roundNormalize y, cubeNormalize_roundNormalize_of_norm_eq_one (by simpa using hy)⟩

/-- The projection of the round sphere to the cube is continuous. -/
theorem continuous_cubeNormalize_coe :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp := by
  have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have h2 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ‖(x : EuclideanSpace ℝ (Fin 4)).ofLp‖⁻¹ • (x : EuclideanSpace ℝ (Fin 4)).ofLp := by
    funext x
    exact cubeNormalize_eq _
  rw [h2]
  exact (h1.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ofLp_ne_zero_of_mem_sphere x)).smul h1

/-- The projection to the round sphere is continuous away from the origin. -/
theorem continuousOn_roundNormalize : ContinuousOn roundNormalize {y | y ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have h1 : Continuous fun y : Fin 4 → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 4)) :=
    PiLp.continuous_toLp 2 _
  have h2 : ContinuousOn (fun y : Fin 4 → ℝ =>
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 4))) {y | y ≠ 0} := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ h1.norm.continuousOn fun y hy => ?_)
      h1.continuousOn
    have h' : WithLp.toLp 2 y ≠ 0 := fun h0 => hy (by simpa using congrArg WithLp.ofLp h0)
    exact norm_ne_zero_iff.mpr h'
  exact h2.congr fun y hy => coe_roundNormalize hy

/-- The preimage in the round sphere of a subset of the boundary of the cube projects onto that
subset. -/
theorem image_cubeNormalize_preimage {P : Set (Fin 4 → ℝ)} (hP : P ⊆ sphere (0 : Fin 4 → ℝ) 1) :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ P} = P :=
  Set.image_preimage_eq_of_subset (by rw [range_cubeNormalize_coe]; exact hP)

/-- The family of maps of the round sphere that reads on the cube as `φ`: the point `x` at the
time `t` goes to the point of the round sphere over `φ (c x, t)`, where `c x` is the projection of
`x` to the cube. -/
noncomputable def cubeLift (φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  roundNormalize (φ (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)))

/-- If `φ` keeps the boundary of the cube at all times in `[0, 1]`, the family that it induces on
the round sphere reads on the cube as `φ`. -/
theorem cubeNormalize_cubeLift {φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ}
    (hφ : Set.MapsTo φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (sphere 0 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval) :
    cubeNormalize (cubeLift φ p : EuclideanSpace ℝ (Fin 4)).ofLp =
      φ (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) := by
  have h : φ (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) ∈
      sphere (0 : Fin 4 → ℝ) 1 :=
    hφ ⟨by simpa using norm_cubeNormalize_coe p.1, p.2.2⟩
  exact cubeNormalize_roundNormalize_of_norm_eq_one (by simpa using h)

/-- If `φ` is continuous on the product of the boundary of the cube with `[0, 1]` and keeps the
boundary of the cube, the family that it induces on the round sphere is continuous. -/
theorem continuous_cubeLift {φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ}
    (hc : ContinuousOn φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hφ : Set.MapsTo φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (sphere 0 1)) :
    Continuous (cubeLift φ) := by
  have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval =>
      (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) :=
    (continuous_cubeNormalize_coe.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have h2 : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
      (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) ∈
        sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun p => ⟨by simpa using norm_cubeNormalize_coe p.1, p.2.2⟩
  have h3 := hc.comp_continuous h1 h2
  refine continuousOn_roundNormalize.comp_continuous h3 fun p => ?_
  have h4 := hφ (h2 p)
  intro h0
  rw [h0] at h4
  simp at h4

/-- If moreover `φ` at the time `t` is a bijection of the boundary of the cube, the induced map of
the round sphere at the time `t` is a homeomorphism. -/
theorem isHomeomorph_cubeLift {φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ}
    (hc : ContinuousOn φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hφ : Set.MapsTo φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (sphere 0 1))
    (t : unitInterval)
    (hinj : Set.InjOn (fun y => φ (y, (t : ℝ))) (sphere (0 : Fin 4 → ℝ) 1))
    (hsurj : Set.SurjOn (fun y => φ (y, (t : ℝ))) (sphere (0 : Fin 4 → ℝ) 1) (sphere 0 1)) :
    IsHomeomorph fun x => cubeLift φ (x, t) := by
  rw [isHomeomorph_iff_continuous_bijective]
  refine ⟨(continuous_cubeLift hc hφ).comp (Continuous.prodMk_left t), fun x x' h => ?_,
    fun x' => ?_⟩
  · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (z : EuclideanSpace ℝ (Fin 4)).ofLp) h
    simp only [cubeNormalize_cubeLift hφ] at h1
    exact injective_cubeNormalize_coe (hinj (by simpa using norm_cubeNormalize_coe x)
      (by simpa using norm_cubeNormalize_coe x') h1)
  · obtain ⟨y, hy, hyx⟩ := hsurj
      (show cubeNormalize (x' : EuclideanSpace ℝ (Fin 4)).ofLp ∈ sphere (0 : Fin 4 → ℝ) 1 by
        simpa using norm_cubeNormalize_coe x')
    refine ⟨roundNormalize y, ?_⟩
    have hy1 : ‖y‖ = 1 := by simpa using hy
    show roundNormalize (φ (cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp,
      (t : ℝ))) = x'
    rw [cubeNormalize_roundNormalize_of_norm_eq_one hy1]
    have hyx' : φ (y, (t : ℝ)) = cubeNormalize (x' : EuclideanSpace ℝ (Fin 4)).ofLp := hyx
    rw [hyx', roundNormalize_cubeNormalize_coe]

/-- The induced map at the time `t` carries the preimage of a subset `P` of the boundary of the
cube onto the preimage of the image of `P` under `φ` at the time `t`. -/
theorem image_cubeLift {φ : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ}
    (hφ : Set.MapsTo φ (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (sphere 0 1))
    (t : unitInterval) {P : Set (Fin 4 → ℝ)} (hP : P ⊆ sphere (0 : Fin 4 → ℝ) 1) :
    (fun x => cubeLift φ (x, t)) '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ P} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ (fun y => φ (y, (t : ℝ))) '' P} := by
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, hx, ?_⟩
    exact (cubeNormalize_cubeLift hφ (x, t)).symm
  · rintro ⟨y, hy, hyx⟩
    have hy1 : ‖y‖ = 1 := by simpa using hP hy
    refine ⟨roundNormalize y, ?_, ?_⟩
    · show cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp ∈ P
      rw [cubeNormalize_roundNormalize_of_norm_eq_one hy1]
      exact hy
    · show roundNormalize (φ (cubeNormalize (roundNormalize y : EuclideanSpace ℝ (Fin 4)).ofLp,
        (t : ℝ))) = x'
      rw [cubeNormalize_roundNormalize_of_norm_eq_one hy1]
      have hyx' : φ (y, (t : ℝ)) = cubeNormalize (x' : EuclideanSpace ℝ (Fin 4)).ofLp := hyx
      rw [hyx', roundNormalize_cubeNormalize_coe]

end Knot
