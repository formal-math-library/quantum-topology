/-
Surfaces of representations of the group of a punctured torus.
-/
import Canon.Lemmas.Walker.LensSpace.Torus

/-!
# Surfaces of representations near the trivial one

Through the trivial representation of the group of a torus minus a disc there is, for each direction
`(x, y)`, a surface of representations in `SU(2)` whose normal vectors have the values `x ζ` and
`y ζ` at the generators.

## Main results

* `Moving.plane c x y`: the surface.
* `Moving.exists_curve_iff`: the normal velocities of the curves in it.
-/

open Matrix Set SU2Rep
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker.Moving

open Torus

/-- The number `1 + |y|²` is not zero. -/
theorem one_add_ne_zero (y : ℂ) : 1 + y * conj y ≠ 0 := by
  rw [Complex.mul_conj]
  have := Complex.normSq_nonneg y
  exact_mod_cast (by linarith : (0 : ℝ) < 1 + Complex.normSq y).ne'

/-- The element of `SU(2)` that is the Cayley transform `(1 + Y) (1 - Y)⁻¹` of the matrix `Y` with
the upper right entry `y` and the lower left entry `-conj y`. -/
def rotation (y : ℂ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![(1 - y * conj y) / (1 + y * conj y), 2 * y / (1 + y * conj y);
      -(2 * conj y) / (1 + y * conj y), (1 - y * conj y) / (1 + y * conj y)], by
    have h := one_add_ne_zero y
    have h' : 1 + conj y * y ≠ 0 := by rwa [mul_comm]
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, star_eq_conjTranspose, map_ofNat] <;> field_simp <;> ring
    · rw [det_fin_two_of]
      field_simp
      ring⟩

/-- The upper right entry of a rotation in terms of the first one. -/
theorem rotation_apply_zero_one (y : ℂ) : (rotation y).1 0 1 = y * (1 + (rotation y).1 0 0) := by
  have h := one_add_ne_zero y
  change 2 * y / (1 + y * conj y) = y * (1 + (1 - y * conj y) / (1 + y * conj y))
  field_simp
  ring

/-- The trivial rotation. -/
theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- The representation that sends the generators to the Cayley transforms of `x ζ` and `y ζ`. -/
def rep (x y : ℝ) (ζ : ℂ) : F →* specialUnitaryGroup (Fin 2) ℂ :=
  c.lift ![rotation (x * ζ), rotation (y * ζ)]

/-- The surface of the representations `rep c x y ζ`, for all complex numbers `ζ`. -/
def plane (x y : ℝ) : Set (F →* specialUnitaryGroup (Fin 2) ℂ) :=
  range (rep c x y)

/-- The trivial representation lies in the surface. -/
theorem one_mem_plane (x y : ℝ) : 1 ∈ plane c x y := by
  refine ⟨0, c.ext_hom _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;> simp [rep, rotation_zero]

/-- A curve of rotations is differentiable at time `0`. -/
theorem rotation_mem_smoothCurves (y : ℂ) : (fun t : ℝ => rotation (y * t)) ∈ smoothCurves := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => y * (t : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.const_mul y
  have h2 : DifferentiableAt ℝ (fun t : ℝ => conj (y * (t : ℂ))) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 h1
  have h3 := (differentiableAt_const (1 : ℂ)).add (h1.mul h2)
  have h4 := (differentiableAt_const (1 : ℂ)).sub (h1.mul h2)
  have h0 := one_add_ne_zero (y * ((0 : ℝ) : ℂ))
  intro i j
  fin_cases i <;> fin_cases j
  · exact h4.div h3 h0
  · exact (h1.const_mul 2).div h3 h0
  · exact (h2.const_mul 2).neg.div h3 h0
  · exact h4.div h3 h0

/-- The upper right entry of a curve of rotations has the derivative `2 y` at time `0`. -/
theorem hasDerivAt_rotation (y : ℂ) :
    HasDerivAt (fun t : ℝ => (rotation (y * t)).1 0 1) (2 * y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y * (t : ℂ)) y 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul y
  have h2 : HasDerivAt (fun t : ℝ => conj (y * (t : ℂ))) (conj y) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 := (h1.const_mul 2).div ((h1.mul h2).const_add 1) (one_add_ne_zero _)
  exact h3.congr_deriv (by simp)

/-- The normal velocities of the curves in the surface at the trivial representation form a real
line. -/
theorem exists_curve_iff {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) {z : F → ℂ} :
    (∃ (ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ) (X : F → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, ρ t ∈ plane c x y) ∧ ρ 0 = Gauge.torusSU2.comp 1 ∧
      (∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) (X γ j k) 0) ∧
      ∀ γ, z γ = X γ 0 1) ↔
    (∀ γ δ, z (γ * δ) = z γ + ((1 : F →* Circle) γ : ℂ) ^ 2 * z δ) ∧
      y * z (c 0) = x * z (c 1) := by
  have hone : Gauge.torusSU2.comp (1 : F →* Circle) = 1 := by
    ext γ
    simp
  have hcoe : ∀ (ρ : F →* specialUnitaryGroup (Fin 2) ℂ) γ,
      (ρ γ).1 * ((1 : F →* specialUnitaryGroup (Fin 2) ℂ) γ)⁻¹.1 = (ρ γ).1 := fun ρ γ => by simp
  constructor
  · rintro ⟨ρ, X, hρ, h0, hX, hz⟩
    refine ⟨fun γ δ => by rw [hz, hz, hz, velocity_mul h0 hX], ?_⟩
    rw [hone] at h0
    simp only [h0, hcoe] at hX
    have key : ∀ t, y * ((ρ t (c 0)).1 0 1 * (1 + (ρ t (c 1)).1 0 0)) =
        x * ((ρ t (c 1)).1 0 1 * (1 + (ρ t (c 0)).1 0 0)) := by
      intro t
      obtain ⟨ζ, hζ⟩ := hρ t
      rw [← hζ]
      simp only [rep, lift_basis]
      change y * ((rotation (x * ζ)).1 0 1 * (1 + (rotation (y * ζ)).1 0 0)) =
        x * ((rotation (y * ζ)).1 0 1 * (1 + (rotation (x * ζ)).1 0 0))
      rw [rotation_apply_zero_one, rotation_apply_zero_one]
      ring
    have hl := ((hX (c 0) 0 1).mul ((hX (c 1) 0 0).const_add 1)).const_mul (y : ℂ)
    have hr := ((hX (c 1) 0 1).mul ((hX (c 0) 0 0).const_add 1)).const_mul (x : ℂ)
    have h := hl.unique (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall key))
    simp [h0] at h
    rw [hz, hz]
    linear_combination h / 2
  · rintro ⟨hz, hz'⟩
    have hxy' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
    set ζ : ℂ := (x * z (c 0) + y * z (c 1)) / 2 with hζ
    set ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ := fun t => rep c x y (ζ * t) with hρ
    have hρs : ∀ γ, (fun t => ρ t γ) ∈ smoothCurves := by
      refine induction c ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ ?_
      · simp only [map_one]
        exact smoothCurves.one_mem
      · simpa [hρ, rep, mul_assoc] using rotation_mem_smoothCurves (x * ζ)
      · simpa [hρ, rep, mul_assoc] using rotation_mem_smoothCurves (y * ζ)
      · intro γ h
        simp only [map_inv]
        exact smoothCurves.inv_mem h
      · intro γ δ h h'
        simp only [map_mul]
        exact smoothCurves.mul_mem h h'
    have hρ0 : ρ 0 = 1 := by
      refine c.ext_hom _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [hρ, rep, rotation_zero]
    have hX : ∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k)
        (deriv (fun t => (ρ t γ).1 j k) 0) 0 := fun γ j k => by
      simp only [hρ0, hcoe]
      exact (hρs γ j k).hasDerivAt
    have hw := velocity_mul (χ := 1) (hρ0.trans hone.symm)
      (X := fun γ => .of fun j k => deriv (fun t => (ρ t γ).1 j k) 0) hX
    refine ⟨ρ, fun γ => .of fun j k => deriv (fun t => (ρ t γ).1 j k) 0, fun t => ⟨_, rfl⟩,
      hρ0.trans hone.symm, hX, congrFun (crossed_ext c
        (w := fun γ => deriv (fun t => (ρ t γ).1 0 1) 0) hz hw (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · have h : (fun t => (ρ t (c 0)).1 0 1) = fun t : ℝ => (rotation (x * ζ * t)).1 0 1 := by
        simp [hρ, rep, mul_assoc]
      rw [h, (hasDerivAt_rotation _).deriv]
      linear_combination (-z (c 0)) * hxy' + y * hz'
    · have h : (fun t => (ρ t (c 1)).1 0 1) = fun t : ℝ => (rotation (y * ζ * t)).1 0 1 := by
        simp [hρ, rep, mul_assoc]
      rw [h, (hasDerivAt_rotation _).deriv]
      linear_combination (-z (c 1)) * hxy' - x * hz'

/-- The trivial character is the only one in the surface, so a one-parameter group of characters in
it is constant. -/
theorem eq_zero_of_forall_mem_plane {x y : ℝ} {e : (Additive F →+ ℝ) → F →* Circle}
    (he : ∀ v γ, e v γ = Circle.exp (2 * Real.pi * v (Additive.ofMul γ))) {v : Additive F →+ ℝ}
    (h : ∀ s : ℝ, Gauge.torusSU2.comp (e (s • v)) ∈ plane c x y) : v = 0 := by
  have h1 : ∀ i, v (Additive.ofMul (c i)) = 0 := by
    refine fun i => eq_zero_of_forall_int fun s => ?_
    obtain ⟨ζ, hζ⟩ := h s
    have h2 : ∀ z : ℂ, (∃ u : Circle, rotation z = Gauge.torusSU2 u) → rotation z = 1 := by
      rintro z ⟨u, hu⟩
      have h3 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) hu
      have h4 : 2 * z / (1 + z * conj z) = 0 := h3.trans (by simp [Gauge.coe_torusSU2])
      rw [div_eq_zero_iff, or_iff_left (one_add_ne_zero z), mul_eq_zero,
        or_iff_right two_ne_zero] at h4
      rw [h4, rotation_zero]
    have h5 : Gauge.torusSU2 (e (s • v) (c i)) = 1 := by
      have h6 := DFunLike.congr_fun hζ (c i)
      obtain ⟨z, hz⟩ : ∃ z, (![rotation (x * ζ), rotation (y * ζ)] : Fin (2 * 1) → _) i =
          rotation z := by
        revert i
        exact Fin.forall_fin_two.2 ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
      rw [MonoidHom.comp_apply, rep, lift_basis, hz] at h6
      exact h6.symm.trans (h2 z ⟨_, h6⟩)
    have h7 := torusSU2_injective (h5.trans (map_one _).symm)
    rw [he, Circle.exp_eq_one] at h7
    obtain ⟨m, hm⟩ := h7
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    rw [mul_comm (m : ℝ)] at hm
    rw [← hm]
    rfl
  refine AddMonoidHom.ext fun γ => ?_
  exact induction c (P := fun γ => v (Additive.ofMul γ) = 0) (map_zero v) h1
    (fun γ h => by rw [ofMul_inv, map_neg, h, neg_zero])
    (fun γ δ h h' => by rw [ofMul_mul, map_add, h, h', add_zero]) γ.toMul

end ComparisonTheorems.Walker.Moving
