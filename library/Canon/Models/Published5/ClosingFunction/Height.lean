/-
A Morse function on the complex projective plane.
-/
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Models.Published5.ClosingFunction.Quadratic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A Morse function on the complex projective plane

The function `[v₀ : v₁ : v₂] ↦ (|v₁|² + 2 |v₂|²) / (|v₀|² + |v₁|² + |v₂|²)` has the critical points
`[1 : 0 : 0]`, `[0 : 1 : 0]` and `[0 : 0 : 1]`, of index zero, two and four.

* `Kirby.ProjectivePlane.height`: the function.
* `Kirby.ProjectivePlane.contMDiff_height`: it is smooth.
* `Kirby.ProjectivePlane.isCriticalPoint_height_iff`,
  `Kirby.ProjectivePlane.morseIndexB_height`: its critical points and their indices.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.ProjectivePlane

open Export.Manifold.DiagQuadratic Manifold

/-- The function `[v₀ : v₁ : v₂] ↦ (|v₁|² + 2 |v₂|²) / (|v₀|² + |v₁|² + |v₂|²)`. -/
def height (p : ProjectivePlane) : ℝ :=
  (pairing p (1, 1)).re + 2 * (pairing p (2, 2)).re

/-- The function in homogeneous coordinates. -/
theorem height_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    height (mk v) =
      (‖v.1 1‖ ^ 2 + 2 * ‖v.1 2‖ ^ 2) / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2) := by
  have h : ∀ k, (pairing (mk v) (k, k)).re =
      ‖v.1 k‖ ^ 2 / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2) := fun k => by
    show (v.1 k * starRingEnd ℂ (v.1 k) / ∑ l, v.1 l * starRingEnd ℂ (v.1 l)).re = _
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Fin.sum_univ_three]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [height, h, h, mul_div_assoc', ← add_div]

/-- The values at the critical points. -/
def level : Fin 3 → ℝ := ![0, 1, 2]

/-- The weights of the function in coordinates around a critical point. -/
def weight : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, 2, 2], ![-1, -1, 1, 1], ![-2, -2, -1, -1]]

/-- Coordinates in which the function is a diagonal quadratic function. -/
def ballCoord (i : Fin 3) (p : ProjectivePlane) : EuclideanSpace ℝ (Fin 4) :=
  OpenPartialHomeomorph.univUnitBall (chartFun i p)

/-- The function in coordinates around a critical point. -/
theorem height_eq_quad {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    height p = level i + quad (weight i) (ballCoord i p) := by
  obtain ⟨x, rfl⟩ : ∃ x, chartInv i x = p := ⟨_, chartInv_chartFun hp⟩
  have hx : (√(1 + ‖x‖ ^ 2))⁻¹ ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have h1 : ‖(toR4.symm x).1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toR4_symm_apply]
    ring
  have h2 : ‖(toR4.symm x).2‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toR4_symm_apply]
    ring
  rw [ballCoord, chartFun_chartInv, OpenPartialHomeomorph.univUnitBall_apply, quad_apply, chartInv,
    height_mk, Fin.sum_univ_four]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, hx]
  have h0 : 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≠ 0 := by positivity
  rw [hn]
  fin_cases i
  · simp [DottedProjectivePlane.vec_zero, h1, h2, weight, level]
    field_simp
    ring
  · simp [DottedProjectivePlane.vec_one, h1, h2, weight, level]
    field_simp
    ring
  · simp [DottedProjectivePlane.vec_two, h1, h2, weight, level]
    field_simp
    ring

/-- The coordinates around a critical point are smooth. -/
theorem contMDiffAt_ballCoord {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ballCoord i) p :=
  (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contMDiff.contMDiffAt.comp p
    (contMDiffAt_chartFun hp)

/-- The coordinates around a critical point have bijective differential. -/
theorem bijective_mfderiv_ballCoord {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (ballCoord i) p) := by
  have h1 : ballCoord i p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (OpenPartialHomeomorph.univUnitBall.symm :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (ballCoord i p) :=
    (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds h1)).contMDiffAt
  refine bijective_mfderiv_of_leftInverse
    (g := chartInv i ∘ OpenPartialHomeomorph.univUnitBall.symm)
    ((contMDiffAt_ballCoord hp).mdifferentiableAt (by simp))
    (((contMDiff_chartInv i _).comp _ h2).mdifferentiableAt (by simp)) ?_ rfl
  filter_upwards [(isOpen_affine i).mem_nhds hp] with y hy
  rw [Function.comp_apply, ballCoord, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _),
    chartInv_chartFun hy]

/-- The function in coordinates, near a point. -/
theorem height_eventuallyEq {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    height =ᶠ[𝓝 p] fun y => level i + quad (weight i) (ballCoord i y) := by
  filter_upwards [(isOpen_affine i).mem_nhds hp] with y hy using height_eq_quad hy

/-- The function is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height := fun p => by
  obtain ⟨i, hi⟩ := exists_mem_affine p
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (height_eventuallyEq hi)
  exact ((contDiff_const.add (contDiff_quad (weight i))).contMDiff _).comp p
    (contMDiffAt_ballCoord hi)

/-- The origin of the coordinates around a critical point. -/
theorem ballCoord_eq_zero_iff {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    ballCoord i p = 0 ↔ p = chartInv i 0 := by
  have h : ballCoord i (chartInv i 0) = 0 := by
    rw [ballCoord, chartFun_chartInv, OpenPartialHomeomorph.univUnitBall_apply, smul_zero]
  refine ⟨fun h0 => ?_, fun h0 => h0 ▸ h⟩
  have h1 := OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) (h0.trans h.symm)
  rw [← chartInv_chartFun hp, h1, chartFun_chartInv]

/-- No weight is zero. -/
theorem weight_ne_zero (i : Fin 3) (k : Fin 4) : weight i k ≠ 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [weight]

/-- The critical points are the three coordinate points. -/
theorem isCriticalPoint_height_iff {p : ProjectivePlane} :
    IsCriticalPoint (𝓡 4) height p ↔ ∃ i, p = chartInv i 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_mem_affine p
    exact ⟨i, (ballCoord_eq_zero_iff hi).1 ((isCriticalPoint_iff_of_quad (weight_ne_zero i)
      (contMDiffAt_ballCoord hi) (bijective_mfderiv_ballCoord hi) (height_eventuallyEq hi)).1 h)⟩
  · rintro ⟨i, rfl⟩
    have hi := chartInv_mem_affine i 0
    exact (isCriticalPoint_iff_of_quad (weight_ne_zero i) (contMDiffAt_ballCoord hi)
      (bijective_mfderiv_ballCoord hi) (height_eventuallyEq hi)).2
      ((ballCoord_eq_zero_iff hi).2 rfl)

/-- The critical points are non-degenerate. -/
theorem isNondegenerateCriticalPointB_height (i : Fin 3) :
    IsNondegenerateCriticalPointB (𝓡 4) height (chartInv i 0) := by
  have hi := chartInv_mem_affine i 0
  exact isNondegenerateCriticalPointB_of_quad (weight_ne_zero i)
    BoundarylessManifold.isInteriorPoint (contMDiffAt_ballCoord hi) (bijective_mfderiv_ballCoord hi)
    (height_eventuallyEq hi) ((ballCoord_eq_zero_iff hi).2 rfl)

/-- The indices of the critical points. -/
theorem morseIndexB_height (i : Fin 3) : morseIndexB (𝓡 4) height (chartInv i 0) = 2 * i := by
  have hi := chartInv_mem_affine i 0
  rw [morseIndexB_of_quad BoundarylessManifold.isInteriorPoint (contMDiffAt_ballCoord hi)
    (bijective_mfderiv_ballCoord hi) (height_eventuallyEq hi) ((ballCoord_eq_zero_iff hi).2 rfl)]
  have h : {k | weight i k < 0} =
      ((Finset.univ.filter fun k : Fin 4 => (k : ℕ) < 2 * i : Finset _) : Set (Fin 4)) := by
    ext k
    fin_cases i <;> fin_cases k <;> norm_num [weight]
  rw [h, ncard_coe_finset]
  fin_cases i <;> rfl

/-- The values at the critical points. -/
theorem height_chartInv_zero (i : Fin 3) : height (chartInv i 0) = level i := by
  have hi := chartInv_mem_affine i 0
  rw [height_eq_quad hi, (ballCoord_eq_zero_iff hi).2 rfl, quad_apply]
  simp

end Kirby.ProjectivePlane

end
