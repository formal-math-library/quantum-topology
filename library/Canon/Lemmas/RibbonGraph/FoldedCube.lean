/-
A folded cube in space.
-/
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# A folded cube in space

The map `(x, y, z) ↦ (eˣ cos 4πy, eˣ sin 4πy, z)` of space is smooth, and its differential has
the positive determinant `4π e²ˣ` at every point, so that it keeps the orientation of space; but
it winds the closed cube `[0, 1]³` twice around the third axis, and is not injective on it.  It
separates the maps that parametrise an embedded cube from the local diffeomorphisms.

## Main definitions and results

* `RibbonGraphB.foldedCube`: the map.
* `RibbonGraphB.contMDiff_foldedCube`, `RibbonGraphB.preserves_foldedCube`: it is smooth and
  preserves the orientation of space.
* `RibbonGraphB.not_injOn_foldedCube`: it is not injective on the closed cube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The folded cube: the map `(x, y, z) ↦ (eˣ cos 4πy, eˣ sin 4πy, z)` of space, which winds the
closed cube `[0, 1]³` twice around the third axis. -/
def foldedCube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp p.1 * Real.cos (4 * Real.pi * p.2.1), Real.exp p.1 * Real.sin (4 * Real.pi * p.2.1),
    p.2.2)

/-- The folded cube is a smooth map of space. -/
theorem contMDiff_foldedCube : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ foldedCube := by
  refine contMDiff_iff_contDiff.2 ?_
  unfold foldedCube
  fun_prop

/-- The derivative of the folded cube at a point. -/
theorem hasFDerivAt_foldedCube (q : ℝ × ℝ × ℝ) :
    HasFDerivAt foldedCube
      (((Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
          (Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1) * (4 * Real.pi)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (((Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1) * (4 * Real.pi)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hasFDerivAt_fst.comp q hasFDerivAt_snd
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hasFDerivAt_snd.comp q hasFDerivAt_snd
  have h1 := hx.exp.mul (hy.const_mul (4 * Real.pi)).cos
  have h2 := hx.exp.mul (hy.const_mul (4 * Real.pi)).sin
  refine ((h1.prodMk (h2.prodMk hz)).congr_fderiv ?_)
  ext <;> simp <;> ring

/-- The folded cube preserves the orientation of space: its differential has the determinant
`4π e²ˣ` at `(x, y, z)`. -/
theorem preserves_foldedCube :
    spaceManifoldOrientation.Preserves spaceManifoldOrientation foldedCube := by
  intro q
  refine preservesAt_space_of_det3_pos ?_
  rw [(hasFDerivAt_foldedCube q).fderiv]
  have h := Real.cos_sq_add_sin_sq (4 * Real.pi * q.2.1)
  have key : 0 < Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1) *
        (Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1) * (4 * Real.pi)) +
      Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1) *
        (Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1) * (4 * Real.pi)) := by
    have h' : Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1) *
          (Real.exp q.1 * Real.cos (4 * Real.pi * q.2.1) * (4 * Real.pi)) +
        Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1) *
          (Real.exp q.1 * Real.sin (4 * Real.pi * q.2.1) * (4 * Real.pi)) =
        4 * Real.pi * Real.exp q.1 ^ 2 := by
      linear_combination (4 * Real.pi * Real.exp q.1 ^ 2) * h
    rw [h']
    have := Real.pi_pos
    positivity
  simpa [det3] using key

/-- The folded cube is not injective on the closed cube: it takes the same value at the points
`(0, 0, 0)` and `(0, 1 / 2, 0)`. -/
theorem not_injOn_foldedCube : ¬ InjOn foldedCube (Icc 0 1) := by
  intro h
  have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨le_rfl, ⟨zero_le_one, zero_le_one, zero_le_one⟩⟩
  have h1 : ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨le_rfl, by norm_num, le_rfl⟩, ⟨zero_le_one, by norm_num, zero_le_one⟩⟩
  have h2 : foldedCube (0, 0, 0) = foldedCube (0, 1 / 2, 0) := by
    have hπ : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
    simp only [foldedCube, hπ, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
      Real.sin_two_pi]
  have h3 := h h0 h1 h2
  norm_num [Prod.ext_iff] at h3

end RibbonGraphB
