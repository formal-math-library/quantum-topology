/-
The line with the extra chart `x ↦ x ^ 3`: a charted space whose coordinate changes are
homeomorphisms but not diffeomorphisms.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The cubic line

The map `x ↦ x ^ 3` is a smooth homeomorphism of the real line whose inverse, the cube root, is
not differentiable at `0`.  The line with the two global charts `x ↦ x` and `x ↦ x ^ 3` is
therefore a charted space, `Manifold.CubicLine`, whose coordinate changes are not local
diffeomorphisms of class `C^1`.

## Main definitions and results

* `Manifold.cubing`: the homeomorphism `x ↦ x ^ 3` of the line.
* `Manifold.CubicLine`: the line charted by the identity and by `Manifold.cubing`.
* `Manifold.not_differentiableAt_cubing_symm`: the cube root is not differentiable at `0`.
* `Manifold.hasGroupoid_cubicLine_iff`: the coordinate changes of the cubic line are local
  diffeomorphisms of class `C^r` only for `r = 0`.
-/

namespace Manifold

open Set
open scoped Manifold ContDiff

/-- The cubing map `x ↦ x ^ 3` as a homeomorphism of the real line. -/
noncomputable def cubing : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    (fun y => by
      rcases le_total 0 y with hy | hy
      · refine ⟨y ^ (1 / 3 : ℝ), ?_⟩
        change (y ^ (1 / 3 : ℝ)) ^ 3 = y
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
        norm_num
      · refine ⟨-(-y) ^ (1 / 3 : ℝ), ?_⟩
        change (-(-y) ^ (1 / 3 : ℝ)) ^ 3 = y
        have h : ((-y) ^ (1 / 3 : ℝ)) ^ 3 = -y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (neg_nonneg.mpr hy)]
          norm_num
        rw [Odd.neg_pow (by decide), h, neg_neg])).toHomeomorph

/-- The cubing homeomorphism is the map `x ↦ x ^ 3`. -/
theorem cubing_apply (x : ℝ) : cubing x = x ^ 3 := rfl

/-- The cube of the cube root of `y` is `y`. -/
theorem cubing_symm_pow (y : ℝ) : cubing.symm y ^ 3 = y :=
  cubing.apply_symm_apply y

/-- The cube root of `0` is `0`. -/
theorem cubing_symm_zero : cubing.symm 0 = 0 := by
  rw [Homeomorph.symm_apply_eq, cubing_apply]
  norm_num

/-- The cube root, the inverse of the cubing homeomorphism, is not differentiable at `0`: the
derivative at `0` of its cube, the identity, would be `0`. -/
theorem not_differentiableAt_cubing_symm : ¬ DifferentiableAt ℝ cubing.symm 0 := by
  intro hd
  have h3 := hd.hasDerivAt.pow 3
  have hid : ((cubing.symm : ℝ → ℝ) ^ 3) = id := by
    funext y
    exact cubing_symm_pow y
  rw [hid, cubing_symm_zero] at h3
  have h1 := h3.unique (hasDerivAt_id (0 : ℝ))
  norm_num at h1

/-- The real line, as a space of its own that is charted by the identity and by the cubing
map. -/
def CubicLine : Type := ℝ

/-- The cubic line carries the topology of the real line. -/
instance : TopologicalSpace CubicLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart of the cubic line. -/
def cubicLineId : CubicLine ≃ₜ ℝ := Homeomorph.refl ℝ

/-- The cubing chart `x ↦ x ^ 3` of the cubic line. -/
noncomputable def cubicLineCube : CubicLine ≃ₜ ℝ := cubing

/-- The two charts of the cubic line: the identity and the cubing map `x ↦ x ^ 3`.  The preferred
chart at every point is the identity. -/
noncomputable instance : ChartedSpace ℝ CubicLine where
  atlas := {cubicLineId.toOpenPartialHomeomorph, cubicLineCube.toOpenPartialHomeomorph}
  chartAt _ := cubicLineId.toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The preferred chart of the cubic line at every point is the identity chart. -/
theorem chartAt_cubicLine (x : CubicLine) :
    chartAt ℝ x = cubicLineId.toOpenPartialHomeomorph := rfl

/-- The cubing chart belongs to the atlas of the cubic line. -/
theorem cubicLineCube_mem_atlas : cubicLineCube.toOpenPartialHomeomorph ∈ atlas ℝ CubicLine :=
  mem_insert_of_mem _ rfl

/-- The identity chart belongs to the atlas of the cubic line. -/
theorem cubicLineId_mem_atlas : cubicLineId.toOpenPartialHomeomorph ∈ atlas ℝ CubicLine :=
  mem_insert _ _

/-- For `r ≠ 0` the coordinate changes of the cubic line do not all lie in the pseudogroup of
local diffeomorphisms of class `C^r`: the change from the cubing chart to the identity chart is
the cube root. -/
theorem not_hasGroupoid_cubicLine {r : WithTop ℕ∞} (hr : r ≠ 0) :
    ¬ HasGroupoid CubicLine (contDiffGroupoid r 𝓘(ℝ, ℝ)) := by
  intro h
  have hmem := h.compatible cubicLineCube_mem_atlas cubicLineId_mem_atlas
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
  have h1 : ContDiffOn ℝ r cubing.symm univ := by
    have h2 := hmem.1
    simp only [contDiffPregroupoid, mfld_simps] at h2
    exact h2
  exact not_differentiableAt_cubing_symm ((h1.differentiableOn hr).differentiableAt Filter.univ_mem)

/-- The coordinate changes of the cubic line are local diffeomorphisms of class `C^r` exactly
for `r = 0`, when nothing is asked of them. -/
theorem hasGroupoid_cubicLine_iff (r : WithTop ℕ∞) :
    HasGroupoid CubicLine (contDiffGroupoid r 𝓘(ℝ, ℝ)) ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    exact not_hasGroupoid_cubicLine hr h
  · rintro rfl
    rw [contDiffGroupoid_zero_eq]
    infer_instance

end Manifold
