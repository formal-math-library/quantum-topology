/-
The closed unit disk of the plane, its image under an embedding of the plane into a surface,
and the translates of an embedding.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closed unit disk and translates of an embedding of the plane

The closed unit disk of the plane is compact, so that its image under a continuous map into a
Hausdorff surface is closed and the complement of the image is an open subset, the punctured
surface. An orientation-preserving embedding of the plane, translated by a vector, is again an
orientation-preserving embedding.

## Main statements

* `RibbonGraphB.isClosed_image_unitDisk`: the image of the closed unit disk is closed.
* `RibbonGraphB.det_mfderiv_comp_add_const_pos`: a translate of an orientation-preserving map
  of the plane into a surface is orientation-preserving.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- The closed unit disk of the plane is compact. -/
theorem isCompact_unitDisk : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1])

variable {N : Type*} [TopologicalSpace N]

/-- The image of the closed unit disk of the plane under a continuous map into a Hausdorff
space is closed. -/
theorem isClosed_image_unitDisk [T2Space N] {x : ℝ × ℝ → N} (hx : Continuous x) :
    IsClosed (x '' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) :=
  (isCompact_unitDisk.image hx).isClosed

variable [ChartedSpace (ℝ × ℝ) N]

/-- A translate of a smooth map of the plane into a surface is smooth. -/
theorem contMDiff_comp_add_const {x : ℝ × ℝ → N}
    (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (c : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => x (q + c) :=
  hx.comp (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const))

/-- The differential of a translate of a smooth map of the plane into a surface is the
differential of the map at the translated point. -/
theorem mfderiv_comp_add_const {x : ℝ × ℝ → N}
    (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (c p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => x (q + c)) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x (p + c) : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x (p + c) :=
    hx.mdifferentiableAt (by simp)
  have h0 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => q + c) :=
    contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + c) p :=
    h0.mdifferentiableAt (by simp)
  have h := mfderiv_comp p h1 h2
  have e : (x ∘ fun q : ℝ × ℝ => q + c) = fun q : ℝ × ℝ => x (q + c) := rfl
  rw [e] at h
  rw [h, mfderiv_add_const_plane]
  exact ContinuousLinearMap.comp_id _

/-- A translate of an orientation-preserving map of the plane into a surface is
orientation-preserving: its differentials have a positive determinant. -/
theorem det_mfderiv_comp_add_const_pos {x : ℝ × ℝ → N}
    (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (c p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => x (q + c)) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_comp_add_const hx c p]
  exact hdet (p + c)

omit [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] in
/-- A translate of an injective map of the plane is injective. -/
theorem injective_comp_add_const {x : ℝ × ℝ → N} (hinj : Function.Injective x) (c : ℝ × ℝ) :
    Function.Injective fun q : ℝ × ℝ => x (q + c) :=
  hinj.comp (add_left_injective c)

omit [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] in
/-- An injective map of the plane sends a point off the closed unit disk into the complement of
the image of the closed unit disk. -/
theorem notMem_image_unitDisk {x : ℝ × ℝ → N} (hinj : Function.Injective x) {p : ℝ × ℝ}
    (hp : 1 < p.1 ^ 2 + p.2 ^ 2) : x p ∉ x '' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} := by
  rintro ⟨q, hq, e⟩
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq
  rw [hinj e] at hq'
  exact absurd hq' (not_le.2 hp)

end RibbonGraphB

end
