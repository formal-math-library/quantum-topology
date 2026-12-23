import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchBox
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The first axis of space

Elementary facts, in every dimension, about the first coordinate axis and the part of a vector off
it, used along a branch of a saddle of index one.

## Main definitions

* `perpMap`: the part off the first axis as a continuous linear map.
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Canon.MorseDynamics

variable {n : ℕ}

/-- Space of dimension `n + 1`. -/
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The part off the first axis, as a continuous linear map. -/
def perpMap : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.id ℝ (Space n) -
    (EuclideanSpace.proj (0 : Fin (n + 1)) : Space n →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- The linear map is the part off the axis. -/
@[simp]
theorem perpMap_apply (y : Space n) : perpMap y = perp y := rfl

/-- A multiple of the first basis vector. -/
theorem smul_single_one (u : ℝ) :
    u • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) = EuclideanSpace.single 0 u := by
  ext l
  simp

/-- A point of the first axis has no part off it. -/
@[simp]
theorem perp_single (u : ℝ) : perp (EuclideanSpace.single (0 : Fin (n + 1)) u) = 0 := by
  simp [perp, smul_single_one]

/-- The first axis is a continuous curve. -/
theorem continuous_single_zero :
    Continuous fun u : ℝ => (EuclideanSpace.single (0 : Fin (n + 1)) u : Space n) := by
  exact (continuous_id.smul continuous_const).congr smul_single_one

/-- A thin tube about a segment of the first axis lies in a given neighbourhood of it. -/
theorem exists_tube_subset {a b : ℝ} {W : Set (Space n)} (hW : IsOpen W)
    (h : ∀ u ∈ Icc a b, EuclideanSpace.single 0 u ∈ W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : Space n, y 0 ∈ Icc a b → ‖perp y‖ ≤ δ → y ∈ W := by
  have hc : Continuous fun u : ℝ => u • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
    fun_prop
  have hs : (fun u : ℝ => u • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) '' Icc a b ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [smul_single_one] using h u hu
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image hc).exists_thickening_subset_open hW hs
  filter_upwards [Ioo_mem_nhdsGT hδ] with d hd y hy0 hyd
  refine hsub (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hy0, ?_⟩)
  rw [dist_eq_norm]
  exact hyd.trans_lt hd.2

/-- The part off the first axis of an axial point plus a vector off the axis. -/
theorem perp_single_add (a c : ℝ) (y : Space n) :
    perp (EuclideanSpace.single (0 : Fin (n + 1)) a + c • perp y) = c • perp y := by
  simp [perp, smul_single_one]

/-- The axial coordinate of an axial point plus a vector off the axis. -/
theorem single_add_apply_zero (a c : ℝ) (y : Space n) :
    (EuclideanSpace.single (0 : Fin (n + 1)) a + c • perp y) 0 = a := by
  simp [perp_apply_zero]

/-- The part off the first axis has derivative the part off the axis of the derivative. -/
theorem hasDerivAt_perp {c : ℝ → Space n} {v : Space n} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun r => perp (c r)) (perp v) t :=
  h.sub (((EuclideanSpace.proj (0 : Fin (n + 1))).hasFDerivAt.comp_hasDerivAt t h).smul_const _)

/-- The part off the first axis is continuous. -/
theorem continuous_perp : Continuous (MorseDynamics.perp : Space n → Space n) := by
  unfold MorseDynamics.perp
  fun_prop

/-- Taking the part off the axis twice is taking it once. -/
@[simp]
theorem perp_perp (y : Space n) : perp (perp y) = perp y := by
  simp [perp]

/-- The origin has no part off the axis. -/
@[simp]
theorem perp_zero : perp (0 : Space n) = 0 :=
  perpMap.map_zero

/-- The part off the axis of a multiple. -/
theorem perp_smul (c : ℝ) (y : Space n) : perp (c • y) = c • perp y :=
  perpMap.map_smul c y

/-- The part off the axis is additive. -/
theorem perp_add (x y : Space n) : perp (x + y) = perp x + perp y :=
  perpMap.map_add x y

end Canon.MorseDynamics
