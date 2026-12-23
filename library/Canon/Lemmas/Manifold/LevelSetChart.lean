/-
Charts of a 3-manifold that flatten a set given by an equation, or by an equation and an
inequality.
-/
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Flattening charts of level sets

Let `M` be a smooth manifold modelled on `ℝ³`.  A set which, near a point `p`, is the zero set of
a smooth function `f` with nonzero differential is carried by some chart at `p` onto a piece of
the coordinate plane `y₀ = 0`.  A set which near `p` is given by `f = 0`, `h ≥ 0`, with `df` and
`dh` independent, is carried by some chart onto a piece of the half-plane `y₀ = 0`, `y₁ ≥ 0`, and
the set `f = h = 0` onto the edge `y₀ = y₁ = 0`.  The statements spell out the chart conditions,
and name no notion of the library.

## Main results

* `Manifold.exists_chart_image_levelSet`: the plane chart of a regular level set.
* `Manifold.exists_chart_image_levelSet_edge`: the half-plane chart of a regular level set cut by
  a regular inequality.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A regular level set is flattened by a chart.**  Let `U` be an open neighbourhood of `p` in
the 3-manifold `M` and `f` a smooth function on `U` whose differential at `p` is not zero.  If
the set `F` is given in `U` by the equation `f = 0`, then some chart of the smooth structure of
`M`, defined at `p`, carries the part of `F` in its domain onto the part of the plane `y₀ = 0` in
its range. -/
theorem exists_chart_image_levelSet {F U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {f : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (hdf : mfderiv (𝓡 3) 𝓘(ℝ) f p ≠ 0)
    (hF : F ∩ U = {x | f x = 0} ∩ U) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  obtain ⟨φ, hφ, hpφ, hφU, hφf⟩ := exists_mem_maximalAtlas_of_mfderiv_ne_zero hU hp hf hdf
  refine ⟨φ, hφ, hpφ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0} ∩ U := hF ▸ (⟨hxF, hφU hx⟩ : x ∈ F ∩ U)
    exact ⟨φ.map_source hx, by rw [Set.mem_ofPred_eq, hφf x hx]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 := by
      rw [← hφf _ hx, φ.right_inv hy]; exact hy0
    have hxF : φ.symm y ∈ F ∩ U := hF ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxF.1⟩, φ.right_inv hy⟩

/-- **A regular level set cut by a regular inequality is flattened by a chart.**  Let `U` be an
open neighbourhood of `p` in the 3-manifold `M` and `f`, `h` smooth functions on `U` whose
differentials at `p` are independent: for some tangent vectors `v`, `w` at `p` one has
`df v ≠ 0`, `df w = 0` and `dh w ≠ 0`.  If the set `F` is given in `U` by `f = 0`, `h ≥ 0` and
the set `C` by `f = 0`, `h = 0`, then some chart of the smooth structure of `M`, defined at `p`,
carries the part of `F` in its domain onto the part of the half-plane `y₀ = 0`, `y₁ ≥ 0` in its
range, and the part of `C` onto the part of the edge `y₀ = y₁ = 0`. -/
theorem exists_chart_image_levelSet_edge {F C U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {f h : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ h U)
    {v w : TangentSpace (𝓡 3) p} (hv : mfderiv (𝓡 3) 𝓘(ℝ) f p v ≠ 0)
    (hw : mfderiv (𝓡 3) 𝓘(ℝ) f p w = 0) (hw' : mfderiv (𝓡 3) 𝓘(ℝ) h p w ≠ 0)
    (hF : F ∩ U = {x | f x = 0 ∧ 0 ≤ h x} ∩ U) (hC : C ∩ U = {x | f x = 0 ∧ h x = 0} ∩ U) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ C) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨φ, hφ, hpφ, hφU, hφf⟩ := exists_mem_maximalAtlas_of_mfderiv hU hp hf hh hv hw hw'
  refine ⟨φ, hφ, hpφ, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0 ∧ 0 ≤ h x} ∩ U := hF ▸ (⟨hxF, hφU hx⟩ : x ∈ F ∩ U)
    exact ⟨φ.map_source hx, by
      rw [Set.mem_ofPred_eq, (hφf x hx).1, (hφf x hx).2]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 ∧ 0 ≤ h (φ.symm y) := by
      rw [← (hφf _ hx).1, ← (hφf _ hx).2, φ.right_inv hy]; exact hy0
    have hxF : φ.symm y ∈ F ∩ U :=
      hF ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0 ∧ 0 ≤ h x} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxF.1⟩, φ.right_inv hy⟩
  · rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0 ∧ h x = 0} ∩ U := hC ▸ (⟨hxC, hφU hx⟩ : x ∈ C ∩ U)
    exact ⟨φ.map_source hx, by
      rw [Set.mem_ofPred_eq, (hφf x hx).1, (hφf x hx).2]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 ∧ h (φ.symm y) = 0 := by
      rw [← (hφf _ hx).1, ← (hφf _ hx).2, φ.right_inv hy]; exact hy0
    have hxC : φ.symm y ∈ C ∩ U :=
      hC ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0 ∧ h x = 0} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxC.1⟩, φ.right_inv hy⟩

end Manifold
