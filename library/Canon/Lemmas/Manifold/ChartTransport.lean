/-
Charts of a manifold carried to another manifold by a diffeomorphism.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Transport of charts by a diffeomorphism

A chart `φ` of a manifold `M` and a homeomorphism `ψ : M ≃ₜ M'` give the chart `φ ∘ ψ⁻¹` of `M'`,
defined on the image under `ψ` of the domain of `φ`.  If `ψ` is a diffeomorphism and `φ` belongs to
the maximal atlas of `M`, the new chart belongs to the maximal atlas of `M'`.  Hence a subset of
`M` that some chart of the maximal atlas carries onto a model set (a plane, a half-plane, ...)
near a point has the same property after applying a diffeomorphism.

## Main definitions and results

* `Manifold.chartMap ψ φ`: the chart `φ ∘ ψ⁻¹`.
* `Manifold.chartMap_mem_maximalAtlas`: it belongs to the maximal atlas when `ψ` is a
  diffeomorphism.
* `Manifold.exists_chart_image_eq_of_diffeomorph`,
  `Manifold.exists_chart_image_eq_and_of_diffeomorph`: transport of a straightening chart for one
  set, and for a pair of sets.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {H : Type*} [TopologicalSpace H] {M M' : Type*} [TopologicalSpace M]
  [TopologicalSpace M']

/-- A chart `φ` of `M` carried to `M'` by a homeomorphism `ψ : M ≃ₜ M'`: the chart `φ ∘ ψ⁻¹`,
defined on the image under `ψ` of the domain of `φ`. -/
def chartMap (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) : OpenPartialHomeomorph M' H :=
  ψ.symm.toOpenPartialHomeomorph.trans φ

/-- The transported chart is `φ ∘ ψ⁻¹`. -/
@[simp] theorem chartMap_apply (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) (x : M') :
    chartMap ψ φ x = φ (ψ.symm x) := rfl

/-- The inverse of the transported chart is `ψ ∘ φ⁻¹`. -/
@[simp] theorem chartMap_symm_apply (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) (y : H) :
    (chartMap ψ φ).symm y = ψ (φ.symm y) := rfl

/-- The domain of the transported chart is the image of the domain of the chart. -/
@[simp] theorem chartMap_source (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) :
    (chartMap ψ φ).source = ψ '' φ.source := by
  ext x
  simp [chartMap, ψ.image_eq_preimage_symm]

/-- The transported chart has the same range as the chart. -/
@[simp] theorem chartMap_target (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) :
    (chartMap ψ φ).target = φ.target := by
  simp [chartMap]

/-- The transported chart carries the part of the image `ψ '' F` of a set in its domain to what
the chart makes of the part of `F` in its domain. -/
theorem chartMap_image_source_inter (ψ : M ≃ₜ M') (φ : OpenPartialHomeomorph M H) (F : Set M) :
    chartMap ψ φ '' ((chartMap ψ φ).source ∩ ψ '' F) = φ '' (φ.source ∩ F) := by
  rw [chartMap_source, ← Set.image_inter ψ.injective, Set.image_image]
  simp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {n k : WithTop ℕ∞} [ChartedSpace H M]
  [ChartedSpace H M']

/-- A chart of the maximal atlas of `M`, carried to `M'` by a diffeomorphism (of class at least
that of the atlas), belongs to the maximal atlas of `M'`. -/
theorem chartMap_mem_maximalAtlas [IsManifold I n M] [IsManifold I n M'] (ψ : M ≃ₘ^k⟮I, I⟯ M')
    (hk : n ≤ k) {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    chartMap ψ.toHomeomorph φ ∈ IsManifold.maximalAtlas I n M' := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine (contMDiffOn_of_mem_maximalAtlas hφ).comp
      (ψ.symm.contMDiff.of_le hk).contMDiffOn ?_
    rw [chartMap_source]
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · rw [chartMap_target]
    exact (ψ.contMDiff.of_le hk).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)

/-- If near `p` some chart of the maximal atlas of `M` carries the set `F` onto the model set `T`,
then near `ψ p` some chart of the maximal atlas of `M'` carries the image of `F` under the
diffeomorphism `ψ` onto `T`. -/
theorem exists_chart_image_eq_of_diffeomorph [IsManifold I n M] [IsManifold I n M']
    (ψ : M ≃ₘ^k⟮I, I⟯ M') (hk : n ≤ k) {F : Set M} {F' : Set M'} {T : Set H} {p : M} {p' : M'}
    (hp : ψ p = p') (hF : ψ '' F = F')
    (h : ∃ φ ∈ IsManifold.maximalAtlas I n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T) :
    ∃ φ ∈ IsManifold.maximalAtlas I n M', p' ∈ φ.source ∧
      φ '' (φ.source ∩ F') = φ.target ∩ T := by
  obtain ⟨φ, hφ, hpφ, hFφ⟩ := h
  subst hp hF
  refine ⟨chartMap ψ.toHomeomorph φ, chartMap_mem_maximalAtlas ψ hk hφ, ?_, ?_⟩
  · rw [chartMap_source]
    exact Set.mem_image_of_mem _ hpφ
  · rw [chartMap_target, ← hFφ]
    exact chartMap_image_source_inter ψ.toHomeomorph φ F

/-- If near `p` some chart of the maximal atlas of `M` carries the sets `F` and `C` onto the model
sets `T` and `T'`, then near `ψ p` some chart of the maximal atlas of `M'` carries the images of
`F` and `C` under the diffeomorphism `ψ` onto `T` and `T'`. -/
theorem exists_chart_image_eq_and_of_diffeomorph [IsManifold I n M] [IsManifold I n M']
    (ψ : M ≃ₘ^k⟮I, I⟯ M') (hk : n ≤ k) {F C : Set M} {F' C' : Set M'} {T T' : Set H} {p : M}
    {p' : M'} (hp : ψ p = p') (hF : ψ '' F = F') (hC : ψ '' C = C')
    (h : ∃ φ ∈ IsManifold.maximalAtlas I n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T ∧ φ '' (φ.source ∩ C) = φ.target ∩ T') :
    ∃ φ ∈ IsManifold.maximalAtlas I n M', p' ∈ φ.source ∧
      φ '' (φ.source ∩ F') = φ.target ∩ T ∧ φ '' (φ.source ∩ C') = φ.target ∩ T' := by
  obtain ⟨φ, hφ, hpφ, hFφ, hCφ⟩ := h
  subst hp hF hC
  refine ⟨chartMap ψ.toHomeomorph φ, chartMap_mem_maximalAtlas ψ hk hφ, ?_, ?_, ?_⟩
  · rw [chartMap_source]
    exact Set.mem_image_of_mem _ hpφ
  · rw [chartMap_target, ← hFφ]
    exact chartMap_image_source_inter ψ.toHomeomorph φ F
  · rw [chartMap_target, ← hCφ]
    exact chartMap_image_source_inter ψ.toHomeomorph φ C

end Manifold
