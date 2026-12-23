/-
The leading coefficients of the two products of two normal curves in the skein algebra of a
filled surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeDomain
import Canon.Lemmas.Skein.ClosedDomain.ProductCommute

/-!
# The two orders of a product of normal curves, after filling

Let `S` be an oriented surface without boundary and `U` an open subset with a smooth ideal
triangulation `lam`.  In the skein algebra of `S` at `A = w⁻²` the two products of the classes
of two subsets of `U` in normal position, with the edge numbers `k` and `k'`, are invertible
multiples of the class of one subset in normal position with the edge numbers `k + k'`, up to
classes of smooth multicurves of `S` in normal position with smaller edge numbers, and the two
coefficients differ by the factor `w ^ (ω(k, k') - ω(k', k))` for the edge form `ω` of the
triangulation.

## Main results

* `Skein.exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap`: the leading terms
  `a • [C'']` of `[C] [C']` and `(w ^ (ω(k, k') - ω(k', k)) * a) • [C'']` of `[C'] [C]`.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}
  [Fintype F]

/-- **The leading terms of the two products of two normal curves, after filling.**  Let `U` be
an open subset of an oriented surface `S` without boundary, `lam` a smooth ideal triangulation
of `U`, and `C`, `C'` subsets of `U` in normal position which meet the edge `e` in `k e` and
`k' e` points.  In the skein algebra of `S` at `A = w⁻²` there are a subset `C''` in normal
position with the edge numbers `k + k'` and an invertible `a` such that the product of the
classes of `C` and `C'` is `a` times the class of `C''`, and the product in the other order is
`w ^ (ω k k' - ω k' k) * a` times the class of `C''`, for the edge form `ω` of the
triangulation, both up to a combination of classes of smooth multicurves of `S` in normal
position whose edge numbers are at most `k + k'` on every edge and smaller on some edge. -/
theorem exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap {R : Type*} [CommRing R]
    [Nontrivial R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (lam : IdealTriangulation U F E) (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {C C' : Set U} {k k' : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k') :
    ∃ (C'' : Set U) (a : R), lam.IsNormalCurve C'' (k + k') ∧ IsUnit a ∧
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C : Set S) *
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C') -
          a • curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'') ∈
        Submodule.span R {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
          z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} ∧
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C' : Set S) *
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C) -
          (((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R) *
            a) • curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'') ∈
        Submodule.span R {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
          z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} := by
  obtain ⟨C'', a, hC'', ha, hmem, hmem'⟩ :=
    exists_curveClass_mul_sub_smul_mem_span_and_swap w (o.restrictOpens U) lam h hC hC'
  -- the classes of the normal curves of `U` go to the classes of their images in `S`
  have hpush : ∀ {C₁ C₂ : Set U} {k₁ k₂ : E → ℤ}, lam.IsNormalCurve C₁ k₁ →
      lam.IsNormalCurve C₂ k₂ → ∀ r : R,
      curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) C₁ *
            curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) C₂ -
          r • curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) C'' ∈
        Submodule.span R {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          z = curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) D} →
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C₁ : Set S) *
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C₂) -
          r • curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'') ∈
        Submodule.span R {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
          z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} := by
    intro C₁ C₂ k₁ k₂ h₁ h₂ r hr
    have hπ := Submodule.mem_map_of_mem
      (f := (SkeinAlgebra.inclOpens o R (w⁻¹ ^ 2) U).toLinearMap) hr
    rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_smul,
      SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ h₁,
      SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ h₂,
      SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hC'', Submodule.map_span] at hπ
    refine Submodule.span_le.2 ?_ hπ
    rintro _ ⟨_, ⟨D, m, hD, hm, rfl⟩, rfl⟩
    obtain ⟨D₀, k₀, j, hD₀, -, hle, hmc, heq⟩ :=
      exists_isNormalCurve_isSmoothMulticurve_curveClass_eq o R (w⁻¹ ^ 2) hD
    rw [SetLike.mem_coe, AlgHom.toLinearMap_apply,
      SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hD, heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨D₀, k₀, hD₀, lt_of_le_of_lt (show k₀ ≤ m from hle) hm, hmc, rfl⟩)
  exact ⟨C'', a, hC'', ha, hpush hC hC' a hmem, hpush hC' hC _ hmem'⟩

end Skein
