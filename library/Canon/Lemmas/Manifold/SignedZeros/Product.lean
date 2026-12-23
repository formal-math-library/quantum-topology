/-
Oriented families of charts of products and of Riemann surfaces.
-/
import Canon.Lemmas.Manifold.SignedZeros.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Oriented charts of surfaces and products

The charts of a Riemann surface, the identity of a vector space and products of oriented families
of charts are oriented.

## Main results

* `SignedZeros.isOrientedAtlas_chartAt`: Riemann surfaces.
* `SignedZeros.isOrientedAtlas_refl`: vector spaces.
* `SignedZeros.IsOrientedAtlas.prod`: products.
-/

open Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SignedZeros

variable {X X' E E' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The identity of a vector space is an oriented family of charts. -/
theorem isOrientedAtlas_refl : IsOrientedAtlas fun _ : E => OpenPartialHomeomorph.refl E where
  mem_source x := mem_univ x
  contDiffAt _ _ := contDiffAt_id
  det_pos {x y z} _ _ := by
    change 0 < (fderiv ℝ (fun p : E => p) z).det
    rw [fderiv_fun_id]
    exact zero_lt_one.trans_eq LinearMap.det_id.symm

/-- Products of oriented families of charts are oriented. -/
theorem IsOrientedAtlas.prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {κ : X → OpenPartialHomeomorph X E} {κ' : X' → OpenPartialHomeomorph X' E'}
    (hκ : IsOrientedAtlas κ) (hκ' : IsOrientedAtlas κ') :
    IsOrientedAtlas fun r : X × X' => (κ r.1).prod (κ' r.2) where
  mem_source r := ⟨hκ.mem_source r.1, hκ'.mem_source r.2⟩
  contDiffAt {x y z} hx hy := (hκ.contDiffAt hx.1 hy.1).prodMap (hκ'.contDiffAt hx.2 hy.2)
  det_pos {x y z} hx hy := by
    have h1 := ((hκ.contDiffAt hx.1 hy.1).differentiableAt (n := ∞) (by simp)).hasFDerivAt
    have h2 := ((hκ'.contDiffAt hx.2 hy.2).differentiableAt (n := ∞) (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.prodMap (p := (κ x.1 z.1, κ' x.2 z.2)) h1 h2
    refine (mul_pos (hκ.det_pos hx.1 hy.1) (hκ'.det_pos hx.2 hy.2)).trans_eq ?_
    refine Eq.trans ?_ (congrArg ContinuousLinearMap.det h3.fderiv).symm
    exact (LinearMap.det_prodMap _ _).symm

/-- The charts of a Riemann surface are oriented. -/
theorem isOrientedAtlas_chartAt {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] : IsOrientedAtlas fun z : D => chartAt ℂ z := by
  have hc : ∀ {x y z : D}, z ∈ (chartAt ℂ x).source → z ∈ (chartAt ℂ y).source →
      ContDiffAt ℂ ω (chartAt ℂ y ∘ (chartAt ℂ x).symm) (chartAt ℂ x z) := by
    intro x y z hx hy
    have h : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ)).compatible
      (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ y)).1
    have h1 : ContDiffOn ℂ ω (chartAt ℂ y ∘ (chartAt ℂ x).symm)
        ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source := by simpa using h
    refine h1.contDiffAt (((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).open_source.mem_nhds ?_)
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(chartAt ℂ x).map_source hx, by rwa [mem_preimage, (chartAt ℂ x).left_inv hx]⟩
  refine ⟨fun x => mem_chart_source ℂ x, fun {x y z} hx hy => ?_, fun {x y z} hx hy => ?_⟩
  · exact ((hc hx hy).restrict_scalars ℝ).of_le le_top
  · have h1 := ((hc hx hy).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hc hy hx).differentiableAt (by simp)).hasFDerivAt
    have h3 : (chartAt ℂ y ∘ (chartAt ℂ x).symm) (chartAt ℂ x z) = chartAt ℂ y z := by
      rw [Function.comp_apply, (chartAt ℂ x).left_inv hx]
    rw [← h3] at h2
    have h4 : id =ᶠ[𝓝 (chartAt ℂ x z)]
        (chartAt ℂ x ∘ (chartAt ℂ y).symm) ∘ (chartAt ℂ y ∘ (chartAt ℂ x).symm) := by
      refine Filter.EventuallyEq.trans ?_ (comp_symm_eventuallyEq (chartAt ℂ x) hx hy)
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hx)] with p hp
        using ((chartAt ℂ x).right_inv hp).symm
    have h5 := ((h2.comp _ h1).congr_of_eventuallyEq h4).unique (hasFDerivAt_id _)
    rw [(h1.restrictScalars ℝ).fderiv]
    change 0 < LinearMap.det ((fderiv ℂ _ _).toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
      Complex.normSq_pos]
    intro h0
    have h6 := DFunLike.congr_fun h5 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h6
    rw [show fderiv ℂ (chartAt ℂ y ∘ (chartAt ℂ x).symm) (chartAt ℂ x z) 1 = 0 from h0,
      map_zero] at h6
    exact zero_ne_one h6

end SignedZeros
