/-
Functions which vanish on parts of the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Functions with given zeros on the boundary

## Main results

* `Manifold.exists_contMDiff_boundary_coordinate`: a nonnegative function that vanishes on the
  boundary alone, and which is the first coordinate of a chart near finitely many points.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]

/-- There is a nonnegative function which vanishes on the boundary alone, and which near finitely
many given points is the first coordinate of the chart. -/
theorem exists_contMDiff_boundary_coordinate {T : Set S} (hT : T.Finite) :
    ∃ r : S → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ p, 0 ≤ r p) ∧
      (∀ p, r p = 0 → p ∈ (𝓡∂ n).boundary S) ∧
      ∀ b ∈ T, r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ n) b p 0 := by
  classical
  have hx0 (b p : S) : 0 ≤ extChartAt (𝓡∂ n) b p 0 := ((chartAt (EuclideanHalfSpace n) b) p).2
  have hχ (b : S) : ∃ χ : SmoothBumpFunction (𝓡∂ n) b, tsupport χ ⊆ (T \ {b})ᶜ := by
    obtain ⟨χ, -, h⟩ := (SmoothBumpFunction.nhds_basis_tsupport b (I := 𝓡∂ n)).mem_iff.1
      ((hT.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (show b ∈ (T \ {b})ᶜ from fun h => h.2 rfl))
    exact ⟨χ, h⟩
  choose χ hχ using hχ
  let u (b p : S) : ℝ := 1 - χ b p * (1 - extChartAt (𝓡∂ n) b p 0)
  have hu (b : S) : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (u b) := by
    refine contMDiff_const.sub ((χ b).contMDiff_smul (g := fun p => 1 - extChartAt (𝓡∂ n) b p 0) ?_)
    exact contMDiffOn_const.sub ((EuclideanSpace.proj (0 : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  have hu0 (b p : S) : 0 ≤ u b p := by
    have h1 := (χ b).nonneg (x := p)
    have h2 := (χ b).le_one (x := p)
    have := mul_nonneg h1 (hx0 b p)
    simp only [u]
    linarith
  refine ⟨fun p => ∏ b ∈ hT.toFinset, u b p, contMDiff_finsetProd fun b _ => hu b,
    fun p => Finset.prod_nonneg fun b _ => hu0 b p, fun p hp => ?_, fun b hb => ?_⟩
  · obtain ⟨b, -, h⟩ := Finset.prod_eq_zero_iff.1 hp
    have h1 := (χ b).nonneg (x := p)
    have h2 := (χ b).le_one (x := p)
    have h3 := mul_nonneg h1 (hx0 b p)
    simp only [u] at h
    have h4 : χ b p = 1 := by linarith
    have h5 : extChartAt (𝓡∂ n) b p 0 = 0 := by
      rw [h4] at h
      linarith
    exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero ((χ b).support_subset_source
      (by rw [mem_support, h4]; exact one_ne_zero))).2 h5
  · have h1 : ∀ᶠ p in 𝓝 b, ∀ b' ∈ hT.toFinset, b' ≠ b → χ b' p = 0 := by
      refine (Finset.eventually_all _).2 fun b' _ => ?_
      by_cases h : b' = b
      · exact Eventually.of_forall fun p h' => absurd h h'
      · filter_upwards [(isClosed_tsupport (χ b')).isOpen_compl.mem_nhds
          fun h' => hχ b' h' ⟨hb, fun h'' => h h''.symm⟩] with p hp _
        exact image_eq_zero_of_notMem_tsupport hp
    filter_upwards [h1, (χ b).eventuallyEq_one] with p hp hp1
    rw [Finset.prod_eq_single_of_mem b (hT.mem_toFinset.2 hb) fun b' hb' h => by
      simp only [u, hp b' hb' h, zero_mul, sub_zero]]
    simp only [u, hp1, Pi.one_apply, one_mul, sub_sub_cancel]

end Manifold
