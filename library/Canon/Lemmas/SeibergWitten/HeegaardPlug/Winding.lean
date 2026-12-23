/-
The complex time of a three-manifold with a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Core

/-!
# The complex time

* `SeibergWitten.HeegaardPlug.Plug.exists_winding`: the exponential of the complex time of the
  ellipsoid extends to the manifold with a plug.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T}

/-- The exponential of the complex time of the ellipsoid extends to the manifold with a plug. -/
theorem Plug.exists_winding [T2Space M] [CompactSpace X] (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (P : Plug o ι a b c μ β) : ∃ W : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W ∧
      (∀ x ∈ core β P.outer, W x = exp (2 * π / T * (P.time x * I))) ∧
      ∀ x ∈ P.outer.source, W (P.outer x) = E.winding x := by
  classical
  let W (x : M) : ℂ := if x ∈ core β P.outer then exp (2 * π / T * (P.time x * I)) else
    E.winding (P.outer.symm x)
  have h1 (x : M) (hx : x ∈ core β P.outer) : W x = exp (2 * π / T * (P.time x * I)) := if_pos hx
  have h2 (x : X) (hx : x ∈ P.outer.source) : W (P.outer x) = E.winding x := by
    by_cases h : P.outer x ∈ core β P.outer
    · obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx h
      rw [h1 _ h, P.time_outer p hp, hβ.apply p (hβ.cylinder_subset hs hs1 hp.1), E.winding_line,
        E.height_eq_zero, ofReal_zero, zero_add]
      refine (norm_add_le _ _).trans_lt ?_
      have h3 := mem_closedBall_zero_iff.1 hp.1.1
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      norm_num
      nlinarith [norm_nonneg p.1]
    · exact (if_neg h).trans (congrArg E.winding (P.outer.left_inv hx))
  refine ⟨W, fun x => ?_, h1, h2⟩
  by_cases hx : x ∈ P.outer.target
  · have h3 := P.isSmoothChart_outer.contMDiffOn_symm.contMDiffAt (P.outer.open_target.mem_nhds hx)
    refine ((E.contMDiff_winding.contMDiffAt (x := P.outer.symm x)).comp x h3).congr_of_eventuallyEq
      ?_
    filter_upwards [P.outer.open_target.mem_nhds hx] with y hy
    exact (congrArg W (P.outer.right_inv hy)).symm.trans (h2 _ (P.outer.map_target hy))
  · have h3 : ContDiff ℝ ∞ fun t : ℝ => exp (2 * π / T * (t * I)) :=
      (contDiff_const.mul (ofRealCLM.contDiff.mul contDiff_const)).cexp
    refine (h3.contMDiff.contMDiffAt.comp x P.contMDiff_time.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [P.core_mem_nhds (hβ.cylinder_subset hs hs1) hx] with y hy using h1 y hy

end SeibergWitten.HeegaardPlug
