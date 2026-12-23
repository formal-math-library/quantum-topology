/-
A space carrying a flow whose time-one map is a reflection in local coordinates has no
orientable differentiable atlas.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.Orientation.Flow

/-!
# Flows which end in a reflection, in local coordinates

Let `M` be a `C¹` manifold with a continuous flow `Φ`, and let `f : F → M` be a local
homeomorphism from a normed space of the dimension of `M` such that `Φ 1 (f v) = f (L v)` for a
linear map `L` of negative determinant.  If every point of `M` has a neighbourhood homeomorphic
to an open subset of the model vector space, then `M` is not orientable.

The hypotheses on `M` concern its topology alone: the flow, the coordinates `f`, the Euclidean
neighbourhoods.  So the conclusion holds for every `C¹` atlas of the space `M`, whatever its
model with corners.  This is `Manifold.not_isOrientable_of_flow_of_reflection` with the chart
read off the local homeomorphism `f` at the origin, and with the boundary excluded by the
invariance of domain.
-/

open scoped Manifold Topology
open Module Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **A flow that ends in a reflection in local coordinates excludes orientations.**  Let `M` be
a `C¹` manifold of finite dimension in which every point has a neighbourhood homeomorphic to an
open subset of the model vector space, with a continuous flow `Φ` (an action of the additive
group of the reals).  Suppose that `f : F → M` is a local homeomorphism from a normed space of
the same dimension, and that the time-one map of the flow reads `Φ 1 (f v) = f (L v)` for a
linear map `L` of negative determinant.  Then `M` is not orientable. -/
theorem not_isOrientable_of_flow_of_isLocalHomeomorph
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source)
    (Φ : ℝ → M → M) (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = finrank ℝ E) {f : F → M} (hf : IsLocalHomeomorph f) (L : F →L[ℝ] F)
    (hL : L.det < 0) (hfL : ∀ v, Φ 1 (f v) = f (L v)) : ¬ IsOrientableB I M := by
  -- no point of `M` is a boundary point
  have : BoundarylessManifold I M :=
    ⟨fun x => (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).2 (hM x)⟩
  -- the chart around `f 0`: the local inverse of `f`, followed by a linear isomorphism
  obtain ⟨e, he0, rfl⟩ := hf 0
  let Λ : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  let κ : OpenPartialHomeomorph M E := e.symm.transHomeomorph Λ.toHomeomorph
  have hκ : ∀ x, κ x = Λ (e.symm x) := fun _ => rfl
  have hL0 : L 0 ∈ e.source := by rwa [map_zero]
  have hκ0 : κ (e 0) = 0 := by rw [hκ, e.left_inv he0, map_zero]
  -- the linear part of the time-one map in this chart
  let R : E →L[ℝ] E := (Λ : F →L[ℝ] E).comp (L.comp (Λ.symm : E →L[ℝ] F))
  have hR : R.det < 0 := by
    have hdet : R.det = L.det := LinearMap.det_conj (L : F →ₗ[ℝ] F) Λ.toLinearEquiv
    rwa [hdet]
  refine not_isOrientable_of_flow_of_reflection Φ hΦ h0 hadd (e 0) ?_ κ (e.map_source he0) R hR ?_
  · rw [hfL, map_zero]
  · have h1 : ∀ᶠ x in 𝓝 (e 0), x ∈ e.target := e.open_target.mem_nhds (e.map_source he0)
    have h2 : ∀ᶠ x in 𝓝 (e 0), e.symm x ∈ e.source ∩ L ⁻¹' e.source := by
      refine (e.continuousAt_symm (e.map_source he0)).eventually ?_
      rw [e.left_inv he0]
      exact (e.open_source.inter (e.open_source.preimage L.continuous)).mem_nhds ⟨he0, hL0⟩
    filter_upwards [h1, h2] with x hx hx'
    have hx1 : e (e.symm x) = x := e.right_inv hx
    rw [hκ0, zero_add, sub_zero, hκ, hκ, ← hx1, hfL, e.left_inv hx'.2, e.left_inv hx'.1]
    change Λ (L (e.symm x)) = Λ (L (Λ.symm (Λ (e.symm x))))
    rw [Λ.symm_apply_apply]

end Manifold
