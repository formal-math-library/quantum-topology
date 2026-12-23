/-
A set of small dimension is not a coordinate hyperplane of a chart with values in a half-space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.HalfSpaceChartShift

/-!
# Sets of small dimension are not coordinate hyperplanes

Let `C` be a subset of a space `W` with a chart `φ` that takes its values in the half-space of
`ℝⁿ⁺¹`, and suppose that `C` has a continuous injective map to a real vector space of dimension
less than `n`: for `n = 3` a set that can be drawn in the plane, such as an annulus.  Then `C` is
not the zero set of a coordinate of `φ`, other than the first, around any of its points: such a
zero set contains a ball of dimension `n`, which has no continuous injective map to a space of
smaller dimension, by invariance of dimension.

* `Manifold.not_forall_mem_iff_coord_eq_zero`: the statement.
-/

open Set Topology Module
open scoped Manifold

namespace Manifold

variable {n : ℕ} {W : Type*} [TopologicalSpace W] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A set `C` with a continuous injective map to a real vector space of dimension less than `n`
is not, in the source of a chart `φ` with values in the half-space of `ℝⁿ⁺¹` around one of its
points, the set of the points where a coordinate of `φ` other than the first vanishes. -/
theorem not_forall_mem_iff_coord_eq_zero (hF : finrank ℝ F < n) {C : Set W} {Γ : W → F}
    (hΓ : ContinuousOn Γ C) (hinj : InjOn Γ C)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace (n + 1))) {x : W} (hx : x ∈ φ.source)
    (hxC : x ∈ C) {i : Fin (n + 1)} (hi : i ≠ 0) :
    ¬ ∀ y ∈ φ.source, y ∈ C ↔ (φ y).1 i = 0 := by
  intro h
  -- a point of the set that the chart sends to the interior of the half-space
  obtain ⟨x', hx', -, hlt, heq⟩ := exists_mem_source_coord_lt φ hx 0 Filter.univ_mem
  have hpos : 0 < (φ x').1 0 := lt_of_le_of_lt (φ x).2 hlt
  have hzi : (φ x').1 i = 0 := (heq i hi).trans ((h x hx).1 hxC)
  -- the points of the hyperplane near it, indexed by the vectors `v` of `ℝⁿ⁺¹`
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanHalfSpace (n + 1) := fun v =>
    (𝓡∂ (n + 1)).symm ((φ x').1 + v - v i • EuclideanSpace.single i (1 : ℝ))
  have hg : Continuous g := (𝓡∂ (n + 1)).continuous_symm.comp (by fun_prop)
  have hgval : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), 0 < (φ x').1 0 + v 0 →
      (g v).1 = (φ x').1 + v - v i • EuclideanSpace.single i (1 : ℝ) := by
    intro v hv
    refine (𝓡∂ (n + 1)).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ ((φ x').1 + v - v i • EuclideanSpace.single i (1 : ℝ)) 0
    simp [hi.symm, hv.le]
  have hg0 : g 0 = φ x' := by
    have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := rfl
    change (𝓡∂ (n + 1)).symm ((φ x').1 + 0 - (0 : EuclideanSpace ℝ (Fin (n + 1))) i •
      EuclideanSpace.single i (1 : ℝ)) = φ x'
    rw [h0, zero_smul, add_zero, sub_zero]
    exact (𝓡∂ (n + 1)).left_inv (φ x')
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {v | 0 < (φ x').1 0 + v 0} ∩ g ⁻¹' φ.target
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop)).inter (φ.open_target.preimage hg)
  have hU0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < (φ x').1 0 + (0 : EuclideanSpace ℝ (Fin (n + 1))) 0
      simpa using hpos
    · change g 0 ∈ φ.target
      rw [hg0]
      exact φ.map_source hx'
  -- these points lie in the set
  have hmem : ∀ v ∈ U, φ.symm (g v) ∈ C := by
    intro v hv
    rw [h _ (φ.map_target hv.2), φ.right_inv hv.2, hgval v hv.1]
    simp [hzi]
  -- a continuous injective map from an open set of `ℝⁿ⁺¹` to `F × ℝ`
  let f : EuclideanSpace ℝ (Fin (n + 1)) → F × ℝ := fun v => (Γ (φ.symm (g v)), v i)
  have hf : ContinuousOn f U := by
    refine ContinuousOn.prodMk ?_ (by fun_prop)
    exact hΓ.comp (φ.continuousOn_symm.comp hg.continuousOn fun v hv => hv.2) hmem
  have hfinj : InjOn f U := by
    intro v hv v' hv' hvv'
    have h1 : Γ (φ.symm (g v)) = Γ (φ.symm (g v')) := congrArg Prod.fst hvv'
    have h2 : v i = v' i := congrArg Prod.snd hvv'
    have h3 : g v = g v' := φ.symm.injOn hv.2 hv'.2 (hinj (hmem v hv) (hmem v' hv') h1)
    have h4 := congrArg Subtype.val h3
    rw [hgval v hv.1, hgval v' hv'.1, h2] at h4
    exact add_left_cancel (sub_left_injective h4)
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hUo ⟨0, hU0⟩ hf hfinj
  rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self] at hle
  omega

end Manifold
