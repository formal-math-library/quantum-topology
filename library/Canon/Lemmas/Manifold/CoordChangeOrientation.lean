/-
Changes of coordinates of the tangent bundle as linear automorphisms of the model vector space,
and their action on orientations.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Changes of tangent coordinates and orientations of the model vector space

At a point `y` in the domains of the preferred charts at `x` and at `x₀`, the change of
coordinates of the tangent bundle `tangentCoordChange I x x₀ y` is a linear automorphism of the
model vector space `E` (`Manifold.coordChangeEquiv`).  These automorphisms satisfy the cocycle
identity, and the way in which `tangentCoordChange I x x₀ y` acts on the orientations of `E` does
not change when `y` moves a little (`Manifold.eventually_map_coordChangeEquiv_eq`).  No dimension
hypothesis is made: when `E` is not finite-dimensional the orientations are indexed by the empty
type and every linear automorphism fixes them.

The file also records that `E` has exactly two orientations indexed by `Fin (finrank ℝ E)`.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The change of coordinates of the tangent bundle from the preferred chart at `x` to the
preferred chart at `x₀`, at a point `y` in the domains of both charts, as a linear automorphism
of the model vector space. -/
def coordChangeEquiv {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) : E ≃ₗ[ℝ] E where
  toFun v := tangentCoordChange I x x₀ y v
  map_add' v w := map_add (tangentCoordChange I x x₀ y) v w
  map_smul' c v := map_smul (tangentCoordChange I x x₀ y) c v
  invFun v := tangentCoordChange I x₀ x y v
  left_inv v := by
    have h : y ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source ∩ (extChartAt I x).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hy, hy₀⟩, hy⟩
    change tangentCoordChange I x₀ x y (tangentCoordChange I x x₀ y v) = v
    rw [tangentCoordChange_comp h, tangentCoordChange_self h.2]
  right_inv v := by
    have h : y ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hy₀, hy⟩, hy₀⟩
    change tangentCoordChange I x x₀ y (tangentCoordChange I x₀ x y v) = v
    rw [tangentCoordChange_comp h, tangentCoordChange_self h.2]

/-- The linear automorphism `coordChangeEquiv` acts on a vector `v` as the change of coordinates
`tangentCoordChange I x x₀ y`. -/
theorem coordChangeEquiv_apply {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) (v : E) :
    coordChangeEquiv (I := I) hy hy₀ v = tangentCoordChange I x x₀ y v := rfl

/-- A linear equivalence of the model vector space with the values of a change of coordinates of
the tangent bundle is that change of coordinates. -/
theorem eq_coordChangeEquiv {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) {A : E ≃ₗ[ℝ] E}
    (hA : ∀ v, A v = tangentCoordChange I x x₀ y v) : A = coordChangeEquiv (I := I) hy hy₀ :=
  LinearEquiv.ext hA

/-- The cocycle identity for the changes of coordinates of the tangent bundle. -/
theorem coordChangeEquiv_trans {x x₁ x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₁ : y ∈ (chartAt H x₁).source) (hy₀ : y ∈ (chartAt H x₀).source) :
    (coordChangeEquiv (I := I) hy hy₁).trans (coordChangeEquiv (I := I) hy₁ hy₀) =
      coordChangeEquiv (I := I) hy hy₀ := by
  refine LinearEquiv.ext fun v => ?_
  have h : y ∈ (extChartAt I x).source ∩ (extChartAt I x₁).source ∩ (extChartAt I x₀).source := by
    simp only [extChartAt_source]
    exact ⟨⟨hy, hy₁⟩, hy₀⟩
  exact tangentCoordChange_comp h

/-- The change of coordinates from a chart to itself is the identity. -/
theorem coordChangeEquiv_self {x y : M} (hy : y ∈ (chartAt H x).source) :
    coordChangeEquiv (I := I) hy hy = LinearEquiv.refl ℝ E := by
  refine LinearEquiv.ext fun v => ?_
  have h : y ∈ (extChartAt I x).source := by
    simp only [extChartAt_source]
    exact hy
  exact tangentCoordChange_self h

/-- The way in which the change of coordinates between two preferred charts acts on the
orientations of the model vector space is locally constant in the point at which the change of
coordinates is taken. -/
theorem eventually_map_coordChangeEquiv_eq {x x₀ y : M} (hy : y ∈ (chartAt H x).source)
    (hy₀ : y ∈ (chartAt H x₀).source) :
    ∀ᶠ y' in 𝓝 y, ∃ (hy' : y' ∈ (chartAt H x).source) (hy₀' : y' ∈ (chartAt H x₀).source),
      ∀ ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        _root_.Orientation.map (Fin (finrank ℝ E)) (coordChangeEquiv (I := I) hy' hy₀') ω =
          _root_.Orientation.map (Fin (finrank ℝ E)) (coordChangeEquiv (I := I) hy hy₀) ω := by
  by_cases hfin : FiniteDimensional ℝ E
  · have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := by simp
    filter_upwards [eventually_det_tangentCoordChange_mul_pos (I := I) hy hy₀,
      (chartAt H x).open_source.mem_nhds hy, (chartAt H x₀).open_source.mem_nhds hy₀]
      with y' hdet hy' hy₀'
    refine ⟨hy', hy₀', fun ω => ?_⟩
    have h1 : LinearMap.det ((coordChangeEquiv (I := I) hy' hy₀' : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        (tangentCoordChange I x x₀ y').det := rfl
    have h2 : LinearMap.det ((coordChangeEquiv (I := I) hy hy₀ : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        (tangentCoordChange I x x₀ y).det := rfl
    rcases mul_pos_iff.1 hdet with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [(_root_.Orientation.map_eq_iff_det_pos ω _ hcard).2 (h1 ▸ ha),
        (_root_.Orientation.map_eq_iff_det_pos ω _ hcard).2 (h2 ▸ hb)]
    · rw [(_root_.Orientation.map_eq_neg_iff_det_neg ω _ hcard).2 (h1 ▸ ha),
        (_root_.Orientation.map_eq_neg_iff_det_neg ω _ hcard).2 (h2 ▸ hb)]
  · have h0 : finrank ℝ E = 0 := finrank_of_infinite_dimensional hfin
    have : IsEmpty (Fin (finrank ℝ E)) := by rw [h0]; infer_instance
    filter_upwards [(chartAt H x).open_source.mem_nhds hy,
      (chartAt H x₀).open_source.mem_nhds hy₀] with y' hy' hy₀'
    refine ⟨hy', hy₀', fun ω => ?_⟩
    rw [_root_.Orientation.map_of_isEmpty, _root_.Orientation.map_of_isEmpty]

/-- The model vector space has at most two orientations indexed by `Fin (finrank ℝ E)`: any two
are equal or opposite.  No dimension hypothesis is made. -/
theorem orientation_fin_finrank_eq_or_eq_neg (V : Type*) [AddCommGroup V] [Module ℝ V]
    (w w' : _root_.Orientation ℝ V (Fin (finrank ℝ V))) : w = w' ∨ w = -w' := by
  by_cases hfin : FiniteDimensional ℝ V
  · exact _root_.Orientation.eq_or_eq_neg w w' (by simp)
  · have h0 : finrank ℝ V = 0 := finrank_of_infinite_dimensional hfin
    have : IsEmpty (Fin (finrank ℝ V)) := by rw [h0]; infer_instance
    rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty w with rfl | rfl <;>
      rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty w' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr
        (neg_neg (positiveOrientation : _root_.Orientation ℝ V (Fin (finrank ℝ V)))).symm
    · exact Or.inr rfl
    · exact Or.inl rfl

end Manifold
