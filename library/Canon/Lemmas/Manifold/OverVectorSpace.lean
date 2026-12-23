/-
A manifold without boundary over any model, charted over the model vector space.
-/
import Canon.Manifold.ModelChange
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Manifolds without boundary, charted over the model vector space

A manifold `M` over a model with corners `I : ModelWithCorners 𝕜 E H` all of whose points are
interior points can be charted over the vector space `E` itself: every chart is followed by `I`,
which is a partial homeomorphism from the part of `H` that it sends to the interior of its range
onto that interior (`Manifold.interiorModel I`).  The result, `Manifold.OverVectorSpace I M`, is
a manifold over `𝓘(𝕜, E)` of the same class, and the identity map is a diffeomorphism.

The tangent spaces of `M` and of `OverVectorSpace I M` at a point are the same space `E`, and
the differential of the identity map is the identity.  Hence an orientation of `M` is an
orientation of `OverVectorSpace I M`, with the same values
(`Manifold.OverVectorSpace.orientation`), and the identity map preserves orientation.  Nothing is
assumed on the universes of `E` and `H`.

## Main definitions and results

* `Manifold.interiorModel I`: the model with corners as a partial homeomorphism `H → E`.
* `Manifold.OverVectorSpace I M`, with its instance `IsManifold 𝓘(𝕜, E) n` and
  `Manifold.OverVectorSpace.diffeomorph`.
* `Manifold.OverVectorSpace.orientation`, `Manifold.OverVectorSpace.preserves_equiv`.
-/

open Set Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)

/-- The model with corners `I`, as a partial homeomorphism from the model space to the model
vector space: it is defined at the points that `I` sends to the interior of its range, and its
target is that interior. -/
def interiorModel : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ hx := hx
  map_target' y hy := by
    change I (I.symm y) ∈ interior (range I)
    rwa [I.right_inv (interior_subset hy)]
  left_inv' x _ := I.left_inv x
  right_inv' _ hy := I.right_inv (interior_subset hy)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuous_symm.continuousOn

/-- `interiorModel I` is the map `I`. -/
@[simp] theorem interiorModel_apply (x : H) : interiorModel I x = I x :=
  rfl

/-- The inverse of `interiorModel I` is the map `I.symm`. -/
@[simp] theorem interiorModel_symm_apply (y : E) : (interiorModel I).symm y = I.symm y :=
  rfl

/-- `interiorModel I` is `Cⁿ` from the model `I` to the model vector space. -/
theorem contMDiffOn_interiorModel (n : WithTop ℕ∞) :
    ContMDiffOn I 𝓘(𝕜, E) n (interiorModel I) (interiorModel I).source :=
  contMDiffOn_of_model_eq (U := univ) (Φ := id) (interiorModel I).continuousOn
    contDiff_id.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse of `interiorModel I` is `Cⁿ` from the model vector space to the model `I`. -/
theorem contMDiffOn_interiorModel_symm (n : WithTop ℕ∞) :
    ContMDiffOn 𝓘(𝕜, E) I n (interiorModel I).symm (interiorModel I).target :=
  contMDiffOn_of_model_eq (U := univ) (Φ := id) (interiorModel I).symm.continuousOn
    contDiff_id.contDiffOn (subset_univ _) fun _ hy => (interiorModel I).right_inv hy

/-- On a manifold without boundary, the preferred chart at a point sends it into the domain of
`interiorModel I`. -/
theorem chartAt_mem_source_interiorModel (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] (x : M) : chartAt H x x ∈ (interiorModel I).source :=
  BoundarylessManifold.isInteriorPoint (I := I) (x := x)

/-- A manifold without boundary over the model `I`, charted instead over the model vector space
`E`: each chart is followed by `I`. -/
abbrev OverVectorSpace (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] : Type _ :=
  ModelChange (interiorModel I) M (chartAt_mem_source_interiorModel I M)

namespace OverVectorSpace

variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]

/-- A `Cⁿ` manifold without boundary over the model `I`, charted over the model vector space `E`, is
a `Cⁿ` manifold over `𝓘(𝕜, E)`. -/
instance instIsManifold {n : WithTop ℕ∞} [IsManifold I n M] :
    IsManifold 𝓘(𝕜, E) n (OverVectorSpace I M) :=
  ModelChange.isManifold I 𝓘(𝕜, E) (contMDiffOn_interiorModel I n)
    (contMDiffOn_interiorModel_symm I n) M _

/-- The identity of `M`, as a diffeomorphism onto `OverVectorSpace I M`. -/
def diffeomorph (n : WithTop ℕ∞) [IsManifold I n M] :
    M ≃ₘ^n⟮I, 𝓘(𝕜, E)⟯ OverVectorSpace I M :=
  ModelChange.diffeomorph I 𝓘(𝕜, E) (contMDiffOn_interiorModel I n)
    (contMDiffOn_interiorModel_symm I n) M _

end OverVectorSpace

end Field


section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M] [IsManifold I 1 M]

namespace OverVectorSpace

/-- The derivative of a change of coordinates between preferred charts of `OverVectorSpace I M`,
at the base point of the first chart, is that of the same change of coordinates of `M`: the
charts differ by `I`, and the image of the point is interior to the range of `I`. -/
theorem tangentCoordChange_eq (x x₀ : M) :
    tangentCoordChange 𝓘(ℝ, E) (ModelChange.equiv (interiorModel I) M
        (chartAt_mem_source_interiorModel I M) x) (ModelChange.equiv (interiorModel I) M
        (chartAt_mem_source_interiorModel I M) x₀) (ModelChange.equiv (interiorModel I) M
        (chartAt_mem_source_interiorModel I M) x) = tangentCoordChange I x x₀ x := by
  have hint : range I ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  rw [tangentCoordChange_def, tangentCoordChange_def, fderivWithin_of_mem_nhds hint,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- The orientation of `OverVectorSpace I M` with the same values as the orientation `o` of `M`:
the tangent spaces of the two manifolds at a point are the same space `E`. -/
def orientation (o : Orientation I M) : Orientation 𝓘(ℝ, E) (OverVectorSpace I M) where
  toFun x := o.toFun ((ModelChange.equiv (interiorModel I) M
    (chartAt_mem_source_interiorModel I M)).symm x)
  locally_const x₀ := by
    filter_upwards [o.locally_const ((ModelChange.equiv (interiorModel I) M
      (chartAt_mem_source_interiorModel I M)).symm x₀)] with x hx
    obtain ⟨A, hA, h⟩ := hx
    exact ⟨A, fun v => (hA v).trans (congrArg (fun L : E →L[ℝ] E => L v)
      (tangentCoordChange_eq (I := I) (M := M) x x₀).symm), h⟩

/-- The identity map from `M` to `OverVectorSpace I M` preserves orientation: its differential
at every point is the identity of `E`. -/
theorem preserves_equiv (o : Orientation I M) :
    o.Preserves (orientation o) (ModelChange.equiv (interiorModel I) M
      (chartAt_mem_source_interiorModel I M)) := by
  intro x
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (ModelChange.equiv (interiorModel I) M
      (chartAt_mem_source_interiorModel I M)) x :=
    (diffeomorph I M 1).mdifferentiable one_ne_zero x
  refine ⟨LinearEquiv.refl ℝ (TangentSpace I x), fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    have h : fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, E) x (ModelChange.equiv (interiorModel I) M
        (chartAt_mem_source_interiorModel I M))) (range I) (extChartAt I x x) =
        fderivWithin ℝ id (range I) (extChartAt I x x) := by
      refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
        exact (extChartAt I x).right_inv hz
      · exact (extChartAt I x).right_inv (mem_extChartAt_target x)
    rw [h, fderivWithin_id (I.uniqueDiffOn _ (extChartAt_target_subset_range x
      (mem_extChartAt_target x)))]
    rfl
  · show _root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr rfl)
      (_root_.Orientation.map (Fin (finrank ℝ E)) (LinearEquiv.refl ℝ (TangentSpace I x))
        (o.toFun x)) = o.toFun x
    simp only [finCongr_refl, _root_.Orientation.reindex_refl, _root_.Orientation.map_refl]
    rfl

end OverVectorSpace

end Real

end Manifold
