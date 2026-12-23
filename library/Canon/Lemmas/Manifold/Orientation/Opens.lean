/-
Restriction of an orientation of a manifold to an open subset.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Orientations of open subsets

An open subset `U` of a manifold `M` is a manifold whose preferred charts are the restrictions of
those of `M`.  Consequently the differential of the inclusion `U → M` is the identity of the model
vector space, the derivatives of the coordinate changes of `U` are those of `M`, and an
orientation of `M` restricts to an orientation of `U`.

## Main results

* `Manifold.mfderiv_opens_subtype_val`: the differential of the inclusion is the identity.
* `Manifold.tangentCoordChange_opens`: coordinate changes of `U` have the derivatives of those
  of `M`.
* `Manifold.Orientation.restrictOpens`: the restriction of an orientation to an open subset.
* `Manifold.Orientation.restrictOpens_preserves`: the inclusion preserves orientation.
* `Manifold.Orientation.eq_restrictOpens_of_preserves`: the restriction is the only orientation of
  `U` with that property.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The extended chart of an open subset at `x`, evaluated at `z`, is the extended chart of the
ambient manifold at the underlying points. -/
theorem extChartAt_opens_apply (U : TopologicalSpace.Opens M) (x z : U) :
    extChartAt I x z = extChartAt I (x : M) (z : M) := rfl

/-- Near the image of `x`, the inverse of the extended chart of an open subset at `x` is the
inverse of the extended chart of the ambient manifold. -/
theorem extChartAt_opens_symm_eventuallyEq (U : TopologicalSpace.Opens M) (x : U) :
    ∀ᶠ q in 𝓝 (extChartAt I (x : M) (x : M)),
      (((extChartAt I x).symm q : U) : M) = (extChartAt I (x : M)).symm q := by
  have h1 := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := H) U (x := x)
  have h2 : I.symm (extChartAt I (x : M) (x : M)) = chartAt H (x : M) (x : M) := by
    simp [extChartAt]
  have h3 : ContinuousAt I.symm (extChartAt I (x : M) (x : M)) := I.continuous_symm.continuousAt
  rw [← h2] at h1
  filter_upwards [h3.eventually h1] with q hq
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, ModelWithCorners.toPartialEquiv_coe_symm,
    Function.comp_apply]
  exact hq.symm

/-- The differential of the inclusion of an open subset into the manifold is the identity of the
model vector space. -/
theorem mfderiv_opens_subtype_val (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv]
  have hp : extChartAt I x x = extChartAt I (x : M) (x : M) := rfl
  rw [hp]
  have hev : ∀ᶠ q in 𝓝[Set.range I] (extChartAt I (x : M) (x : M)),
      writtenInExtChartAt I I x (Subtype.val : U → M) q = id q := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_opens_symm_eventuallyEq (I := I) U x),
      extChartAt_target_mem_nhdsWithin (I := I) (x : M)] with q hq hqt
    simp only [writtenInExtChartAt, Function.comp_apply, id]
    rw [hq]
    exact (extChartAt I (x : M)).right_inv hqt
  have hself : writtenInExtChartAt I I x (Subtype.val : U → M) (extChartAt I (x : M) (x : M)) =
      id (extChartAt I (x : M) (x : M)) := by
    simp only [writtenInExtChartAt, Function.comp_apply, id]
    have h1 : ((extChartAt I x).symm (extChartAt I (x : M) (x : M)) : U) = x :=
      (extChartAt I x).left_inv (mem_extChartAt_source x)
    rw [h1]
  rw [Filter.EventuallyEq.fderivWithin_eq hev hself]
  exact fderivWithin_id (I.uniqueDiffWithinAt_image)

variable [IsManifold I 1 M]

/-- The derivative of the change of coordinates between two preferred charts of an open subset
is that of the ambient manifold. -/
theorem tangentCoordChange_opens (U : TopologicalSpace.Opens M) (x x₀ : U) :
    tangentCoordChange I x x₀ x = tangentCoordChange I (x : M) (x₀ : M) (x : M) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hp : extChartAt I x x = extChartAt I (x : M) (x : M) := rfl
  rw [hp]
  have hev : ∀ᶠ q in 𝓝 (extChartAt I (x : M) (x : M)),
      (extChartAt I x₀ ∘ (extChartAt I x).symm) q =
        (extChartAt I (x₀ : M) ∘ (extChartAt I (x : M)).symm) q := by
    filter_upwards [extChartAt_opens_symm_eventuallyEq (I := I) U x] with q hq
    simp only [Function.comp_apply]
    rw [extChartAt_opens_apply, hq]
  exact Filter.EventuallyEq.fderivWithin_eq (nhdsWithin_le_nhds hev) hev.self_of_nhds

/-- Transporting an orientation along the identity does nothing. -/
theorem Orientation.map_refl_apply {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : _root_.Orientation ℝ V ι) :
    _root_.Orientation.map ι (LinearEquiv.refl ℝ V) w = w := by
  rw [_root_.Orientation.map_refl]
  rfl

/-- The restriction of an orientation of a manifold to an open subset: each tangent space of the
open subset is the tangent space of the manifold at the same point, with the same orientation. -/
def Orientation.restrictOpens (o : Orientation I M) (U : TopologicalSpace.Opens M) :
    Orientation I U where
  toFun x := o.toFun (x : M)
  locally_const x₀ := by
    have h := continuous_subtype_val.continuousAt.eventually (o.locally_const (x₀ : M))
    filter_upwards [h] with x hx
    obtain ⟨A, hA, hAo⟩ := hx
    refine ⟨A, fun v => ?_, hAo⟩
    rw [tangentCoordChange_opens]
    exact hA v

/-- The restricted orientation at a point is the orientation of the manifold at that point. -/
theorem Orientation.restrictOpens_toFun (o : Orientation I M) (U : TopologicalSpace.Opens M)
    (x : U) : (o.restrictOpens U).toFun x = o.toFun (x : M) := rfl

/-- The inclusion of an open subset preserves orientation when the open subset carries the
restricted orientation. -/
theorem Orientation.restrictOpens_preserves (o : Orientation I M) (U : TopologicalSpace.Opens M) :
    (o.restrictOpens U).Preserves o (Subtype.val : U → M) := by
  rw [Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_opens_subtype_val]
    rfl
  · exact Orientation.map_refl_apply (V := E) (o.toFun (x : M))

/-- The restricted orientation is the only orientation of an open subset for which the inclusion
preserves orientation. -/
theorem Orientation.eq_restrictOpens_of_preserves {o : Orientation I M}
    {U : TopologicalSpace.Opens M} {oU : Orientation I U}
    (h : oU.Preserves o (Subtype.val : U → M)) : oU = o.restrictOpens U := by
  rw [Orientation.preserves_iff] at h
  cases oU with
  | mk f hf =>
    have hfo : ∀ x : U, f x = o.toFun (x : M) := by
      intro x
      obtain ⟨A, hA, hAo⟩ := h x
      have hA' : A = LinearEquiv.refl ℝ E := by
        apply LinearEquiv.ext
        intro v
        rw [hA v, mfderiv_opens_subtype_val]
        rfl
      rw [hA'] at hAo
      exact (Orientation.map_refl_apply (V := E) (f x)).symm.trans hAo
    have hff : f = fun x : U => o.toFun (x : M) := funext hfo
    subst hff
    rfl

end Manifold
