import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The inverse of a smooth coframe

* `Manifold.IsSmoothCoframeAt`: a family of linear maps of the tangent spaces into a vector space is
  smooth at a point.
* `Manifold.IsSmoothFrameAt`: a family of linear maps of a vector space into the tangent spaces is
  smooth at a point.
* `Manifold.exists_coordChange_equiv`: a change of coordinates of tangent vectors as an equivalence.
* `Manifold.inTangentCoordinates_mfderiv_eq`: a differential read in the charts at two points.
* `Manifold.IsSmoothCoframeAt.comp_mfderiv`: the pull-back of a smooth coframe is smooth.
* `Manifold.IsSmoothCoframeAt.inverse`: the inverse of an invertible smooth coframe is a smooth
  frame.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family of linear maps of the tangent spaces into a vector space is smooth at a point. -/
def IsSmoothCoframeAt (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (Φ : M → E →L[ℝ] P)
    (x : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, E →L[ℝ] P) ∞ (fun y => (Φ y).comp (tangentCoordChange I x y y)) x

/-- A family of linear maps of a vector space into the tangent spaces is smooth at a point. -/
def IsSmoothFrameAt (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (Ψ : M → P →L[ℝ] E)
    (x : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, P →L[ℝ] E) ∞ (fun y => (tangentCoordChange I y x y).comp (Ψ y)) x

/-- A change of coordinates of tangent vectors as an equivalence. -/
theorem exists_coordChange_equiv {x y : M} (hy : y ∈ (extChartAt I x).source) :
    ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = tangentCoordChange I x y y ∧
      (B.symm : E →L[ℝ] E) = tangentCoordChange I y x y :=
  ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x y y) (tangentCoordChange I y x y)
    (fun _ => (tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩).trans
      (tangentCoordChange_self hy))
    (fun _ => (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩,
      mem_extChartAt_source y⟩).trans (tangentCoordChange_self (mem_extChartAt_source y))),
    rfl, rfl⟩

/-- A differential read in the charts at two points. -/
theorem inTangentCoordinates_mfderiv_eq (g : M → N) {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hgy : g y ∈ (extChartAt J (g x)).source) :
    inTangentCoordinates I J id g (mfderiv I J g) x y =
      (tangentCoordChange J (g y) (g x) (g y)).comp
        ((show E →L[ℝ] E' from mfderiv I J g y).comp (tangentCoordChange I x y y)) :=
  inTangentCoordinates_eq id g _ (by simpa using hy) (by simpa using hgy)

/-- The pull-back of a smooth coframe is smooth. -/
theorem IsSmoothCoframeAt.comp_mfderiv {Φ : N → E' →L[ℝ] P} {g : M → N} {x : M}
    (hΦ : IsSmoothCoframeAt J Φ (g x)) (hg : ContMDiffAt I J ∞ g x) :
    IsSmoothCoframeAt I
      (fun y => (Φ (g y)).comp (show E →L[ℝ] E' from mfderiv I J g y)) x := by
  refine ((hΦ.comp x hg).clm_comp (hg.mfderiv_const (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (g x))] with y hy hgy
  obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := J) hgy
  rw [inTangentCoordinates_mfderiv_eq g hy hgy]
  ext v
  show Φ (g y) ((show E →L[ℝ] E' from mfderiv I J g y) (tangentCoordChange I x y y v)) =
    Φ (g y) (tangentCoordChange J (g x) (g y) (g y) (tangentCoordChange J (g y) (g x) (g y) _))
  rw [← hB, ← hB']
  exact congrArg _ (B.apply_symm_apply _).symm

/-- The inverse of an invertible smooth coframe is a smooth frame. -/
theorem IsSmoothCoframeAt.inverse [CompleteSpace E] {Φ : M → E →L[ℝ] P} {x : M}
    (hΦ : IsSmoothCoframeAt I Φ x) (h : ∀ᶠ y in 𝓝 x, (Φ y).IsInvertible) :
    IsSmoothFrameAt I (fun y => (Φ y).inverse) x := by
  have key : ∀ᶠ y in 𝓝 x, ((Φ y).comp (tangentCoordChange I x y y)).IsInvertible ∧
      ((Φ y).comp (tangentCoordChange I x y y)).inverse =
        (tangentCoordChange I y x y).comp (Φ y).inverse := by
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x] with y ⟨e, he⟩ hy
    obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hy
    rw [← he, ← hB, ← hB', ContinuousLinearEquiv.comp_coe, ContinuousLinearMap.inverse_equiv,
      ContinuousLinearMap.inverse_equiv]
    exact ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨e, he⟩ := key.self_of_nhds.1
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      ((Φ x).comp (tangentCoordChange I x x x)) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  unfold IsSmoothCoframeAt at hΦ
  refine (ContDiffAt.comp_contMDiffAt (x := x)
    (f := fun y => (Φ y).comp (tangentCoordChange I x y y)) hi hΦ).congr_of_eventuallyEq ?_
  filter_upwards [key] with y hy
  exact hy.2.symm

end Manifold

end
