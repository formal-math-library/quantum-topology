/-
Injectivity of the model arcs of the closed half-plane, and the half-plane as a generalized
marked surface.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc
import Canon.Lemmas.Topology.RestrictEmbedding
import Canon.Skein.GeneralizedMarkedSurface
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Embedded arcs of the closed half-plane

Facts about the model curves of the closed half-plane which are needed to see that they do not
cross themselves or one another, for tests about links in generalized marked surfaces.

## Main results

* `Manifold.HalfPlane.injective_semicircle`, `injective_boundarySegment`: the half circle and
  the boundary segment from `south` to `north` are injective.
* `Manifold.HalfPlane.center a ha`: the centre `(a, 0)` of the round circle, which does not lie
  on the circle.
* `Manifold.injective_mfderiv_sumElim_inl`, `injective_mfderiv_sumElim_inr`: the differential
  of a map of a disjoint union at a point of one summand is injective when the differential of
  the map of that summand is.
* `Skein.PointedSurface.halfPlane`: the closed half-plane, with its standard
  orientation, as a generalized marked surface for a finite set of points.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold

section Sum

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace H' N]

/-- The differential of a map of a disjoint union at a point of the first summand is injective
when the differential of the map of the first summand is. -/
theorem injective_mfderiv_sumElim_inl {f : M → N} {g : M' → N} (c : M)
    (hfg : MDifferentiableAt I I' (Sum.elim f g) (Sum.inl c))
    (h : Function.Injective (mfderiv I I' f c)) :
    Function.Injective (mfderiv I I' (Sum.elim f g) (Sum.inl c)) := by
  have hinl := hasMFDerivAt_inl (I := I) (M := M) (M' := M') (q := c) (p := Sum.inl c)
  have h1 : mfderiv I I' (Sum.elim f g ∘ @Sum.inl M M') c =
      (mfderiv I I' (Sum.elim f g) (Sum.inl c)).comp (mfderiv I I (@Sum.inl M M') c) :=
    mfderiv_comp c hfg hinl.mdifferentiableAt
  have h2 : (Sum.elim f g ∘ @Sum.inl M M') = f := rfl
  rw [h2, hinl.mfderiv] at h1
  intro v w hvw
  refine h ?_
  rw [h1]
  exact hvw

/-- The differential of a map of a disjoint union at a point of the second summand is injective
when the differential of the map of the second summand is. -/
theorem injective_mfderiv_sumElim_inr {f : M → N} {g : M' → N} (c : M')
    (hfg : MDifferentiableAt I I' (Sum.elim f g) (Sum.inr c))
    (h : Function.Injective (mfderiv I I' g c)) :
    Function.Injective (mfderiv I I' (Sum.elim f g) (Sum.inr c)) := by
  have hinr := hasMFDerivAt_inr (I := I) (M := M) (M' := M') (q' := c) (p := Sum.inr c)
  have h1 : mfderiv I I' (Sum.elim f g ∘ @Sum.inr M M') c =
      (mfderiv I I' (Sum.elim f g) (Sum.inr c)).comp (mfderiv I I (@Sum.inr M M') c) :=
    mfderiv_comp c hfg hinr.mdifferentiableAt
  have h2 : (Sum.elim f g ∘ @Sum.inr M M') = g := rfl
  rw [h2, hinr.mfderiv] at h1
  intro v w hvw
  refine h ?_
  rw [h1]
  exact hvw

end Sum

namespace HalfPlane

/-- The half circle from `south` to `north` is injective. -/
theorem injective_semicircle : Function.Injective semicircle := by
  intro s t hst
  have h := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) hst
  change semicirclePath s 1 = semicirclePath t 1 at h
  rw [semicirclePath_apply_one, semicirclePath_apply_one, neg_inj] at h
  have hpi := Real.pi_pos
  have hs : π * (s : ℝ) ∈ Icc 0 π := ⟨mul_nonneg hpi.le s.2.1, by nlinarith [s.2.2]⟩
  have ht : π * (t : ℝ) ∈ Icc 0 π := ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩
  exact Subtype.ext (mul_left_cancel₀ hpi.ne' (Real.injOn_cos hs ht h))

/-- The boundary segment from `south` to `north` is injective. -/
theorem injective_boundarySegment : Function.Injective boundarySegment := by
  intro s t hst
  have h := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) hst
  change boundaryPath s 1 = boundaryPath t 1 at h
  simp only [boundaryPath, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h
  exact Subtype.ext (by linarith)

/-- The points of the boundary segment are on the boundary line. -/
theorem boundarySegment_mem_boundary (t : Icc (0 : ℝ) 1) :
    boundarySegment t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  exact boundaryPath_apply_zero t

/-- The centre `(a, 0)`, `1 ≤ a`, of the round circle of radius one in the closed half-plane. -/
noncomputable def center (a : ℝ) (ha : 1 ≤ a) : EuclideanHalfSpace 2 :=
  disc a ha ⟨0, by simp⟩

/-- The centre of a round circle does not lie on the circle. -/
theorem roundCircle_ne_center (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    roundCircle a ha z ≠ center a ha := fun h =>
  z.coe_ne_zero (injective_shift a (congrArg Subtype.val h))

/-- For `1 < a` the centre of the round circle is not on the boundary line. -/
theorem center_notMem_boundary {a : ℝ} (ha : 1 < a) :
    center a ha.le ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change shift a (0 : ℂ) 0 ≠ 0
  rw [shift_apply_zero]
  simp only [Complex.zero_re, zero_add]
  linarith

end HalfPlane

end Manifold

namespace Skein.PointedSurface

open Manifold Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- The closed half-plane with its standard orientation, as a generalized marked surface for a
finite set of points. -/
noncomputable def halfPlane {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite) :
    PointedSurface (EuclideanHalfSpace 2) :=
  ⟨Manifold.Orientation.ofModel (𝓡∂ 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation, hfin.toFinset⟩

/-- The marked points of the half-plane as a generalized marked surface are the given points. -/
theorem mem_marked_halfPlane {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite)
    (p : EuclideanHalfSpace 2) : p ∈ (halfPlane hfin).marked ↔ p ∈ B :=
  hfin.mem_toFinset

/-- The set of marked points of the half-plane as a generalized marked surface is the given
set. -/
theorem coe_marked_halfPlane {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite) :
    ((halfPlane hfin).marked : Set (EuclideanHalfSpace 2)) = B :=
  hfin.coe_toFinset

end Skein.PointedSurface
