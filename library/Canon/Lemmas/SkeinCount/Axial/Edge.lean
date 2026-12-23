/-
Half-spaces over open sets of three-space.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# Half-spaces over open sets

The part of the four-dimensional half-space over an open set `D` of three-space has boundary `D`.

## Main definitions and results

* `SkeinsOnBranes.Axial.halfDomain D`: the part of the half-space.
* `SkeinsOnBranes.Axial.isBoundary_boundaryParam`: two copies of it have two copies of `D` as
  boundary.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Axial

open Flat (edgeLinear edgeLinear_apply edgeLinear_injective)

/-- The projection of the half-space on its edge. -/
def base : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 2, EuclideanSpace.proj 3])

theorem base_edgeLinear (x : EuclideanSpace ℝ (Fin 3)) : base (edgeLinear x) = x := by
  ext k
  fin_cases k <;> simp [base, edgeLinear_apply]

/-- A vector is given by its height and its projection. -/
theorem ext_base {v w : EuclideanSpace ℝ (Fin 4)} (h0 : v 0 = w 0) (h : base v = base w) :
    v = w := by
  have hk (k : Fin 3) := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) h
  ext k
  fin_cases k
  · exact h0
  · simpa [base] using hk 0
  · simpa [base] using hk 1
  · simpa [base] using hk 2

variable (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))

/-- The part of the half-space over `D`. -/
def halfDomain : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨{v | base v.val ∈ D}, D.2.preimage (base.continuous.comp continuous_subtype_val)⟩

variable {D}

/-- The edge. -/
def edge (x : D) : halfDomain D :=
  ⟨Flat.edge x.1, show base (edgeLinear x.1) ∈ D by rw [base_edgeLinear]; exact x.2⟩

theorem contMDiff_edge : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (edge (D := D)) :=
  fun x => contMDiffAt_iff.2
    ⟨((Flat.continuous_edge.comp continuous_subtype_val).subtype_mk _).continuousAt,
      (contMDiffAt_iff.1 ((Flat.contMDiff_edge.comp
        (contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := D))) x)).2⟩

theorem mfderiv_edge (x : D) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) edge x v = edgeLinear v := by
  have h1 := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := halfDomain D)).mdifferentiable
      (by norm_num) (edge x)) (contMDiff_edge.mdifferentiable (by norm_num) x)
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  have h2 := mfderiv_comp x (Flat.contMDiff_edge.mdifferentiable (by norm_num) x.1)
    ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := D)).mdifferentiable (by norm_num) x)
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  have e : ((Subtype.val : halfDomain D → EuclideanHalfSpace 4) ∘ edge) =
      Flat.edge ∘ (Subtype.val : D → EuclideanSpace ℝ (Fin 3)) := rfl
  rw [e] at h1
  exact (DFunLike.congr_fun (h1.symm.trans h2) v).trans (Flat.mfderiv_edge x.1 v)

theorem isBoundaryPoint_iff (v : halfDomain D) :
    (𝓡∂ 4).IsBoundaryPoint v ↔ v.1.val 0 = 0 := by
  have h : (𝓡∂ 4).IsBoundaryPoint v ↔ (𝓡∂ 4).IsBoundaryPoint (v : EuclideanHalfSpace 4) := by
    rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
    rfl
  exact h.trans (Flat.mem_boundary_iff v.1)

theorem range_edge : range edge = (𝓡∂ 4).boundary (halfDomain D) := by
  ext v
  rw [show (v ∈ (𝓡∂ 4).boundary (halfDomain D)) = (𝓡∂ 4).IsBoundaryPoint v from rfl,
    isBoundaryPoint_iff]
  constructor
  · rintro ⟨x, rfl⟩
    show edgeLinear x.1 0 = 0
    rw [edgeLinear_apply]
    rfl
  · intro h
    refine ⟨⟨base v.1.val, v.2⟩, Subtype.ext (Subtype.ext (ext_base ?_ (base_edgeLinear _)))⟩
    rw [h]
    exact congrFun (edgeLinear_apply _) 0

theorem isEmbedding_edge : IsEmbedding (edge (D := D)) :=
  IsEmbedding.of_comp contMDiff_edge.continuous continuous_subtype_val
    (Flat.isEmbedding_edge.comp IsEmbedding.subtypeVal)

variable (D)

/-- The orientation of an open set of three-space. -/
def orientation : Manifold.Orientation (𝓡 3) D :=
  (Manifold.Orientation.euclidean 3).restrictOpens D

/-- Two copies of the part of the half-space. -/
abbrev Chain : Type := halfDomain D ⊕ halfDomain D

/-- Its orientation. -/
def chainOrientation : Manifold.Orientation (𝓡∂ 4) (Chain D) :=
  (Flat.halfOrientation.restrictOpens (halfDomain D)).sum
    (Flat.halfOrientation.restrictOpens (halfDomain D))

variable {D}

/-- The two edges. -/
def boundaryParam : D ⊕ D → Chain D := Sum.map edge edge

theorem contMDiff_boundaryParam : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (boundaryParam (D := D)) :=
  ContMDiff.sumMap contMDiff_edge contMDiff_edge

theorem isBoundary_edge :
    (orientation D).IsBoundary edge (Flat.halfOrientation.restrictOpens (halfDomain D)) := by
  obtain ⟨-, -, -, -, h₄, hor⟩ := Flat.isBoundary_edge
  refine ⟨contMDiff_edge.of_le (by norm_num), isEmbedding_edge, range_edge, fun x v w h => ?_,
    h₄, fun x b c hc0 hci => ?_⟩
  · exact edgeLinear_injective ((mfderiv_edge x v).symm.trans (h.trans (mfderiv_edge x w)))
  · have hbd : (𝓡∂ 4).IsBoundaryPoint (Flat.edge x.1) := by
      have hx : Flat.edge x.1 ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) :=
        Flat.range_edge ▸ mem_range_self x.1
      exact hx
    exact hor x.1 b c
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨hbd, ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2⟩)
      fun i => (hci i).trans ((mfderiv_edge x _).trans (Flat.mfderiv_edge x.1 _).symm)

/-- Two copies of the half-space over `D` have two copies of `D` as boundary. -/
theorem isBoundary_boundaryParam :
    ((orientation D).sum (orientation D)).IsBoundary boundaryParam (chainOrientation D) :=
  Manifold.Orientation.IsBoundary.sumMap isBoundary_edge isBoundary_edge

end SkeinsOnBranes.Axial
