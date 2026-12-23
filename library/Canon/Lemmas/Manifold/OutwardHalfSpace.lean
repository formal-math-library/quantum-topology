import Canon.Manifold.SpinBoundary
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Orientation

/-!
# Outward vectors of manifolds modelled on a half-space

For a manifold `W` modelled on the closed half-space `{y | 0 ≤ y 0}` of `ℝ^m`, a tangent vector
at a boundary point points outward exactly when its first coordinate, in the preferred chart,
is negative, and the differential of a map into the boundary takes values in the hyperplane of
the vectors with first coordinate zero.  So a basis of the tangent space of the boundary
extends, by an outward vector in front, to a basis of the tangent space of `W`, and two such
extensions have the same orientation.

## Main statements

* `Module.Basis.orientation_eq_of_forall_ne`: two bases that agree off one index have the same
  orientation when a linear functional that vanishes on the common vectors is negative on the
  two remaining ones.
* `Manifold.isOutwardPointing_iff_apply_zero_neg`: the outward vectors are those with negative
  first coordinate.
* `Manifold.mfderiv_apply_zero_eq_zero`: the differential of a map into the boundary has first
  coordinate zero.
* `Manifold.exists_basis_isOutwardPointing`: a basis of the tangent space of the boundary
  extends to a basis with an outward vector in front.
-/

open scoped Manifold ContDiff
open Module Set

/-- The determinant, with respect to a basis, of the basis with one vector replaced is the
coordinate of the new vector along the replaced one. -/
theorem Module.Basis.det_update_self {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (e : Basis ι ℝ V) (k : ι) (x : V) :
    e.det (Function.update e k x) = e.coord k x := by
  have h : e.det.toMultilinearMap.toLinearMap e k = e.coord k := by
    refine e.ext fun i => ?_
    rw [MultilinearMap.toLinearMap_apply]
    rcases eq_or_ne i k with rfl | hik
    · rw [Function.update_eq_self, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
      exact e.det_self
    · rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hik.symm]
      exact e.det.map_eq_zero_of_eq _ (by simp [hik]) hik.symm
  exact DFunLike.congr_fun h x

/-- Two bases that agree off one index have the same orientation as soon as a linear functional
that vanishes on the common vectors is negative on the two remaining ones. -/
theorem Module.Basis.orientation_eq_of_forall_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V] (c c' : Basis ι ℝ V) (k : ι)
    (h : ∀ i, i ≠ k → c i = c' i) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, i ≠ k → ℓ (c' i) = 0)
    (hc : ℓ (c k) < 0) (hc' : ℓ (c' k) < 0) : c.orientation = c'.orientation := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  have hupd : (c : ι → V) = Function.update c' k (c k) := by
    funext i
    rcases eq_or_ne i k with rfl | hik
    · rw [Function.update_self]
    · rw [Function.update_of_ne hik, h i hik]
  rw [hupd, Basis.det_update_self, Basis.coord_apply]
  have hsum : ℓ (c k) = c'.repr (c k) k * ℓ (c' k) := by
    conv_lhs => rw [← c'.sum_repr (c k)]
    rw [map_sum, Finset.sum_eq_single k (fun i _ hik => by rw [map_smul, hℓ i hik, smul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), map_smul, smul_eq_mul]
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg hc'.le]

namespace Manifold

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]

/-- On a manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, a tangent vector at `p`
points outward exactly when `p` is a boundary point and the first coordinate of the vector is
negative. -/
theorem isOutwardPointing_iff_apply_zero_neg (p : W) (v : EuclideanSpace ℝ (Fin m)) :
    IsOutwardPointing (𝓡∂ m) p v ↔ (𝓡∂ m).IsBoundaryPoint p ∧ v 0 < 0 := by
  unfold IsOutwardPointing
  refine and_congr_right fun hp => ?_
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hp
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have hp0 : (extChartAt (𝓡∂ m) p p) 0 = 0 := hp.symm
  change (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    0 < (extChartAt (𝓡∂ m) p p - t • v) 0) ↔ _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hp0, zero_sub]
  constructor
  · rintro ⟨ε, hε, h⟩
    have := h (ε / 2) (by positivity) (by linarith)
    nlinarith
  · intro hv
    exact ⟨1, one_pos, fun t ht _ => by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a map into the boundary of a manifold modelled on the closed
half-space `{y | 0 ≤ y 0}`, at an interior point of the source, takes values in the vectors
with first coordinate zero: read in the charts, the first coordinate of the map is nowhere
negative and vanishes at the point. -/
theorem mfderiv_apply_zero_eq_zero {j : M → W} {x : M} (hj : MDifferentiableAt I (𝓡∂ m) j x)
    (hx : I.IsInteriorPoint x) (hb : (𝓡∂ m).IsBoundaryPoint (j x)) (v : TangentSpace I x) :
    @id (EuclideanSpace ℝ (Fin m)) (mfderiv I (𝓡∂ m) j x v) 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hb
  have hmem : range I ∈ nhds (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hd : DifferentiableAt ℝ (writtenInExtChartAt I (𝓡∂ m) x j) (extChartAt I x x) :=
    ((mdifferentiableAt_iff _ _).1 hj).2.differentiableAt hmem
  rw [hj.mfderiv, fderivWithin_of_mem_nhds hmem]
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin m)
  have hmin : IsLocalMin (fun y => ℓ (writtenInExtChartAt I (𝓡∂ m) x j y)) (extChartAt I x x) := by
    refine Filter.Eventually.of_forall fun y => ?_
    have h0 : ℓ (writtenInExtChartAt I (𝓡∂ m) x j (extChartAt I x x)) = 0 := by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
      exact hb.symm
    change ℓ (writtenInExtChartAt I (𝓡∂ m) x j (extChartAt I x x)) ≤
      ℓ (writtenInExtChartAt I (𝓡∂ m) x j y)
    rw [h0]
    have hr : writtenInExtChartAt I (𝓡∂ m) x j y ∈ range (𝓡∂ m) := by
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans, ModelWithCorners.toPartialEquiv_coe,
        OpenPartialHomeomorph.toFun_eq_coe]
      exact mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at hr
    exact hr
  have h1 := hmin.fderiv_eq_zero
  rw [fderiv_fun_comp _ ℓ.differentiableAt hd, ContinuousLinearMap.fderiv] at h1
  exact DFunLike.congr_fun h1 v

/-- A basis of the tangent space of the boundary extends to a basis of the tangent space of a
manifold modelled on a closed half-space, with an outward vector in front: for a map `j` into
the boundary with injective differential at an interior point `x` of the source, and a basis
`e_1, …, e_n` of the tangent space at `x`, there is a basis `ν, dj e_1, …, dj e_n` of the
tangent space at `j x` whose first vector points outward. -/
theorem exists_basis_isOutwardPointing {j : M → W} {x : M}
    (hj : MDifferentiableAt I (𝓡∂ m) j x) (hx : I.IsInteriorPoint x)
    (hb : (𝓡∂ m).IsBoundaryPoint (j x)) (hinj : Function.Injective (mfderiv I (𝓡∂ m) j x))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x)),
      IsOutwardPointing (𝓡∂ m) (j x) (c (Fin.cast h 0)) ∧
        ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡∂ m) j x (b i) := by
  let ν : TangentSpace (𝓡∂ m) (j x) :=
    (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m))
  let ℓ : TangentSpace (𝓡∂ m) (j x) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin m)).toLinearMap
  have hν : ℓ ν = -1 := by
    change (-EuclideanSpace.single (0 : Fin m) (1 : ℝ) : EuclideanSpace ℝ (Fin m)) 0 = -1
    simp
  let v : Fin (finrank ℝ E + 1) → TangentSpace (𝓡∂ m) (j x) :=
    Fin.cons ν fun i => mfderiv I (𝓡∂ m) j x (b i)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 hinj), fun hmem => ?_⟩
    have hle : Submodule.span ℝ (range fun i => mfderiv I (𝓡∂ m) j x (b i)) ≤
        LinearMap.ker ℓ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mfderiv_apply_zero_eq_zero hj hx hb (b i)
    have h0 : ℓ ν = 0 := hle hmem
    rw [hν] at h0
    norm_num at h0
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) := ⟨Fin.cast h 0⟩
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x)) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hli.comp (Fin.cast h.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
  have hc : ∀ k, c k = v (Fin.cast h.symm k) := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  refine ⟨c, ?_, fun i => ?_⟩
  · refine (isOutwardPointing_iff_apply_zero_neg (j x) _).2 ⟨hb, ?_⟩
    rw [hc]
    change ℓ ν < 0
    rw [hν]
    norm_num
  · rw [hc]
    rfl

end Manifold
