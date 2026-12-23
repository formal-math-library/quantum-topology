/-
Finite families of tori that fill a set: their number.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Families of tori filling a set

Raw facts about finite families of maps `τ i : S¹ × S¹ → X`, used for the boundary tori of
3-manifolds.

* `Manifold3.eq_of_iUnion_range_eq`: two families of continuous maps of the torus into a
  Hausdorff space, each with pairwise disjoint images, whose images have the same union, have the
  same number of members.
* `Manifold3.boundary_euclideanHalfSpace_three`, `Manifold3.not_isCompact_boundary_halfSpace`: the
  boundary of the half-space of dimension three is the plane `x₀ = 0`, which is not compact.
* `Manifold3.planeMap`, `Manifold3.range_planeMap`: a map of the torus onto this plane, which is
  not injective.
-/

namespace Manifold3

section Counting

/-- A nonempty preconnected set covered by finitely many pairwise disjoint closed sets lies in
one of them. -/
theorem exists_subset_of_subset_iUnion_of_isClosed {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {B : Set α} (hB : IsPreconnected B) (hne : B.Nonempty) {U : ι → Set α}
    (hU : ∀ i, IsClosed (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hcov : B ⊆ ⋃ i, U i) : ∃ i, B ⊆ U i := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hy)
  refine ⟨i, ?_⟩
  set V : Set α := ⋃ (j : ι) (_ : j ≠ i), U j with hV
  have hVc : IsClosed V := by
    have : V = ⋃ j ∈ {j : ι | j ≠ i}, U j := rfl
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun j _ => hU j
  have hsub : B ⊆ U i ∪ V := fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hx)
    rcases eq_or_ne j i with h | h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, h, hj⟩)
  have hdisj : B ∩ (U i ∩ V) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, h, hj⟩ := Set.mem_iUnion₂.1 hx.2.2
    exact Set.disjoint_left.1 (hd h) hj hx.2.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hB (U i) V (hU i) hVc hsub hdisj
    with h | h
  · exact h
  · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 (h hy)
    exact absurd hi (Set.disjoint_left.1 (hd hj) hyj)

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The image of the torus under a continuous map into a Hausdorff space is closed. -/
theorem isClosed_range_torus {τ : Circle × Circle → X} (hτ : Continuous τ) :
    IsClosed (Set.range τ) :=
  (isCompact_range hτ).isClosed

/-- The image of the torus under a continuous map is preconnected. -/
theorem isPreconnected_range_torus {Y : Type*} [TopologicalSpace Y] {τ : Circle × Circle → Y}
    (hτ : Continuous τ) : IsPreconnected (Set.range τ) :=
  (isConnected_range hτ).isPreconnected

/-- Given two finite families of continuous maps of the torus into a Hausdorff space, each with
pairwise disjoint images, such that the images of the first lie in the union of the images of the
second, each image of the first family lies in an image of the second. -/
theorem exists_range_subset_range {k k' : ℕ} {τ : Fin k → Circle × Circle → X}
    {τ' : Fin k' → Circle × Circle → X} (hτ : ∀ i, Continuous (τ i))
    (hτ' : ∀ j, Continuous (τ' j))
    (hd' : Pairwise (Function.onFun Disjoint fun j => Set.range (τ' j)))
    (h : ⋃ i, Set.range (τ i) ⊆ ⋃ j, Set.range (τ' j)) (i : Fin k) :
    ∃ j, Set.range (τ i) ⊆ Set.range (τ' j) :=
  exists_subset_of_subset_iUnion_of_isClosed (isPreconnected_range_torus (hτ i))
    (Set.range_nonempty _) (fun j => isClosed_range_torus (hτ' j)) hd'
    ((Set.subset_iUnion (fun i => Set.range (τ i)) i).trans h)

/-- Two finite families of continuous maps of the torus into a Hausdorff space, each with
pairwise disjoint images, whose images have the same union, have the same number of members. -/
theorem eq_of_iUnion_range_eq {k k' : ℕ} {τ : Fin k → Circle × Circle → X}
    {τ' : Fin k' → Circle × Circle → X} (hτ : ∀ i, Continuous (τ i))
    (hτ' : ∀ j, Continuous (τ' j))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (τ i)))
    (hd' : Pairwise (Function.onFun Disjoint fun j => Set.range (τ' j)))
    (h : ⋃ i, Set.range (τ i) = ⋃ j, Set.range (τ' j)) : k = k' := by
  choose f hf using exists_range_subset_range hτ hτ' hd' h.subset
  choose f' hf' using exists_range_subset_range hτ' hτ hd h.symm.subset
  have h1 : ∀ i, f' (f i) = i := fun i => by
    by_contra hne
    have hsub := (hf i).trans (hf' (f i))
    exact Set.disjoint_left.1 (hd hne) (hsub (Set.mem_range_self (1, 1)))
      (Set.mem_range_self (1, 1))
  have h2 : ∀ j, f (f' j) = j := fun j => by
    by_contra hne
    have hsub := (hf' j).trans (hf (f' j))
    exact Set.disjoint_left.1 (hd' hne) (hsub (Set.mem_range_self (1, 1)))
      (Set.mem_range_self (1, 1))
  have e : Fin k ≃ Fin k' := ⟨f, f', h1, h2⟩
  simpa using Fintype.card_congr e

end Counting

section HalfSpace

open scoped Manifold

/-- The boundary of the half-space of dimension three is the plane `x₀ = 0`. -/
theorem boundary_euclideanHalfSpace_three :
    (𝓡∂ 3).boundary (EuclideanHalfSpace 3) = {x | x.val 0 = 0} := by
  ext x
  rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [extChartAt, chartAt_self_eq, eq_comm]

/-- The point `(0, a, b)` of the boundary plane of the half-space. -/
noncomputable def planePoint (a b : ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[0, a, b], by simp⟩

/-- The point `(0, a, b)` lies in the boundary of the half-space. -/
theorem planePoint_mem_boundary (a b : ℝ) :
    planePoint a b ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [boundary_euclideanHalfSpace_three]
  simp [planePoint]

/-- The boundary plane of the half-space of dimension three is not compact. -/
theorem not_isCompact_boundary_halfSpace :
    ¬ IsCompact ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  intro h
  have hc : Continuous fun x : EuclideanHalfSpace 3 => x.val 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
  obtain ⟨x, -, hx⟩ := h.exists_isMaxOn ⟨_, planePoint_mem_boundary 0 0⟩ hc.continuousOn
  have h1 := hx (planePoint_mem_boundary (x.val 1 + 1) 0)
  have h2 : (planePoint (x.val 1 + 1) 0).val 1 = x.val 1 + 1 := by simp [planePoint]
  simp only [Set.mem_ofPred_eq] at h1
  rw [h2] at h1
  linarith

/-- A map of the torus onto the boundary plane of the half-space:
`(u, v) ↦ (0, tan (arg u / 2), tan (arg v / 2))`. -/
noncomputable def planeMap (p : Circle × Circle) : EuclideanHalfSpace 3 :=
  planePoint (Real.tan (Complex.arg p.1 / 2)) (Real.tan (Complex.arg p.2 / 2))

/-- The map `planeMap` is onto the boundary of the half-space. -/
theorem range_planeMap : Set.range planeMap = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => planePoint_mem_boundary _ _) ?_
  rw [boundary_euclideanHalfSpace_three]
  intro x hx
  have key : ∀ a : ℝ, Real.tan (Complex.arg (Circle.exp (2 * Real.arctan a)) / 2) = a := by
    intro a
    rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan a])
      (by linarith [Real.arctan_lt_pi_div_two a])]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  refine ⟨(Circle.exp (2 * Real.arctan (x.val 1)), Circle.exp (2 * Real.arctan (x.val 2))), ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx.symm
  · exact key _
  · exact key _

/-- The map `planeMap` sends `(-1, 1)` and `(1, 1)` to the same point. -/
theorem planeMap_neg_one : planeMap (-1, 1) = planeMap (1, 1) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [planeMap, planePoint]
  · simp [planeMap, planePoint, Real.tan_eq_sin_div_cos]
  · simp [planeMap, planePoint]

end HalfSpace

end Manifold3
