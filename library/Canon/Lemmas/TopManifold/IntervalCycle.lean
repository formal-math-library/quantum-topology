/-
The identity simplex of the unit interval as a relative cycle.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.ChainSupport

/-!
# The identity simplex of the unit interval

The standard homeomorphism of the standard `1`-simplex with the unit interval `I` is a singular
simplex of `I` whose two faces are the end points.  Its chain is a cycle modulo the end points
and its class generates `H_1(I, ∂I; R)`.  With real coefficients, every chain that is a cycle
modulo the end points in the class of this simplex has coefficients, on the simplices that do
not lie in the end points, whose absolute values add up to at least `1`: the linear functional
`τ ↦ χ(τ(1)) - χ(τ(0))`, with `χ` the indicator function of the end point `1`, vanishes on
boundaries and on the simplices in the end points, has absolute value at most `1` on every
simplex, and takes the value `1` on the identity simplex.

## Main results

* `TopManifold.isCycle_unitIntervalSimplex`, `TopManifold.span_ofSimplex_unitIntervalSimplex`:
  the identity simplex is a cycle modulo the end points whose class generates `H_1(I, ∂I; R)`.
* `AlgebraicTopology.exists_linearMap_sub_vertex`: the coboundary of a function on the points,
  as a functional on `1`-chains.
* `TopManifold.one_le_sum_abs_of_cycleClass_eq_unitIntervalSimplex`: the lower bound.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial Set Topology

universe u v

namespace TopManifold

/-- The identity simplex of the unit interval: the singular `1`-simplex given by the standard
homeomorphism of the standard `1`-simplex with the unit interval, which sends the vertices `0`
and `1` to the end points `0` and `1`. -/
noncomputable def unitIntervalSimplex : C(stdSimplex ℝ (Fin 2), unitInterval) :=
  ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The identity simplex of the unit interval sends the vertex `0` of the standard simplex to the
end point `0`. -/
theorem unitIntervalSimplex_vertex_zero : unitIntervalSimplex (stdSimplex.vertex 0) = 0 :=
  stdSimplexHomeomorphUnitInterval_zero

/-- The identity simplex of the unit interval sends the vertex `1` of the standard simplex to the
end point `1`. -/
theorem unitIntervalSimplex_vertex_one : unitIntervalSimplex (stdSimplex.vertex 1) = 1 :=
  stdSimplexHomeomorphUnitInterval_one

/-- The identity simplex of the unit interval sends each of its two faces into the boundary of the
unit interval. -/
theorem unitIntervalSimplex_stdFace_mem (i : Fin 2) (x : stdSimplex ℝ (Fin 1)) :
    unitIntervalSimplex (stdFace i x) ∈ boundary 1 unitInterval := by
  rw [stdFace_zero_apply, boundary_unitInterval]
  fin_cases i
  · exact Or.inr unitIntervalSimplex_vertex_one
  · exact Or.inl unitIntervalSimplex_vertex_zero

variable (R : Type v) [CommRing R]

/-- The chain of the identity simplex of the unit interval is a cycle modulo the end points. -/
theorem isCycle_unitIntervalSimplex :
    IsCycle R (relativeChainComplex R (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _)) 1
      (((toRelativeChainComplex R (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _)).f 1).hom
        (singularChainComplexB.ofSimplex R 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _))) :=
  isCycle_toRelativeChainComplex_ofSimplex R univ (boundary 1 unitInterval) (subset_univ _) 0
    unitIntervalSimplex (fun _ => mem_univ _) unitIntervalSimplex_stdFace_mem

/-- The class of the identity simplex generates `H_1(I, ∂I; R)`. -/
theorem span_ofSimplex_unitIntervalSimplex :
    Submodule.span R {relativeHomology.ofSimplex R (univ : Set unitInterval)
      (boundary 1 unitInterval) (subset_univ _) 1 unitIntervalSimplex} = ⊤ := by
  obtain ⟨b, hb, hgen⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{0, v} R 0
  have hemb : IsEmbedding unitIntervalSimplex := stdSimplexHomeomorphUnitInterval.isEmbedding
  have hrange : range unitIntervalSimplex = univ :=
    stdSimplexHomeomorphUnitInterval.surjective.range_eq
  have hbij := hgen unitIntervalSimplex hemb (by rw [hrange]; exact Filter.univ_mem)
  have hx : unitIntervalSimplex b ∈ (boundary 1 unitInterval)ᶜ := by
    rw [boundary_unitInterval]
    rintro (h0 | h1)
    · rw [← unitIntervalSimplex_vertex_zero] at h0
      have := stdSimplexHomeomorphUnitInterval.injective h0
      exact hb 1 (by rw [this]; simp [stdSimplex.vertex])
    · rw [mem_singleton_iff, ← unitIntervalSimplex_vertex_one] at h1
      have := stdSimplexHomeomorphUnitInterval.injective h1
      exact hb 0 (by rw [this]; simp [stdSimplex.vertex])
  refine LinearMap.span_singleton_eq_top_of_apply _
    (bijective_map_id_unitInterval R ⟨_, hx⟩ 1).1 ?_
  rw [relativeHomology.map_ofSimplex R (subset_univ _) 1 (ContinuousMap.id unitInterval)
    (subset_univ _) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨_, hx⟩) unitIntervalSimplex
    (fun _ => mem_univ _) (isCycle_unitIntervalSimplex R), ContinuousMap.id_comp]
  exact (span_singleton_eq_top_iff_bijective_smul hbij _).2 hbij

end TopManifold

namespace AlgebraicTopology

/-- The coboundary of a real function `χ` on the points of a space, as a linear functional on
the real singular `1`-chains: it has the value `χ(τ(1)) - χ(τ(0))` on the chain of a singular
`1`-simplex `τ`, and it vanishes on the boundaries of `2`-chains. -/
theorem exists_linearMap_sub_vertex {X : Type u} [TopologicalSpace X] (χ : X → ℝ) :
    ∃ φ : (singularChainComplexB ℝ X).X 1 →ₗ[ℝ] ℝ,
      (∀ τ : C(stdSimplex ℝ (Fin 2), X), φ (singularChainComplexB.ofSimplex ℝ 1 τ) =
        χ (τ (stdSimplex.vertex 1)) - χ (τ (stdSimplex.vertex 0))) ∧
      ∀ e : (singularChainComplexB ℝ X).X 2,
        φ (((singularChainComplexB ℝ X).d 2 1).hom e) = 0 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_ofSimplex ℝ 0 (X := X) (N := ℝ)
    fun p => χ (p (stdSimplex.vertex 0))
  refine ⟨ε ∘ₗ ((singularChainComplexB ℝ X).d 1 0).hom, fun τ => ?_, fun e => ?_⟩
  · rw [LinearMap.comp_apply, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two, map_add,
      map_zsmul, map_zsmul, hε, hε, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      stdFace_zero_apply, stdFace_zero_apply]
    simp [sub_eq_add_neg]
  · rw [LinearMap.comp_apply]
    have h := congrArg (fun f => f.hom e) ((singularChainComplexB ℝ X).d_comp_d 2 1 0)
    have h' : ((singularChainComplexB ℝ X).d 1 0).hom
        (((singularChainComplexB ℝ X).d 2 1).hom e) = 0 := h
    rw [h', map_zero]

end AlgebraicTopology

namespace TopManifold

/-- A continuous map from a preconnected space to the unit interval with values in the end
points is constant. -/
theorem eq_of_forall_mem_boundary_unitInterval {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] (τ : C(Z, unitInterval)) (hτ : ∀ t, τ t ∈ boundary 1 unitInterval)
    (a b : Z) : τ a = τ b := by
  have key : ∀ a b : Z, τ a = 0 → τ b = 1 → False := by
    intro a b ha hb
    have hcont : Continuous fun t => ((τ t : unitInterval) : ℝ) :=
      continuous_subtype_val.comp τ.continuous
    have hmem : (1 / 2 : ℝ) ∈ Icc ((τ a : unitInterval) : ℝ) ((τ b : unitInterval) : ℝ) := by
      rw [ha, hb]
      norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hcont hmem
    replace ht : ((τ t : unitInterval) : ℝ) = 1 / 2 := ht
    have h01 := hτ t
    rw [boundary_unitInterval] at h01
    rcases h01 with h0 | h1
    · rw [h0] at ht
      norm_num at ht
    · rw [mem_singleton_iff] at h1
      rw [h1] at ht
      norm_num at ht
  have ha := hτ a
  have hb := hτ b
  rw [boundary_unitInterval] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]
  · exact (key a b ha hb).elim
  · exact (key b a hb ha).elim
  · rw [mem_singleton_iff] at ha hb
    rw [ha, hb]

open Classical in
/-- **The lower bound for the identity simplex.**  Let `c` be a real singular `1`-chain of the
unit interval which is a cycle modulo the end points and whose class in `H_1(I, ∂I; ℝ)` is the
class of the identity simplex.  Then the absolute values of the coefficients of `c` on the
singular simplices that do not lie in the end points add up to at least `1`. -/
theorem one_le_sum_abs_of_cycleClass_eq_unitIntervalSimplex
    (c : (singularChainComplexB ℝ (univ : Set unitInterval)).X 1)
    (hc : IsCycle ℝ (relativeChainComplex ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _)) 1
      (((toRelativeChainComplex ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _)).f 1).hom c))
    (hcc : cycleClass ℝ (relativeChainComplex ℝ (univ : Set unitInterval)
        (boundary 1 unitInterval) (subset_univ _)) 1
        (((toRelativeChainComplex ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
          (subset_univ _)).f 1).hom c) =
      cycleClass ℝ (relativeChainComplex ℝ (univ : Set unitInterval)
        (boundary 1 unitInterval) (subset_univ _)) 1
        (((toRelativeChainComplex ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
          (subset_univ _)).f 1).hom
          (singularChainComplexB.ofSimplex ℝ 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)))) :
    1 ≤ (singularChainLinearEquivFinsupp ℝ (univ : Set unitInterval) 1 c).sum fun σ r =>
      if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set unitInterval)) (op ⦋1⦌) σ t :
        (univ : Set unitInterval)) : unitInterval) ∈ boundary 1 unitInterval then 0 else |r| := by
  obtain ⟨φ, hφ, hφd⟩ := exists_linearMap_sub_vertex
    (fun x : (univ : Set unitInterval) => if (x : unitInterval) = 1 then (1 : ℝ) else 0)
  -- the functional vanishes on the simplices in the end points
  have hφB : ∀ τ : C(stdSimplex ℝ (Fin 2), (univ : Set unitInterval)),
      (∀ t, ((τ t : (univ : Set unitInterval)) : unitInterval) ∈ boundary 1 unitInterval) →
      φ (singularChainComplexB.ofSimplex ℝ 1 τ) = 0 := by
    intro τ hτ
    have e := eq_of_forall_mem_boundary_unitInterval
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set unitInterval), unitInterval)).comp
        τ) hτ (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    have e' : ((τ (stdSimplex.vertex 1) : (univ : Set unitInterval)) : unitInterval) =
        ((τ (stdSimplex.vertex 0) : (univ : Set unitInterval)) : unitInterval) := e
    rw [hφ, e', sub_self]
  -- and has absolute value at most one on every simplex
  have hφ1 : ∀ τ : C(stdSimplex ℝ (Fin 2), (univ : Set unitInterval)),
      |φ (singularChainComplexB.ofSimplex ℝ 1 τ)| ≤ 1 := by
    intro τ
    rw [hφ]
    split_ifs <;> norm_num
  -- its value on the chain
  obtain ⟨e, b, heb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ 1 (univ : Set unitInterval)
    (boundary 1 unitInterval) (subset_univ _) c _ hc (isCycle_unitIntervalSimplex ℝ) hcc
  have hb : φ (((inclusionChainMap ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
      (subset_univ _)).f 1).hom b) = 0 := by
    rw [linearMap_singularChain_eq_sum ℝ 1 φ]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    beta_reduce
    rw [hφB _ (forall_mem_of_mem_support_inclusionChainMap ℝ 1 _ _ _ b σ hσ), smul_zero]
  have h1 : φ c = 1 := by
    have hc' : c = singularChainComplexB.ofSimplex ℝ 1
          (corestrict unitIntervalSimplex univ fun _ => mem_univ _) +
        (((singularChainComplexB ℝ (univ : Set unitInterval)).d 2 1).hom e +
          ((inclusionChainMap ℝ (univ : Set unitInterval) (boundary 1 unitInterval)
            (subset_univ _)).f 1).hom b) := by
      rw [← heb]
      abel
    rw [hc', map_add, map_add, hφd, hb, hφ]
    have v1 : ((corestrict unitIntervalSimplex univ (fun _ => mem_univ _)
        (stdSimplex.vertex 1) : (univ : Set unitInterval)) : unitInterval) = 1 :=
      unitIntervalSimplex_vertex_one
    have v0 : ((corestrict unitIntervalSimplex univ (fun _ => mem_univ _)
        (stdSimplex.vertex 0) : (univ : Set unitInterval)) : unitInterval) = 0 :=
      unitIntervalSimplex_vertex_zero
    rw [v1, v0]
    simp
  rw [← h1, linearMap_singularChain_eq_sum ℝ 1 φ c]
  refine Finset.sum_le_sum fun σ _ => ?_
  beta_reduce
  split_ifs with hσ
  · rw [hφB _ hσ, smul_zero]
  · calc (singularChainLinearEquivFinsupp ℝ (univ : Set unitInterval) 1 c) σ •
          φ (singularChainComplexB.ofSimplex ℝ 1
            (TopCat.toSSetObjEquiv (TopCat.of (univ : Set unitInterval)) (op ⦋1⦌) σ))
        ≤ |(singularChainLinearEquivFinsupp ℝ (univ : Set unitInterval) 1 c) σ| *
          |φ (singularChainComplexB.ofSimplex ℝ 1
            (TopCat.toSSetObjEquiv (TopCat.of (univ : Set unitInterval)) (op ⦋1⦌) σ))| := by
          rw [smul_eq_mul, ← abs_mul]
          exact le_abs_self _
      _ ≤ |(singularChainLinearEquivFinsupp ℝ (univ : Set unitInterval) 1 c) σ| * 1 :=
          mul_le_mul_of_nonneg_left (hφ1 _) (abs_nonneg _)
      _ = |(singularChainLinearEquivFinsupp ℝ (univ : Set unitInterval) 1 c) σ| := mul_one _

end TopManifold
