/-
The first two Betti numbers of the four-manifolds `S¹ × S³` and `S¹ × S¹ × S²` over a field.
-/
import Canon.Lemmas.SingularHomology.CircleProductRank
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Betti numbers of products of circles and spheres

Over a field `k` the numbers `b₀, b₁, b₂` are `1, 1, 0` for `S¹ × S³` and `1, 2, 2` for
`S¹ × (S¹ × S²)`.

## Main results

* `SingularHomology.finrank_homology_circle_prod`: the count for a product with the unit circle
  of the complex numbers.
* `SingularHomology.finrank_homology_circle_prod_sphereThree`,
  `SingularHomology.finrank_homology_circle_prod_circle_prod_sphereTwo`: the numbers.
-/

open CategoryTheory AlgebraicTopology Module

noncomputable section

namespace SingularHomology

variable (k : Type) [Field k]

/-- **The Betti numbers of a product with the unit circle.**  The dimension of the homology of
`S¹ × X` in degree `n + 1` is the sum of those of `X` in the degrees `n + 1` and `n`. -/
theorem finrank_homology_circle_prod (X : Type) [TopologicalSpace X] (n : ℕ)
    [∀ i, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj (TopCat.of X))] :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
        (ModuleCat.of k k)).obj (TopCat.of (Circle × X))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj (ModuleCat.of k k)).obj
          (TopCat.of (Circle × X))) =
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
            (ModuleCat.of k k)).obj (TopCat.of X)) +
          finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
            (TopCat.of X)) := by
  let h : Circle × X ≃ₜ X × UnitAddCircle :=
    (Homeomorph.prodComm Circle X).trans
      ((Homeomorph.refl X).prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm)
  let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of k k) (n + 1) h
  exact ⟨@Module.Finite.equiv _ _ _ _ _ _ _ _
      (finite_homology_prod_circle_and_finrank_le (ModuleCat.of k k) X n).1 e.symm,
    e.finrank_eq.trans (finrank_homology_prod_circle (ModuleCat.of k k) X n)⟩

/-- The zeroth homology of a path-connected space over a field is a line. -/
theorem finite_homology_zero_and_finrank_eq_one (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) = 1 :=
  ⟨Module.Finite.equiv
      (singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of k k) X).symm,
    (singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of k k) X).finrank_eq.trans
      (finrank_self k)⟩

/-- A sphere of positive dimension `d` has homology over a field in the degrees `0` and `d`
only, a line in each. -/
theorem finite_homology_sphere_and_finrank_eq {d : ℕ} (hd : d ≠ 0) (i : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) =
          if i = 0 ∨ i = d then 1 else 0 := by
  by_cases h : i = 0 ∨ i = d
  · obtain ⟨e⟩ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} k) i).obj
        (ModuleCat.of k k)).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) ≃ₗ[k] k) := by
      rcases h with rfl | rfl
      · exact nonempty_singularHomology_zero_sphere_linearEquiv (ModuleCat.of k k) hd
      · exact nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of k k) hd
    exact ⟨Module.Finite.equiv e.symm, by rw [if_pos h, e.finrank_eq, finrank_self]⟩
  · have := subsingleton_singularHomology_sphere (M := ModuleCat.of k k)
      (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
    exact ⟨inferInstance, by rw [if_neg h, finrank_zero_of_subsingleton]⟩

/-- `S¹ × Sᵈ` has finite-dimensional homology. -/
theorem finite_homology_circle_prod_sphere {d : ℕ} (hd : d ≠ 0) (i : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.lt_succ_of_le (Nat.pos_of_ne_zero hd)) 0 zero_le_one)
  have := fun i => (finite_homology_sphere_and_finrank_eq k hd i).1
  cases i with
  | zero => exact (finite_homology_zero_and_finrank_eq_one k _).1
  | succ n => exact (finrank_homology_circle_prod k _ n).1

/-- The Betti numbers `1, 1, 0` of `S¹ × S³`. -/
theorem finrank_homology_circle_prod_sphereThree :
    finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))) = 1 ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))) = 1 ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))) = 0 := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have := fun i => (finite_homology_sphere_and_finrank_eq k (d := 3) (by decide) i).1
  have h := fun i => (finite_homology_sphere_and_finrank_eq k (d := 3) (by decide) i).2
  refine ⟨(finite_homology_zero_and_finrank_eq_one k _).2, ?_, ?_⟩
  · rw [(finrank_homology_circle_prod k _ 0).2, h, h]
    norm_num
  · rw [(finrank_homology_circle_prod k _ 1).2, h, h]
    norm_num

/-- The Betti numbers `1, 2, 2` of `S¹ × (S¹ × S²)`. -/
theorem finrank_homology_circle_prod_circle_prod_sphereTwo :
    finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))) =
          1 ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))) =
          2 ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))) =
          2 := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  have := fun i => (finite_homology_sphere_and_finrank_eq k (d := 2) (by decide) i).1
  have h := fun i => (finite_homology_sphere_and_finrank_eq k (d := 2) (by decide) i).2
  have := fun i => finite_homology_circle_prod_sphere k (d := 2) (by decide) i
  have h0 := (finite_homology_zero_and_finrank_eq_one k
    (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)).2
  refine ⟨(finite_homology_zero_and_finrank_eq_one k _).2, ?_, ?_⟩
  · rw [(finrank_homology_circle_prod k _ 0).2, h0, (finrank_homology_circle_prod k _ 0).2, h, h]
    norm_num
  · rw [(finrank_homology_circle_prod k _ 1).2, (finrank_homology_circle_prod k _ 1).2,
      (finrank_homology_circle_prod k _ 0).2, h, h, h]
    norm_num

end SingularHomology
