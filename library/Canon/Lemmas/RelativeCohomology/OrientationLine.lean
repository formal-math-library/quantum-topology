/-
Linear isomorphisms of `ℝ^1` and the generator of `H^1(ℝ^1, ℝ^1 ∖ 0)`.
-/
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Mathlib.LinearAlgebra.Orientation

/-!
# Linear isomorphisms of `ℝ^1` and the generator of `H^1(ℝ^1, ℝ^1 ∖ 0)`

A class of `H^1(ℝ^1, ℝ^1 ∖ 0; R)` is fixed by its value on the path from `-1` to `1`.  So a linear
isomorphism of `ℝ^1` pulls the generator `e_1` back to `e_1` if it preserves the orientations,
and to `-e_1` if it reverses them.

* `AlgebraicTopology.crossingPath`: the path of `ℝ^1` from `-1` to `1`.
* `AlgebraicTopology.relativeCohomology.eq_evalPath_smul_stepClass_apply_zero`: every class is
  its value on this path times the step class of the coordinate.
* `AlgebraicTopology.relativeCohomology.map_euclideanGenerator_one_of_map_orientation_eq`,
  `AlgebraicTopology.relativeCohomology.map_euclideanGenerator_one_of_map_orientation_eq_neg`:
  the pull-back of `e_1` along a linear isomorphism of `ℝ^1`.
-/

universe u w

open AlgebraicTopology

/-- A continuous linear equivalence maps the complement of the origin into the complement of the
origin. -/
theorem ContinuousLinearEquiv.mapsTo_compl_zero {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] (φ : V ≃L[ℝ] W) :
    Set.MapsTo (⟨φ, φ.continuous⟩ : C(V, W)) ({0}ᶜ : Set V) ({0}ᶜ : Set W) :=
  fun _ hv h0 => hv (φ.map_eq_zero_iff.1 h0)

namespace AlgebraicTopology

/-- The path of `ℝ^1` from the point with coordinate `-1` to the point with coordinate `1`. -/
def crossingPath : Path (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) :=
  ⟨⟨fun t _ => 2 * (t : ℝ) - 1, by fun_prop⟩, by ext; norm_num, by ext; norm_num⟩

/-- The point of `ℝ^1` with coordinate `-1` is not the origin. -/
theorem neg_one_mem_compl_zero : (fun _ : Fin 1 => (-1 : ℝ)) ∈ ({0}ᶜ : Set (Fin 1 → ℝ)) :=
  mem_compl_zero_of_apply_zero_ne_zero (x := fun _ => -1) (by norm_num)

/-- The point of `ℝ^1` with coordinate `1` is not the origin. -/
theorem one_mem_compl_zero : (fun _ : Fin 1 => (1 : ℝ)) ∈ ({0}ᶜ : Set (Fin 1 → ℝ)) :=
  mem_compl_zero_of_apply_zero_ne_zero (x := fun _ => 1) one_ne_zero

/-- A linear isomorphism of `ℝ^1` multiplies the coordinate by its value at `1`. -/
theorem apply_zero_eq_mul (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ)) (v : Fin 1 → ℝ) :
    φ v 0 = φ (fun _ => 1) 0 * v 0 := by
  have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℝ)) := by
    ext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hv]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The determinant of a linear isomorphism of `ℝ^1` is its value at `1`. -/
theorem det_eq_apply_one (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ)) :
    LinearMap.det (φ.toLinearEquiv : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = φ (fun _ => 1) 0 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_one, LinearMap.toMatrix'_apply]
  have h1 : (Pi.single 0 1 : Fin 1 → ℝ) = fun _ => 1 := by
    ext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
  rw [h1]
  rfl

namespace relativeCohomology

variable (R : Type w) [CommRing R]

/-- **A class of `H^1(ℝ^1, ℝ^1 ∖ 0; R)` is fixed by its value on the path from `-1` to `1`**: it
is this value times the step class of the coordinate. -/
theorem eq_evalPath_smul_stepClass_apply_zero
    (c : relativeCohomology R (Fin 1 → ℝ) R ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    c = evalPath R R ({0}ᶜ : Set (Fin 1 → ℝ)) neg_one_mem_compl_zero one_mem_compl_zero
        crossingPath c •
      stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl := by
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_euclideanGenerator_one R c
  rw [euclideanGenerator_one_eq_neg_stepClass, smul_neg, ← neg_smul, map_smul,
    evalPath_stepClass]
  norm_num

/-- The step class of a function on `ℝ^1` without zero off the origin, as a multiple of the step
class of the coordinate. -/
theorem stepClass_eq_smul_stepClass_apply_zero {f : (Fin 1 → ℝ) → ℝ} (hf : Continuous f)
    (hS : ∀ x ∈ ({0}ᶜ : Set (Fin 1 → ℝ)), f x ≠ 0) :
    stepClass R hf hS =
      (((if 0 < f fun _ => 1 then 1 else 0) - if 0 < f fun _ => -1 then 1 else 0 : R)) •
        stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl := by
  have h := eq_evalPath_smul_stepClass_apply_zero R (stepClass R hf hS)
  rw [evalPath_stepClass] at h
  exact h

/-- The pull-back of the step class of the coordinate along a linear isomorphism of `ℝ^1` with
positive value at `1` is the step class of the coordinate. -/
theorem map_stepClass_apply_zero_of_pos (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ))
    (h : 0 < φ (fun _ => 1) 0) :
    map R R 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl) =
      stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl := by
  have hc : Continuous ((fun x : Fin 1 → ℝ => x 0) ∘
      (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ))) :=
    (continuous_apply 0).comp φ.continuous
  have hS : ∀ x ∈ ({0}ᶜ : Set (Fin 1 → ℝ)), ((fun x : Fin 1 → ℝ => x 0) ∘
      (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ))) x ≠ 0 := fun x hx =>
    apply_zero_ne_zero_of_mem_compl _ (φ.mapsTo_compl_zero hx)
  have h1 : ((fun x : Fin 1 → ℝ => x 0) ∘ (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)))
      (fun _ => 1) = φ (fun _ => 1) 0 := rfl
  have h2 : ((fun x : Fin 1 → ℝ => x 0) ∘ (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)))
      (fun _ => -1) = -φ (fun _ => 1) 0 := by
    change φ (fun _ => -1) 0 = -φ (fun _ => 1) 0
    rw [apply_zero_eq_mul]
    ring
  rw [map_stepClass R _ _ (continuous_apply 0) apply_zero_ne_zero_of_mem_compl hc hS,
    stepClass_eq_smul_stepClass_apply_zero R hc hS, h1, h2, if_pos h,
    if_neg (not_lt.2 (neg_nonpos.2 h.le)), sub_zero, one_smul]

/-- The pull-back of the step class of the coordinate along a linear isomorphism of `ℝ^1` with
negative value at `1` is the opposite of the step class of the coordinate. -/
theorem map_stepClass_apply_zero_of_neg (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ))
    (h : φ (fun _ => 1) 0 < 0) :
    map R R 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl) =
      -stepClass R (continuous_apply (0 : Fin 1)) apply_zero_ne_zero_of_mem_compl := by
  have hc : Continuous ((fun x : Fin 1 → ℝ => x 0) ∘
      (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ))) :=
    (continuous_apply 0).comp φ.continuous
  have hS : ∀ x ∈ ({0}ᶜ : Set (Fin 1 → ℝ)), ((fun x : Fin 1 → ℝ => x 0) ∘
      (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ))) x ≠ 0 := fun x hx =>
    apply_zero_ne_zero_of_mem_compl _ (φ.mapsTo_compl_zero hx)
  have h1 : ((fun x : Fin 1 → ℝ => x 0) ∘ (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)))
      (fun _ => 1) = φ (fun _ => 1) 0 := rfl
  have h2 : ((fun x : Fin 1 → ℝ => x 0) ∘ (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)))
      (fun _ => -1) = -φ (fun _ => 1) 0 := by
    change φ (fun _ => -1) 0 = -φ (fun _ => 1) 0
    rw [apply_zero_eq_mul]
    ring
  rw [map_stepClass R _ _ (continuous_apply 0) apply_zero_ne_zero_of_mem_compl hc hS,
    stepClass_eq_smul_stepClass_apply_zero R hc hS, h1, h2, if_neg (not_lt.2 h.le),
    if_pos (neg_pos.2 h), zero_sub, neg_smul, one_smul]

/-- **Orientation-preserving isomorphisms fix `e_1`.**  A linear isomorphism of `ℝ^1` that
preserves an orientation pulls the generator `e_1` back to `e_1`. -/
theorem map_euclideanGenerator_one_of_map_orientation_eq (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ))
    (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1))
    (h : Orientation.map (Fin 1) φ.toLinearEquiv o = o) :
    map R R 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator R 1) = euclideanGenerator R 1 := by
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp), det_eq_apply_one] at h
  rw [euclideanGenerator_one_eq_neg_stepClass, map_neg, map_stepClass_apply_zero_of_pos R φ h]

/-- **Orientation-reversing isomorphisms change the sign of `e_1`.**  A linear isomorphism of
`ℝ^1` that reverses an orientation pulls the generator `e_1` back to `-e_1`. -/
theorem map_euclideanGenerator_one_of_map_orientation_eq_neg
    (φ : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ)) (o : Orientation ℝ (Fin 1 → ℝ) (Fin 1))
    (h : Orientation.map (Fin 1) φ.toLinearEquiv o = -o) :
    map R R 1 (⟨φ, φ.continuous⟩ : C(Fin 1 → ℝ, Fin 1 → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator R 1) = -euclideanGenerator R 1 := by
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), det_eq_apply_one] at h
  rw [euclideanGenerator_one_eq_neg_stepClass, map_neg, map_stepClass_apply_zero_of_neg R φ h]

end relativeCohomology

end AlgebraicTopology
