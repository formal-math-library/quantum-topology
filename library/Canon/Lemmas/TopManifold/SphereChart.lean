/-
Stereographic charts of the unit spheres, in coordinates.
-/
import Canon.Lemmas.TopManifold.Inversion

/-!
# Stereographic charts of the unit sphere of `ℝⁿ⁺¹`

The inversion about `-e₀` takes the unit sphere of `ℝⁿ⁺¹`, minus `-e₀`, onto the hyperplane
`y₀ = 0`; forgetting the coordinate of index `0` gives the stereographic chart onto `ℝⁿ`, which
preserves every coordinate hyperplane.  Nothing here refers to the notions of `Canon/TopManifold`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace TopManifold

variable {n : ℕ}

/-- The linear map `ℝⁿ⁺¹ → ℝⁿ` forgetting the coordinate of index `0`. -/
noncomputable def dropZero (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => y j.succ

/-- The linear map `ℝⁿ → ℝⁿ⁺¹` inserting a coordinate `0` at index `0`. -/
noncomputable def consZero (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 z.ofLp : Fin (n + 1) → ℝ)

/-- The coordinates of `dropZero n y` are the later coordinates of `y`. -/
theorem dropZero_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    dropZero n y j = y j.succ :=
  rfl

/-- The coordinate of index `0` of `consZero n z` vanishes. -/
theorem consZero_zero (z : EuclideanSpace ℝ (Fin n)) : consZero n z 0 = 0 :=
  rfl

/-- The later coordinates of `consZero n z` are those of `z`. -/
theorem consZero_succ (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) : consZero n z j.succ = z j :=
  rfl

/-- Forgetting the inserted coordinate gives the vector back. -/
theorem dropZero_consZero (z : EuclideanSpace ℝ (Fin n)) : dropZero n (consZero n z) = z :=
  rfl

/-- Inserting `0` after forgetting a vanishing coordinate of index `0` gives the vector back. -/
theorem consZero_dropZero {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 = 0) :
    consZero n (dropZero n y) = y := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hy.symm
  · rfl

/-- `dropZero n` is continuous. -/
theorem continuous_dropZero : Continuous (dropZero n) := by
  unfold dropZero
  fun_prop

/-- `consZero n` is continuous. -/
theorem continuous_consZero : Continuous (consZero n) := by
  unfold consZero
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_const
  · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- The stereographic chart of the unit sphere of `ℝⁿ⁺¹` onto `ℝⁿ`, defined away from `-e₀`. -/
noncomputable def sphereChart (n : ℕ) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n)) :=
  subtypeChartTo (p := fun x => x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (fun x => dropZero n (inversion (basisZero (n + 1)) x))
    (fun z => inversion (basisZero (n + 1)) (consZero n z))
    {x | x ≠ -basisZero (n + 1)} univ ⟨basisZero (n + 1), by simp [norm_basisZero]⟩
    isOpen_ne isOpen_univ (fun _ _ _ => mem_univ _)
    (fun z _ => by
      have hz : consZero n z ≠ -basisZero (n + 1) :=
        ne_neg_basisZero_of_nonneg (le_of_eq (consZero_zero z).symm)
      refine ⟨?_, inversion_ne hz⟩
      rw [mem_sphere_zero_iff_norm, norm_inversion_eq_one_iff norm_basisZero hz,
        inner_basisZero]
      exact consZero_zero z)
    (fun x hx hxU => by
      have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      have h0 : inversion (basisZero (n + 1)) x 0 = 0 := by
        rw [← inner_basisZero, inner_inversion_eq_zero_iff norm_basisZero hxU]
        exact h1
      change inversion (basisZero (n + 1)) (consZero n (dropZero n _)) = x
      rw [consZero_dropZero h0, inversion_inversion hxU])
    (fun z _ => by
      have hz : consZero n z ≠ -basisZero (n + 1) :=
        ne_neg_basisZero_of_nonneg (le_of_eq (consZero_zero z).symm)
      change dropZero n (inversion (basisZero (n + 1)) (inversion _ (consZero n z))) = z
      rw [inversion_inversion hz, dropZero_consZero])
    (continuous_dropZero.comp_continuousOn
      ((continuousOn_inversion _).mono inter_subset_right))
    ((continuousOn_inversion _).comp continuous_consZero.continuousOn
      (fun z _ => ne_neg_basisZero_of_nonneg (le_of_eq (consZero_zero z).symm)))

/-- `sphereChart n` is defined away from `-e₀`. -/
theorem sphereChart_source :
    (sphereChart n).source = {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ -basisZero (n + 1)} :=
  rfl

/-- `sphereChart n` is onto `ℝⁿ`. -/
theorem sphereChart_target : (sphereChart n).target = univ :=
  rfl

/-- The coordinates of `sphereChart n`: the later coordinates of the inverted point. -/
theorem sphereChart_apply (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (j : Fin n) :
    sphereChart n x j = inversion (basisZero (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) j.succ :=
  rfl

/-- `sphereChart n` takes the coordinate hyperplane `x (j + 1) = 0` to the coordinate hyperplane
`y j = 0`. -/
theorem sphereChart_apply_eq_zero_iff {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ -basisZero (n + 1)) (j : Fin n) :
    sphereChart n x j = 0 ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) j.succ = 0 := by
  rw [sphereChart_apply, inversion_basisZero_eq_zero_iff hx (Fin.succ_ne_zero j)]

/-- The antipodal map of the unit sphere of `ℝⁿ`. -/
noncomputable def sphereNeg (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).subtype (by simp)

/-- The antipodal map of the unit sphere negates vectors. -/
theorem sphereNeg_apply (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereNeg n x : EuclideanSpace ℝ (Fin n)) = -x :=
  rfl

/-- Every point of the unit sphere of `ℝⁿ⁺¹` has a chart onto an open subset of `ℝⁿ` that takes
each coordinate hyperplane `x (j + 1) = 0` to the coordinate hyperplane `y j = 0`. -/
theorem exists_sphere_euclideanChart (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (EuclideanSpace ℝ (Fin n)),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, ∀ j : Fin n,
        (Φ y j = 0 ↔ (y : EuclideanSpace ℝ (Fin (n + 1))) j.succ = 0) := by
  by_cases h : (x : EuclideanSpace ℝ (Fin (n + 1))) = -basisZero (n + 1)
  · have hneg : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ basisZero (n + 1) →
        (sphereNeg (n + 1) y : EuclideanSpace ℝ (Fin (n + 1))) ≠ -basisZero (n + 1) := by
      intro y hy h'
      rw [sphereNeg_apply] at h'
      exact hy (neg_injective h')
    have hx' : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ basisZero (n + 1) := by
      rw [h]
      intro h'
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h'
      simp [basisZero] at this
      linarith
    refine ⟨(sphereNeg (n + 1)).transOpenPartialHomeomorph (sphereChart n), hneg x hx', ?_⟩
    intro y hy j
    have hy' : (sphereNeg (n + 1) y : EuclideanSpace ℝ (Fin (n + 1))) ≠ -basisZero (n + 1) := hy
    change sphereChart n (sphereNeg (n + 1) y) j = 0 ↔ _
    rw [sphereChart_apply_eq_zero_iff hy' j, sphereNeg_apply]
    simp
  · exact ⟨sphereChart n, h, fun y hy j => sphereChart_apply_eq_zero_iff hy j⟩

end TopManifold
