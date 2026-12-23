import Canon.LinearAlgebra.Matrix.RealOrthogonalGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

namespace Matrix

variable {n : ℕ}

/-- Membership in `O(n)` is the equation `A * Aᵀ = 1` on the matrix. -/
theorem mem_realOrthogonalGroup_iff (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    U ∈ realOrthogonalGroup n ↔
      (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := Iff.rfl

/-- The equation on the other side, `Aᵀ * A = 1`, defines the same group. -/
theorem mem_realOrthogonalGroup_iff_transpose_mul (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    U ∈ realOrthogonalGroup n ↔
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := mul_eq_one_comm

/-- The matrices of the elements of `O(n)` are all the real matrices `A` with `A * Aᵀ = 1`:
such a matrix is invertible. -/
theorem exists_mem_realOrthogonalGroup_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ U ∈ realOrthogonalGroup n, (U : Matrix (Fin n) (Fin n) ℝ) = A) ↔ A * Aᵀ = 1 := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact hU
  · intro h
    exact ⟨⟨A, Aᵀ, h, mul_eq_one_comm.1 h⟩, h, rfl⟩

/-- An element of `O(n)` is determined by its matrix. -/
theorem realOrthogonalGroup_val_injective (n : ℕ) :
    Function.Injective fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) :=
  fun _ _ h => Subtype.ext (Units.ext h)

/-- The matrices of the elements of `O(n)` are the elements of Mathlib's orthogonal group of real
matrices indexed by `Fin n`. -/
theorem range_realOrthogonalGroup_eq_orthogonalGroup (n : ℕ) :
    Set.range (fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) =
      (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  ext A
  rw [SetLike.mem_coe, mem_orthogonalGroup_iff, ← exists_mem_realOrthogonalGroup_iff]
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨U, U.2, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨⟨U, hU⟩, rfl⟩

/-- The group law of `O(n)` is matrix multiplication. -/
theorem realOrthogonalGroup_coe_mul (U V : realOrthogonalGroup n) :
    (((U * V : realOrthogonalGroup n) : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) *
        ((V : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- The inverse in the group `O(n)` is the transpose. -/
theorem realOrthogonalGroup_coe_inv (U : realOrthogonalGroup n) :
    (((U⁻¹ : realOrthogonalGroup n) : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
  Units.inv_eq_of_mul_eq_one_right U.2

/-- The columns of an orthogonal matrix are orthonormal. -/
theorem realOrthogonalGroup_columns {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U ∈ realOrthogonalGroup n) (i j : Fin n) :
    ∑ k, (U : Matrix (Fin n) (Fin n) ℝ) k i * (U : Matrix (Fin n) (Fin n) ℝ) k j =
      if i = j then 1 else 0 := by
  have h := congrFun₂ ((mem_realOrthogonalGroup_iff_transpose_mul U).1 hU) i j
  simpa [mul_apply, one_apply] using h

/-- Every column of an orthogonal matrix has length one. -/
theorem realOrthogonalGroup_column_norm {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U ∈ realOrthogonalGroup n) (j : Fin n) :
    ∑ k, (U : Matrix (Fin n) (Fin n) ℝ) k j ^ 2 = 1 := by
  simpa [sq] using realOrthogonalGroup_columns hU j j

/-- An invertible matrix is orthogonal exactly when it preserves the dot product of `ℝⁿ`. -/
theorem mem_realOrthogonalGroup_iff_dotProduct (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    U ∈ realOrthogonalGroup n ↔ ∀ x y : Fin n → ℝ,
      (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ⬝ᵥ (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y = x ⬝ᵥ y := by
  rw [mem_realOrthogonalGroup_iff_transpose_mul]
  generalize (U : Matrix (Fin n) (Fin n) ℝ) = A
  have key : ∀ x y : Fin n → ℝ, A *ᵥ x ⬝ᵥ A *ᵥ y = x ⬝ᵥ (Aᵀ * A) *ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
  constructor
  · intro h x y
    rw [key, h, one_mulVec]
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [key] at this
    simpa [mulVec_single_one, single_one_dotProduct, Pi.single_apply, one_apply, eq_comm]
      using this

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_of_mem_realOrthogonalGroup {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U ∈ realOrthogonalGroup n) :
    (U : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (U : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg det ((mem_realOrthogonalGroup_iff U).1 hU)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- A real square matrix acts on Euclidean space `ℝⁿ` by an isometry exactly when
`Aᵀ * A = 1`. -/
theorem isometry_toEuclideanLin_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    Isometry (toEuclideanLin A) ↔ Aᵀ * A = 1 := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin]
  have h1 : Isometry (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) ↔ ∀ x, ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x‖ = ‖x‖ :=
    AddMonoidHomClass.isometry_iff_norm _
  rw [h1, ContinuousLinearMap.norm_map_iff_adjoint_comp_self, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  change toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ * toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A = 1 ↔ _
  rw [← map_mul, ← map_one (toEuclideanCLM (n := Fin n) (𝕜 := ℝ))]
  exact (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective.eq_iff

/-- An invertible matrix is orthogonal exactly when it acts on Euclidean space `ℝⁿ` by an
isometry. -/
theorem mem_realOrthogonalGroup_iff_isometry (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    U ∈ realOrthogonalGroup n ↔ Isometry (toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [mem_realOrthogonalGroup_iff_transpose_mul, isometry_toEuclideanLin_iff]

/-- Every isometry of Euclidean space `ℝⁿ` that fixes the origin is the action of exactly one
element of `O(n)`. -/
theorem existsUnique_realOrthogonalGroup_of_isometry
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Isometry f) (h0 : f 0 = 0) :
    ∃! U : realOrthogonalGroup n,
      ⇑(toEuclideanLin ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) = f := by
  have hlin : ⇑(hf.affineIsometryOfStrictConvexSpace.toAffineMap.linear) = f := by
    funext x
    have h := hf.affineIsometryOfStrictConvexSpace.toAffineMap.map_vadd
      (0 : EuclideanSpace ℝ (Fin n)) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    change f x = _ + f 0 at h
    rw [h0, add_zero] at h
    exact h.symm
  have hiso : Isometry (toEuclideanLin
      (toEuclideanLin.symm hf.affineIsometryOfStrictConvexSpace.toAffineMap.linear)) := by
    rw [LinearEquiv.apply_symm_apply, hlin]
    exact hf
  obtain ⟨U, hU, hUA⟩ := (exists_mem_realOrthogonalGroup_iff _).2
    (mul_eq_one_comm.1 ((isometry_toEuclideanLin_iff _).1 hiso))
  refine ⟨⟨U, hU⟩, ?_, ?_⟩
  · change ⇑(toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) = f
    rw [hUA, LinearEquiv.apply_symm_apply, hlin]
  · intro V hV
    apply realOrthogonalGroup_val_injective n
    change ((V : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ)
    rw [hUA]
    apply toEuclideanLin.injective
    apply DFunLike.coe_injective
    rw [hV, LinearEquiv.apply_symm_apply, hlin]

/-- The entries of an orthogonal matrix lie in `[-1, 1]`. -/
theorem abs_apply_le_one_of_mem_realOrthogonalGroup {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U ∈ realOrthogonalGroup n) (i j : Fin n) :
    |(U : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one, ← sq, ← realOrthogonalGroup_column_norm hU j]
  exact Finset.single_le_sum (f := fun k => (U : Matrix (Fin n) (Fin n) ℝ) k j ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)

/-- The matrices of the elements of `O(n)` form a compact subset of the space of matrices, with
the product topology of the `n²` entries. -/
theorem isCompact_range_realOrthogonalGroup (n : ℕ) :
    IsCompact (Set.range fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) := by
  have hrange : (Set.range fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) =
      (fun A : Matrix (Fin n) (Fin n) ℝ => A * Aᵀ) ⁻¹' {1} := by
    ext A
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← exists_mem_realOrthogonalGroup_iff]
    constructor
    · rintro ⟨U, rfl⟩
      exact ⟨U, U.2, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨⟨U, hU⟩, rfl⟩
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_ ?_
  · rw [hrange]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
  · rintro _ ⟨U, rfl⟩ i _ j _
    exact abs_le.1 (abs_apply_le_one_of_mem_realOrthogonalGroup U.2 i j)

/-- `O(n)` is a compact space. -/
theorem compactSpace_realOrthogonalGroup (n : ℕ) : CompactSpace (realOrthogonalGroup n) := by
  have hK := isCompact_iff_compactSpace.1 (isCompact_range_realOrthogonalGroup n)
  have hmem : ∀ A : Set.range fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ),
      (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rintro ⟨_, U, rfl⟩
    exact U.2
  have hcont : Continuous fun A : Set.range fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =>
      (⟨⟨A, (A : Matrix (Fin n) (Fin n) ℝ)ᵀ, hmem A, mul_eq_one_comm.1 (hmem A)⟩, hmem A⟩ :
        realOrthogonalGroup n) :=
    Continuous.subtype_mk (Units.continuous_iff.2
      ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩) _
  exact Function.Surjective.compactSpace hcont fun U =>
    ⟨⟨_, U, rfl⟩, Subtype.ext (Units.ext rfl)⟩

/-- The topology of `O(n)` is the subspace topology of the `n²` entries, for which `O(n)` is a
closed subspace: sending an element to its matrix is a closed embedding in the space of
matrices. -/
theorem isClosedEmbedding_realOrthogonalGroup_val (n : ℕ) :
    Topology.IsClosedEmbedding fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
  have := compactSpace_realOrthogonalGroup n
  exact Continuous.isClosedEmbedding (Units.continuous_val.comp continuous_subtype_val)
    (realOrthogonalGroup_val_injective n)

/-- `O(n)` is a topological group. -/
theorem isTopologicalGroup_realOrthogonalGroup (n : ℕ) :
    IsTopologicalGroup (realOrthogonalGroup n) :=
  inferInstanceAs (IsTopologicalGroup (realOrthogonalGroup n).toSubgroup)

/-- The list of columns of an orthogonal matrix, a point of the `n`-fold product of unit spheres
of Euclidean space `ℝⁿ`. -/
noncomputable def realOrthogonalGroupColumns (n : ℕ) (U : realOrthogonalGroup n) :
    Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun j =>
  ⟨WithLp.toLp 2 fun i => ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) i j, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa using realOrthogonalGroup_column_norm U.2 j⟩

/-- Sending a matrix to its list of columns embeds `O(n)`, with the same topology, as a closed
subspace of the `n`-fold product of unit spheres. -/
theorem isClosedEmbedding_realOrthogonalGroupColumns (n : ℕ) :
    Topology.IsClosedEmbedding (realOrthogonalGroupColumns n) := by
  have := compactSpace_realOrthogonalGroup n
  have hval : Continuous fun U : realOrthogonalGroup n =>
      ((U : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) :=
    Units.continuous_val.comp continuous_subtype_val
  refine Continuous.isClosedEmbedding ?_ ?_
  · refine continuous_pi fun j => Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (continuous_apply j).comp ((continuous_apply i).comp hval)
  · intro U V h
    apply realOrthogonalGroup_val_injective n
    ext i j
    have := congrArg (fun v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (v j : EuclideanSpace ℝ (Fin n)) i) h
    exact this

/-- The rotations of the plane are elements of `O(2)`. -/
theorem rotation_mem_realOrthogonalGroup (θ : ℝ) :
    ∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  rw [exists_mem_realOrthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, ← sq, mul_comm (Real.sin θ)]

/-- The quarter turn of the plane is an element of `O(2)`. -/
theorem quarterTurn_mem_realOrthogonalGroup :
    ∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  rw [exists_mem_realOrthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- The reflection in the first axis is an element of `O(2)`, of determinant `-1`. -/
theorem reflection_mem_realOrthogonalGroup :
    ∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] ∧
      (U : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  obtain ⟨U, hU, hUA⟩ := (exists_mem_realOrthogonalGroup_iff
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)).2 (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two])
  exact ⟨U, hU, hUA, by rw [hUA]; simp [det_fin_two]⟩

/-- The dilation by `2`, the scaling `diag(2, 1)` and a shear are not matrices of elements of
`O(2)`, although all three are invertible and the shear has determinant one. -/
theorem not_mem_realOrthogonalGroup :
    (¬∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 2]) ∧
      (¬∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1]) ∧
      ¬∃ U ∈ realOrthogonalGroup 2, (U : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrFun₂ ((exists_mem_realOrthogonalGroup_iff _).1 h) 0 0
    norm_num [mul_apply, Fin.sum_univ_two] at this

/-- `O(1)` consists of the two elements `1` and `-1`. -/
theorem mem_realOrthogonalGroup_one_iff (U : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) :
    U ∈ realOrthogonalGroup 1 ↔ U = 1 ∨ U = -1 := by
  rw [mem_realOrthogonalGroup_iff, Units.ext_iff, Units.ext_iff, Units.val_one, Units.val_neg,
    Units.val_one]
  generalize (U : Matrix (Fin 1) (Fin 1) ℝ) = A
  have h1 : A * Aᵀ = 1 ↔ A 0 0 * A 0 0 = 1 := by
    constructor
    · intro h
      simpa [mul_apply] using congrFun₂ h 0 0
    · intro h
      ext i j
      fin_cases i; fin_cases j
      simpa [mul_apply] using h
  have h2 : ∀ c : ℝ, (A = (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ↔ A 0 0 = c) := by
    intro c
    constructor
    · intro h
      simp [h]
    · intro h
      ext i j
      fin_cases i; fin_cases j
      simpa using h
  rw [h1, mul_self_eq_one_iff, ← h2 1, ← h2 (-1), one_smul, neg_one_smul]

end Matrix
