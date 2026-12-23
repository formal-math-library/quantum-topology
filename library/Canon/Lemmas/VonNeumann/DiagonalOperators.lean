import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Trace
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.TypeI
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector functionals as traces, and the operators diagonal in an orthonormal basis

* `VonNeumannAlgebra.isTrace_inner_apply`: the vector functional `x ↦ ⟪Ω, x Ω⟫` of a unit vector
  is a trace of `M` as soon as it is tracial on `M` and `Ω` is separating for `M`.
* `VonNeumannAlgebra.IsTrace.norm_eq_one_of_inner`: a vector whose vector functional is a trace
  is a unit vector.
* `VonNeumannAlgebra.isTrace_scalarOperators_inner`: on the scalars every unit vector gives the
  trace.
* `VonNeumannAlgebra.eq_zero_of_isTrace_allOperators`: a trace of all the operators that is a
  vector functional forces the space to be a line.
* `VonNeumannAlgebra.diagonalOperators b`: the operators that are diagonal in the orthonormal
  basis `b`, a copy of `ℂ ⊕ ⋯ ⊕ ℂ`; `mem_diagonalOperators`, the diagonal operator
  `sum_smul_rankOne_mem_diagonalOperators` of a family of numbers, and the value
  `inner_apply_of_mem_diagonalOperators` of a vector functional.
* `VonNeumannAlgebra.dense_apply_diagonalOperators`, `isTrace_diagonalOperators_inner`: a unit
  vector with no vanishing coordinate is cyclic for the diagonal operators, and its vector
  functional is a trace of them.
* `VonNeumannAlgebra.inner_inv_sqrt_two_smul_add`, `norm_inv_sqrt_two_smul_add`: the unit vector
  `(b 0 + b 1) / √2` of an orthonormal basis of two vectors has both coordinates `1 / √2`.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector functional of a unit vector `Ω` is a trace of `M` when it is tracial on `M` and
`Ω` is separating for `M`. -/
theorem isTrace_inner_apply {M : VonNeumannAlgebra H} {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hcomm : ∀ x ∈ M, ∀ y ∈ M, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0) : M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) := by
  refine ⟨⟨fun n => if n = 0 then Ω else 0, ?_, ?_⟩, ?_, hcomm, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : n ≠ 0 := by simpa using hn
    simp [this]
  · intro x _
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp
  · show ⟪Ω, (1 : H →L[ℂ] H) Ω⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  · intro x hx h
    refine hsep x hx ?_
    have h' : ⟪Ω, (star x * x) Ω⟫_ℂ = 0 := h
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h'
    exact inner_self_eq_zero.mp h'

/-- A vector whose vector functional is a trace of some von Neumann algebra is a unit vector. -/
theorem IsTrace.norm_eq_one_of_inner {M : VonNeumannAlgebra H} {Ω : H}
    (h : M.IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ)) : ‖Ω‖ = 1 := by
  have h1 : ⟪Ω, (1 : H →L[ℂ] H) Ω⟫_ℂ = 1 := h.2.1
  rw [one_apply_eq_self] at h1
  have h2 : ‖Ω‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, RCLike.one_re]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp h2

/-- On the scalar operators the vector functional of any unit vector is the trace. -/
theorem isTrace_scalarOperators_inner {Ω : H} (hΩ : ‖Ω‖ = 1) :
    (scalarOperators H).IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) := by
  have hΩ0 : Ω ≠ 0 := fun h => by simp [h] at hΩ
  refine isTrace_inner_apply hΩ (fun x hx y hy => ?_) fun x hx h => ?_
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.mp hx
    obtain ⟨d, rfl⟩ := mem_scalarOperators.mp hy
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c d]
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.mp hx
    rw [smul_apply, one_apply_eq_self] at h
    rcases smul_eq_zero.mp h with h0 | h0
    · rw [h0, zero_smul]
    · exact absurd h0 hΩ0

/-- If a trace of the algebra of all operators is the vector functional of `Ω`, every vector
orthogonal to `Ω` vanishes: such a trace exists on a line only. -/
theorem eq_zero_of_isTrace_allOperators {σ : (H →L[ℂ] H) → ℂ} {Ω v : H}
    (hσ : (allOperators H).IsTrace σ) (h : ∀ x : H →L[ℂ] H, σ x = ⟪Ω, x Ω⟫_ℂ)
    (hv : ⟪v, Ω⟫_ℂ = 0) : v = 0 := by
  set x : H →L[ℂ] H := InnerProductSpace.rankOne ℂ v v with hx
  have hxΩ : x Ω = 0 := by
    rw [hx, InnerProductSpace.rankOne_apply, hv, zero_smul]
  have h0 : σ (star x * x) = 0 := by
    rw [h, mul_apply_eq_comp, hxΩ, map_zero, inner_zero_right]
  have hx0 : x = 0 := hσ.2.2.2 x (mem_allOperators x) h0
  have hxv : x v = ⟪v, v⟫_ℂ • v := by rw [hx, InnerProductSpace.rankOne_apply]
  rw [hx0, zero_apply] at hxv
  by_contra hne
  rcases smul_eq_zero.mp hxv.symm with h1 | h1
  · exact hne (inner_self_eq_zero.mp h1)
  · exact hne h1

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The von Neumann algebra of the operators that are diagonal in the orthonormal basis `b`: the
commutant of the projections onto the lines of the basis vectors. -/
noncomputable def diagonalOperators (b : OrthonormalBasis ι ℂ H) : VonNeumannAlgebra H :=
  ofCommutant (Set.range fun i => InnerProductSpace.rankOne ℂ (b i) (b i))

omit [CompleteSpace H] in
/-- Two bounded operators that agree on an orthonormal basis are equal. -/
theorem ext_orthonormalBasis (b : OrthonormalBasis ι ℂ H) {x y : H →L[ℂ] H}
    (h : ∀ i, x (b i) = y (b i)) : x = y := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← b.sum_repr' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h i]

/-- An operator is diagonal in the basis `b` exactly when every basis vector is an eigenvector,
with eigenvalue the diagonal coefficient. -/
theorem mem_diagonalOperators {b : OrthonormalBasis ι ℂ H} {x : H →L[ℂ] H} :
    x ∈ diagonalOperators b ↔ ∀ i, x (b i) = ⟪b i, x (b i)⟫_ℂ • b i := by
  classical
  have hstar : ∀ i, star (InnerProductSpace.rankOne ℂ (b i) (b i)) =
      InnerProductSpace.rankOne ℂ (b i) (b i) := fun i => by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  rw [diagonalOperators, mem_ofCommutant]
  constructor
  · intro hx i
    have h1 := congrArg (fun T : H →L[ℂ] H => T (b i)) (hx _ ⟨i, rfl⟩).1
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
      b.inner_eq_one, one_smul] at h1
    exact h1.symm
  · rintro hx _ ⟨i, rfl⟩
    have hcomm : InnerProductSpace.rankOne ℂ (b i) (b i) * x =
        x * InnerProductSpace.rankOne ℂ (b i) (b i) := by
      refine ext_orthonormalBasis b fun j => ?_
      simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply]
      rw [hx j, inner_smul_right, b.inner_eq_ite]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one, one_smul, ← hx i]
      · rw [if_neg hij, mul_zero, zero_smul, map_zero]
    rw [hstar]
    exact ⟨hcomm, hcomm⟩

/-- The diagonal operator with diagonal coefficients `a` is diagonal, and acts on the basis
vectors by `a`. -/
theorem sum_smul_rankOne_mem_diagonalOperators (b : OrthonormalBasis ι ℂ H) (a : ι → ℂ) :
    (∑ i, a i • InnerProductSpace.rankOne ℂ (b i) (b i)) ∈ diagonalOperators b ∧
      ∀ j, (∑ i, a i • InnerProductSpace.rankOne ℂ (b i) (b i)) (b j) = a j • b j := by
  classical
  have happ : ∀ j, (∑ i, a i • InnerProductSpace.rankOne ℂ (b i) (b i)) (b j) = a j • b j := by
    intro j
    rw [sum_apply, Finset.sum_eq_single j]
    · rw [smul_apply, InnerProductSpace.rankOne_apply, b.inner_eq_one,
        one_smul]
    · intro i _ hij
      rw [smul_apply, InnerProductSpace.rankOne_apply,
        b.inner_eq_zero hij, zero_smul, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine ⟨mem_diagonalOperators.mpr fun j => ?_, happ⟩
  rw [happ j, inner_smul_right, b.inner_eq_one, mul_one]

/-- The projection onto the line of a basis vector is diagonal. -/
theorem rankOne_mem_diagonalOperators (b : OrthonormalBasis ι ℂ H) (i : ι) :
    InnerProductSpace.rankOne ℂ (b i) (b i) ∈ diagonalOperators b := by
  classical
  refine mem_diagonalOperators.mpr fun j => ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, b.inner_eq_ite]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, one_smul, b.inner_eq_one, mul_one, one_smul]
  · rw [if_neg hij, zero_smul, zero_mul, zero_smul]

omit [CompleteSpace H] in
/-- The diagonal coefficients of the projection onto the line of a basis vector. -/
theorem inner_rankOne_apply_self [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (i j : ι) :
    ⟪b j, InnerProductSpace.rankOne ℂ (b i) (b i) (b j)⟫_ℂ = if i = j then 1 else 0 := by
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij, zero_mul]

/-- The coordinates of the image of a vector under a diagonal operator. -/
theorem inner_apply_of_mem_diagonalOperators {b : OrthonormalBasis ι ℂ H} {x : H →L[ℂ] H}
    (hx : x ∈ diagonalOperators b) (i : ι) (v : H) :
    ⟪b i, x v⟫_ℂ = ⟪b i, x (b i)⟫_ℂ * ⟪b i, v⟫_ℂ := by
  classical
  have h := mem_diagonalOperators.mp hx
  conv_lhs => rw [← b.sum_repr' v, map_sum, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, mul_comm]
  · intro j _ hji
    rw [map_smul, inner_smul_right, h j, inner_smul_right, b.inner_eq_zero hji.symm, mul_zero,
      mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The vector functional of `Ω` on a diagonal operator: the diagonal coefficients weighted by
the squares of the absolute values of the coordinates of `Ω`. -/
theorem inner_apply_self_of_mem_diagonalOperators {b : OrthonormalBasis ι ℂ H}
    {x : H →L[ℂ] H} (hx : x ∈ diagonalOperators b) (Ω : H) :
    ⟪Ω, x Ω⟫_ℂ = ∑ i, ((‖⟪b i, Ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ⟪b i, x (b i)⟫_ℂ := by
  rw [← b.sum_inner_mul_inner Ω (x Ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_apply_of_mem_diagonalOperators hx i Ω, ← inner_conj_symm Ω (b i), Complex.ofReal_pow,
    ← Complex.conj_mul']
  ring

/-- Diagonal operators commute. -/
theorem mul_comm_of_mem_diagonalOperators {b : OrthonormalBasis ι ℂ H} {x y : H →L[ℂ] H}
    (hx : x ∈ diagonalOperators b) (hy : y ∈ diagonalOperators b) : x * y = y * x := by
  refine ext_orthonormalBasis b fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a : ℂ, x (b i) = a • b i := ⟨_, mem_diagonalOperators.mp hx i⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, y (b i) = c • b i := ⟨_, mem_diagonalOperators.mp hy i⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hc, ha, map_smul, map_smul, ha, hc, smul_comm]

/-- A vector with no vanishing coordinate is cyclic for the diagonal operators. -/
theorem dense_apply_diagonalOperators (b : OrthonormalBasis ι ℂ H) {Ω : H}
    (hne : ∀ i, ⟪b i, Ω⟫_ℂ ≠ 0) : Dense {v : H | ∃ x ∈ diagonalOperators b, x Ω = v} := by
  have huniv : {v : H | ∃ x ∈ diagonalOperators b, x Ω = v} = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨hmem, happ⟩ := sum_smul_rankOne_mem_diagonalOperators b
      fun i => ⟪b i, v⟫_ℂ / ⟪b i, Ω⟫_ℂ
    refine ⟨_, hmem, (congrArg _ (b.sum_repr' Ω).symm).trans ?_⟩
    rw [map_sum]
    conv_rhs => rw [← b.sum_repr' v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, happ i, smul_smul, mul_div_cancel₀ _ (hne i)]
  rw [huniv]
  exact dense_univ

/-- The vector functional of a unit vector with no vanishing coordinate is a trace of the
diagonal operators. -/
theorem isTrace_diagonalOperators_inner (b : OrthonormalBasis ι ℂ H) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hne : ∀ i, ⟪b i, Ω⟫_ℂ ≠ 0) : (diagonalOperators b).IsTrace (fun x => ⟪Ω, x Ω⟫_ℂ) := by
  refine isTrace_inner_apply hΩ (fun x hx y hy => ?_) fun x hx h => ?_
  · rw [mul_comm_of_mem_diagonalOperators hx hy]
  · refine ext_orthonormalBasis b fun i => ?_
    have h1 := inner_apply_of_mem_diagonalOperators hx i Ω
    rw [h, inner_zero_right] at h1
    rw [mem_diagonalOperators.mp hx i, zero_apply,
      (mul_eq_zero.mp h1.symm).resolve_right (hne i), zero_smul]

omit [CompleteSpace H] in
/-- The coordinates of the vector `(b 0 + b 1) / √2` in an orthonormal basis of two vectors. -/
theorem inner_inv_sqrt_two_smul_add (b : OrthonormalBasis (Fin 2) ℂ H) (i : Fin 2) :
    ⟪b i, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b 0 + b 1)⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [inner_smul_right, inner_add_right, b.inner_eq_ite, b.inner_eq_ite]
  fin_cases i <;> simp

omit [CompleteSpace H] in
/-- The vector `(b 0 + b 1) / √2` of an orthonormal basis of two vectors is a unit vector. -/
theorem norm_inv_sqrt_two_smul_add (b : OrthonormalBasis (Fin 2) ℂ H) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b 0 + b 1)‖ = 1 := by
  have h : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b 0 + b 1)‖ ^ 2 = 1 := by
    rw [← b.sum_sq_norm_inner_right, Fin.sum_univ_two, inner_inv_sqrt_two_smul_add,
      inner_inv_sqrt_two_smul_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

end Diagonal

end VonNeumannAlgebra
