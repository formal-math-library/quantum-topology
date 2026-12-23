import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.WeakClosure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Diagonal operators on `ℓ²`

The diagonal operators on `ℓ²(ι)` are the bounded operators that commute with all coordinate
projections; they multiply each coordinate by a number and form a maximal abelian von Neumann
algebra, a copy of the algebra `ℓ^∞(ι)` of bounded functions on `ι`.

## Main statements

* `DiagonalOperators.mem_diagonal_iff`: an operator is diagonal exactly when every coordinate
  vector is an eigenvector.
* `DiagonalOperators.centralizer_diagonal`: the diagonal operators are their own commutant.
* `DiagonalOperators.image_ofCLM_diagonal`: on `ℓ²(ℕ)` they are the weak operator closure of
  the union of the finite-dimensional algebras spanned by the identity and the first `n`
  coordinate projections.
* `DiagonalOperators.not_finiteDimensional_diagonal`: they are infinite-dimensional when `ι` is
  infinite.
* `DiagonalOperators.geomState`: a faithful normal state on the bounded operators on `ℓ²(ℕ)`,
  a weighted sum of the diagonal entries.
-/

open scoped InnerProductSpace

namespace DiagonalOperators

variable (ι : Type*) [DecidableEq ι]

/-- The projection of `ℓ²(ι)` onto the line of the `k`-th coordinate vector. -/
noncomputable def coordProj (k : ι) : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  InnerProductSpace.rankOne ℂ (lp.single 2 k (1 : ℂ)) (lp.single 2 k (1 : ℂ))

variable {ι}

/-- The coordinate projection keeps the `k`-th coordinate: `P_k f = f k • e_k`. -/
theorem coordProj_apply (k : ι) (f : lp (fun _ : ι => ℂ) 2) :
    coordProj ι k f = f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) := by
  rw [coordProj, InnerProductSpace.rankOne_apply, lp.inner_single_left]
  congr 1
  simp

/-- The coordinate projections are self-adjoint. -/
theorem star_coordProj (k : ι) : star (coordProj ι k) = coordProj ι k := by
  rw [coordProj, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- The coordinate projections are mutually orthogonal idempotents. -/
theorem coordProj_mul_coordProj (j k : ι) :
    coordProj ι j * coordProj ι k = if j = k then coordProj ι j else 0 := by
  ext f : 1
  change coordProj ι j (coordProj ι k f) = _
  rw [coordProj_apply k f, map_smul, coordProj_apply j]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, lp.single_apply_self, one_smul, coordProj_apply]
  · rw [if_neg h, lp.single_apply_ne _ _ _ h, zero_smul, smul_zero]
    rfl

/-- Two bounded operators on `ℓ²(ι)` that agree on the coordinate vectors are equal. -/
theorem ext_single {x y : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2}
    (h : ∀ k, x (lp.single 2 k (1 : ℂ)) = y (lp.single 2 k (1 : ℂ))) : x = y := by
  have hfact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  ext f : 1
  have hsum := lp.hasSum_single (p := 2) (by norm_num) f
  have hx := x.hasSum hsum
  have hy := y.hasSum hsum
  have heq : (fun k => x (lp.single 2 k (f k))) = fun k => y (lp.single 2 k (f k)) := by
    funext k
    have hsmul : (lp.single 2 k (f k) : lp (fun _ : ι => ℂ) 2) =
        f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, h k]
  rw [heq] at hx
  exact hx.unique hy

variable (ι)

/-- The von Neumann algebra of diagonal operators on `ℓ²(ι)`: the operators commuting with every
coordinate projection. It is the algebra `ℓ^∞(ι)` of bounded functions on `ι` acting by
multiplication, see `mem_diagonal_iff`. -/
noncomputable def diagonal : VonNeumannAlgebra (lp (fun _ : ι => ℂ) 2) :=
  VonNeumannAlgebra.ofCommutant (Set.range (coordProj ι))

variable {ι}

/-- An operator is diagonal exactly when it commutes with the coordinate projections. -/
theorem mem_diagonal_iff_commute {x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2} :
    x ∈ diagonal ι ↔ ∀ k, coordProj ι k * x = x * coordProj ι k := by
  rw [diagonal, VonNeumannAlgebra.mem_ofCommutant_of_star_mem]
  · exact ⟨fun h k => h _ ⟨k, rfl⟩, fun h g ⟨k, hk⟩ => hk ▸ h k⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k, (star_coordProj k).symm⟩

/-- An operator is diagonal exactly when every coordinate vector is an eigenvector: it multiplies
the `k`-th coordinate by a number `f k`. -/
theorem mem_diagonal_iff {x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2} :
    x ∈ diagonal ι ↔ ∃ f : ι → ℂ, ∀ k,
      x (lp.single 2 k (1 : ℂ)) = f k • (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) := by
  rw [mem_diagonal_iff_commute]
  constructor
  · intro h
    refine ⟨fun k => x (lp.single 2 k (1 : ℂ)) k, fun k => ?_⟩
    have h1 := congrArg
      (fun T : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 => T (lp.single 2 k (1 : ℂ)))
      (h k)
    change coordProj ι k (x (lp.single 2 k (1 : ℂ))) =
      x (coordProj ι k (lp.single 2 k (1 : ℂ))) at h1
    rw [coordProj_apply k (lp.single 2 k (1 : ℂ)), lp.single_apply_self, one_smul,
      coordProj_apply] at h1
    exact h1.symm
  · rintro ⟨f, hf⟩ k
    refine ext_single fun j => ?_
    change coordProj ι k (x (lp.single 2 j (1 : ℂ))) =
      x (coordProj ι k (lp.single 2 j (1 : ℂ)))
    rw [hf j, map_smul, coordProj_apply k (lp.single 2 j (1 : ℂ))]
    by_cases hjk : k = j
    · subst hjk
      rw [lp.single_apply_self, one_smul, hf k]
    · rw [lp.single_apply_ne _ _ _ hjk, zero_smul, smul_zero, map_zero]

/-- The coordinate projections are diagonal. -/
theorem coordProj_mem_diagonal (k : ι) : coordProj ι k ∈ diagonal ι := by
  rw [mem_diagonal_iff_commute]
  intro j
  rw [coordProj_mul_coordProj, coordProj_mul_coordProj]
  by_cases h : j = k
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Diagonal operators commute with each other. -/
theorem mul_comm_of_mem_diagonal {x y : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2}
    (hx : x ∈ diagonal ι) (hy : y ∈ diagonal ι) : x * y = y * x := by
  obtain ⟨f, hf⟩ := mem_diagonal_iff.mp hx
  obtain ⟨g, hg⟩ := mem_diagonal_iff.mp hy
  refine ext_single fun k => ?_
  change x (y (lp.single 2 k (1 : ℂ))) = y (x (lp.single 2 k (1 : ℂ)))
  rw [hg k, hf k, map_smul, map_smul, hf k, hg k, smul_smul, smul_smul, mul_comm]

/-- The diagonal operators are their own commutant: they form a maximal abelian algebra. -/
theorem centralizer_diagonal :
    Set.centralizer (diagonal ι : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) =
      (diagonal ι : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_diagonal_iff_commute.mpr fun k => hx _ (coordProj_mem_diagonal k)
  · intro x hx y hy
    exact mul_comm_of_mem_diagonal hy hx

/-! ### Approximation of the diagonal operators on `ℓ²(ℕ)` -/

/-- The identity together with the coordinate projections `P_k`, `k < n`, on `ℓ²(ℕ)`. -/
noncomputable def diagSet (n : ℕ) :
    Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
  insert 1 (coordProj ℕ '' Set.Iio n)

/-- The set `diagSet n` is finite. -/
theorem finite_diagSet (n : ℕ) : (diagSet n).Finite :=
  ((Set.finite_Iio n).image _).insert 1

/-- The sets `diagSet n` increase with `n`. -/
theorem diagSet_mono {m n : ℕ} (h : m ≤ n) : diagSet m ⊆ diagSet n :=
  Set.insert_subset_insert (Set.image_mono fun _ hk => lt_of_lt_of_le hk h)

/-- The span of the identity and the coordinate projections `P_k`, `k < n`: the diagonal
operators that are constant from the `n`-th coordinate on, a finite-dimensional `*`-algebra. -/
noncomputable def diagAlg (n : ℕ) :
    StarSubalgebra ℂ (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
  WeakClosure.spanStarSubalgebra (diagSet n) (Submodule.subset_span (Set.mem_insert _ _))
    (by
      rintro a (rfl | ⟨i, hi, rfl⟩) b hb
      · rw [one_mul]
        exact Submodule.subset_span hb
      · rcases hb with rfl | ⟨j, hj, rfl⟩
        · rw [mul_one]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
        · rw [coordProj_mul_coordProj]
          by_cases h : i = j
          · rw [if_pos h]
            exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
          · rw [if_neg h]
            exact Submodule.zero_mem _)
    (by
      rintro a (rfl | ⟨i, hi, rfl⟩)
      · rw [star_one]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [star_coordProj]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))

/-- The algebras `diagAlg n` increase with `n`. -/
theorem diagAlg_mono : Monotone diagAlg :=
  fun _ _ h _ ha => Submodule.span_mono (diagSet_mono h) ha

/-- Each algebra `diagAlg n` is finite-dimensional. -/
theorem finiteDimensional_diagAlg (n : ℕ) : FiniteDimensional ℂ (diagAlg n) :=
  FiniteDimensional.span_of_finite ℂ (finite_diagSet n)

/-- The operators commuting with all the algebras `diagAlg n` are the diagonal operators. -/
theorem centralizer_iUnion_diagAlg :
    Set.centralizer (⋃ n, (diagAlg n :
        Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2))) =
      (diagonal ℕ : Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) := by
  apply Set.Subset.antisymm
  · intro y hy
    refine mem_diagonal_iff_commute.mpr fun k => hy _ (Set.mem_iUnion.mpr ⟨k + 1, ?_⟩)
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, Nat.lt_succ_self k, rfl⟩)
  · intro y hy a ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    have hn' : a ∈ Submodule.span ℂ (diagSet n) := hn
    clear ha hn
    induction hn' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨k, -, rfl⟩
      · rw [one_mul, mul_one]
      · exact mem_diagonal_iff_commute.mp hy k
    | zero => rw [zero_mul, mul_zero]
    | add x z _ _ hx hz => rw [add_mul, mul_add, hx, hz]
    | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- The diagonal operators on `ℓ²(ℕ)` are the weak operator closure of the union of the
finite-dimensional algebras `diagAlg n`. -/
theorem image_ofCLM_diagonal :
    (ContinuousLinearMapWOT.ofCLM '' (diagonal ℕ :
        Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) :
      Set (lp (fun _ : ℕ => ℂ) 2 →WOT[ℂ] lp (fun _ : ℕ => ℂ) 2)) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (diagAlg n :
        Set (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2))) := by
  rw [WeakClosure.closure_image_iUnion diagAlg diagAlg_mono, centralizer_iUnion_diagAlg,
    centralizer_diagonal]

/-! ### Diagonal entries, infinite-dimensionality and a faithful normal state on `ℓ²(ℕ)`

On `ℓ²(ℕ)` the vectors `geomVec n = (4/5) (3/5)^n e_n` have square-summable norms with sum `1`,
and `geomState x = ∑ ⟪geomVec n, x (geomVec n)⟫ = ∑ (16/25) (9/25)^n ⟪e_n, x e_n⟫` is a state
that does not vanish on `star x * x` unless `x = 0`. -/

/-- The coordinate vectors are unit vectors. -/
theorem norm_single_one (k : ι) : ‖(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

/-- The diagonal entry `⟪e_k, x e_k⟫` of an operator is the `k`-th coordinate of `x e_k`. -/
theorem inner_single_apply (x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) (k : ι) :
    ⟪(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2), x (lp.single 2 k (1 : ℂ))⟫_ℂ =
      x (lp.single 2 k (1 : ℂ)) k := by
  rw [lp.inner_single_left]
  simp

/-- The diagonal entries of a coordinate projection: `⟪e_k, P_j e_k⟫` is `1` for `k = j` and `0`
otherwise. -/
theorem inner_single_coordProj (j k : ι) :
    ⟪(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2), coordProj ι j (lp.single 2 k (1 : ℂ))⟫_ℂ =
      if k = j then 1 else 0 := by
  rw [inner_single_apply, coordProj_apply]
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

/-- The diagonal entries of `star x * x` are the squared norms of the columns of `x`. -/
theorem inner_single_star_mul_self (x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)
    (k : ι) :
    ⟪(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2),
        (star x * x) (lp.single 2 k (1 : ℂ))⟫_ℂ =
      ((‖x (lp.single 2 k (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The diagonal operators on `ℓ²(ι)` are infinite-dimensional when `ι` is infinite: the
coordinate projections are linearly independent. -/
theorem not_finiteDimensional_diagonal [Infinite ι] :
    ¬ FiniteDimensional ℂ (diagonal ι).toStarSubalgebra := by
  intro h
  let Ψ : (diagonal ι).toStarSubalgebra →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x k => (x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)
        (lp.single 2 k (1 : ℂ)) k
      map_add' := fun x y => by
        funext k
        simp
      map_smul' := fun c x => by
        funext k
        simp }
  have hv : LinearIndependent ℂ fun k : ι =>
      (⟨coordProj ι k, coordProj_mem_diagonal k⟩ : (diagonal ι).toStarSubalgebra) := by
    apply LinearIndependent.of_comp Ψ
    have he : (Ψ ∘ fun k : ι =>
        (⟨coordProj ι k, coordProj_mem_diagonal k⟩ : (diagonal ι).toStarSubalgebra)) =
        fun k : ι => Pi.single k (1 : ℂ) := by
      funext k j
      change coordProj ι k (lp.single 2 j (1 : ℂ)) j = _
      rw [coordProj_apply]
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk]
    rw [he]
    exact Pi.linearIndependent_single_one ι ℂ
  have := hv.finite
  exact not_finite ι

/-- The vectors `(4/5) (3/5)^n e_n` of `ℓ²(ℕ)`; the squares of their norms add up to `1`. -/
noncomputable def geomVec (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 :=
  (((4 / 5 * (3 / 5) ^ n : ℝ)) : ℂ) • (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)

/-- The state `x ↦ ∑ ⟪geomVec n, x (geomVec n)⟫` on the bounded operators on `ℓ²(ℕ)`. -/
noncomputable def geomState (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) : ℂ :=
  ∑' n, ⟪geomVec n, x (geomVec n)⟫_ℂ

/-- The squared norms of the vectors `geomVec n` form a geometric sequence. -/
theorem norm_sq_geomVec (n : ℕ) : ‖geomVec n‖ ^ 2 = 16 / 25 * (9 / 25) ^ n := by
  rw [geomVec, norm_smul, norm_single_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- The squared norms of the vectors `geomVec n` are summable. -/
theorem summable_norm_sq_geomVec : Summable fun n => ‖geomVec n‖ ^ 2 := by
  simp only [norm_sq_geomVec]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The terms of `geomState x` are the weighted diagonal entries of `x`. -/
theorem inner_geomVec (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    ⟪geomVec n, x (geomVec n)⟫_ℂ = 16 / 25 * (9 / 25) ^ n *
      ⟪(lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2), x (lp.single 2 n (1 : ℂ))⟫_ℂ := by
  rw [geomVec, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
  congr 1
  push_cast
  rw [mul_mul_mul_comm, ← pow_two, ← pow_two, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- The state `geomState` takes the value `1` at the identity. -/
theorem geomState_one : geomState 1 = 1 := by
  have h : ∀ n : ℕ, ⟪geomVec n, (1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (geomVec n)⟫_ℂ = 16 / 25 * (9 / 25 : ℂ) ^ n := by
    intro n
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_sq_geomVec]
    push_cast
    ring
  have hlt : ‖(9 / 25 : ℂ)‖ < 1 := by
    rw [show (9 / 25 : ℂ) = ((9 / 25 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  simp only [geomState, h]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hlt]
  norm_num

/-- The state `geomState` is faithful: it vanishes at `star x * x` only for `x = 0`. -/
theorem eq_zero_of_geomState_star_mul_self
    {x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2}
    (h : geomState (star x * x) = 0) : x = 0 := by
  have h1 : geomState (star x * x) = ((∑' n : ℕ, 16 / 25 * (9 / 25) ^ n *
      ‖x (lp.single 2 n (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp only [geomState, inner_geomVec, inner_single_star_mul_self]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [h1, Complex.ofReal_eq_zero] at h
  have hnn : ∀ n : ℕ, 0 ≤ (16 / 25 * (9 / 25) ^ n * ‖x (lp.single 2 n (1 : ℂ))‖ ^ 2 : ℝ) :=
    fun n => by positivity
  have hsum : Summable fun n : ℕ =>
      (16 / 25 * (9 / 25) ^ n * ‖x (lp.single 2 n (1 : ℂ))‖ ^ 2 : ℝ) := by
    refine Summable.of_nonneg_of_le hnn (fun n => ?_)
      (((summable_geometric_of_lt_one (r := 9 / 25) (by norm_num) (by norm_num)).mul_left
        (16 / 25)).mul_right (‖x‖ ^ 2))
    have hle : ‖x (lp.single 2 n (1 : ℂ))‖ ≤ ‖x‖ := by
      have := x.le_opNorm (lp.single 2 n (1 : ℂ))
      rwa [norm_single_one, mul_one] at this
    gcongr
  have hzero := (hasSum_zero_iff_of_nonneg hnn).1 (h ▸ hsum.hasSum)
  refine ext_single fun k => ?_
  have hk := congrFun hzero k
  simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, norm_eq_zero] at hk
  rw [zero_apply]
  rcases hk with hk | hk
  · rcases hk with hk | hk
    · norm_num at hk
    · norm_num at hk
  · exact hk

end DiagonalOperators
