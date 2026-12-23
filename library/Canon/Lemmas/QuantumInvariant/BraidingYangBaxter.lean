/-
The braiding of a sum of highest weight modules satisfies the Yang–Baxter equation.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.QuantumInvariant.WeightProj

/-!
# The Yang–Baxter equation for the braiding

A matrix `c` with the two properties of `QuantumGroup.IsBraiding` on a sum `V` of highest weight
modules satisfies the Yang–Baxter equation on the tensor cube: both sides commute with the
lowering operators of the tensor cube, which is generated under them by the vectors `x ⊗ y ⊗ z`
with `z` singular, and on these both sides are `v ^ (κ + μ, ν) • z ⊗ c (x ⊗ y)`.

The tensor cube is the space of functions on `(ι × ι) × ι`, where `ι` indexes the basis of `V`.

## Main results

* `QuantumInvariant.cube12`, `QuantumInvariant.cube23`: a matrix on the tensor square acting on
  the first two and on the last two factors of the cube; they are the letters `0` and `1` of
  `QuantumInvariant.IsLinkValue.siteOp` on three strands
  (`QuantumInvariant.siteOp_three_zero_eq_submatrix`,
  `QuantumInvariant.siteOp_three_one_eq_submatrix`).
* `QuantumGroup.cubeF`: the lowering operators `Δ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the cube; a braiding
  on either pair of factors commutes with them (`QuantumGroup.IsBraiding.cube12_mul_cubeF`,
  `QuantumGroup.IsBraiding.cube23_mul_cubeF`).
* `QuantumGroup.tensorWeightVectors`: the vectors of given total weight of the tensor square.
  They are combinations of products of weight vectors
  (`QuantumGroup.tensorWeightVectors_le_span`), and a braiding preserves them.
* `QuantumGroup.IsBraiding.cube12_cube23_mulVec`: two braidings move a singular vector `z` of
  weight `ν` from the right of a vector `t` of total weight `θ` to its left, with the scalar
  `v ^ (θ, ν)`.
* `QuantumGroup.IsBraiding.yangBaxter`: the Yang–Baxter equation for the letters `0` and `1` on
  three strands.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The tensor cube -/

/-- The states of three slots as a pair of values, for the slots `0` and `1`, and a value for the
slot `2`. -/
def cubeEquiv (ι : Type*) : (Fin 3 → ι) ≃ (ι × ι) × ι where
  toFun f := ((f 0, f 1), f 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv f := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl

/-- A matrix on pairs acting on the first two factors of the tensor cube, whose basis is indexed
by `(ι × ι) × ι`. -/
def cube12 (X : Matrix (ι × ι) (ι × ι) K) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) K :=
  X ⊗ₖ (1 : Matrix ι ι K)

/-- A matrix on pairs acting on the last two factors of the tensor cube, whose basis is indexed
by `(ι × ι) × ι`. -/
def cube23 (X : Matrix (ι × ι) (ι × ι) K) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) K :=
  ((1 : Matrix ι ι K) ⊗ₖ X).submatrix (Equiv.prodAssoc ι ι ι) (Equiv.prodAssoc ι ι ι)

omit [Fintype ι] in
/-- On three strands the letter `0` is a matrix acting on the first two factors of the cube. -/
theorem siteOp_three_zero_eq_submatrix (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp (n := 3) 0 X = (cube12 X).submatrix (cubeEquiv ι) (cubeEquiv ι) := by
  ext f g
  rw [siteOp_three_zero, Matrix.submatrix_apply, cube12, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  change (if f 2 = g 2 then X (f 0, f 1) (g 0, g 1) else 0) =
    X (f 0, f 1) (g 0, g 1) * if f 2 = g 2 then 1 else 0
  rw [mul_ite, mul_one, mul_zero]

omit [Fintype ι] in
/-- On three strands the letter `1` is a matrix acting on the last two factors of the cube. -/
theorem siteOp_three_one_eq_submatrix (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp (n := 3) 1 X = (cube23 X).submatrix (cubeEquiv ι) (cubeEquiv ι) := by
  ext f g
  rw [siteOp_three_one, Matrix.submatrix_apply, cube23, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  change (if f 0 = g 0 then X (f 1, f 2) (g 1, g 2) else 0) =
    (if f 0 = g 0 then 1 else 0) * X (f 1, f 2) (g 1, g 2)
  rw [ite_mul, one_mul, zero_mul]

/-- The vectors `t ⊗ z` of the tensor cube, as a linear map in the vector `t` of the tensor
square. -/
def cubeTensorRight (z : ι → K) : (ι × ι → K) →ₗ[K] ((ι × ι) × ι → K) where
  toFun t q := t q.1 * z q.2
  map_add' t t' := by
    funext q
    exact add_mul _ _ _
  map_smul' r t := by
    funext q
    exact mul_assoc _ _ _

/-- The vectors `z ⊗ t` of the tensor cube, as a linear map in the vector `t` of the tensor
square. -/
def cubeTensorLeft (z : ι → K) : (ι × ι → K) →ₗ[K] ((ι × ι) × ι → K) where
  toFun t q := z q.1.1 * t (q.1.2, q.2)
  map_add' t t' := by
    funext q
    exact mul_add _ _ _
  map_smul' r t := by
    funext q
    exact mul_left_comm _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The two ways of writing `x ⊗ y ⊗ z`: as `(x ⊗ y) ⊗ z` and as `x ⊗ (y ⊗ z)`. -/
theorem cubeTensorRight_pure (x y z : ι → K) :
    cubeTensorRight z (fun p : ι × ι => x p.1 * y p.2) =
      cubeTensorLeft x fun p : ι × ι => y p.1 * z p.2 := by
  funext q
  exact mul_assoc _ _ _

/-- A matrix acting on the first two factors of the cube, on a vector `t ⊗ z`. -/
theorem cube12_mulVec (X : Matrix (ι × ι) (ι × ι) K) (t : ι × ι → K) (z : ι → K) :
    (cube12 X).mulVec (cubeTensorRight z t) = cubeTensorRight z (X.mulVec t) := by
  show (cube12 X).mulVec (fun q : (ι × ι) × ι => t q.1 * z q.2) =
    fun q : (ι × ι) × ι => X.mulVec t q.1 * z q.2
  rw [cube12, kronecker_mulVec_pure, Matrix.one_mulVec]

/-- A matrix acting on the last two factors of the cube, on a vector `x ⊗ t`. -/
theorem cube23_mulVec (X : Matrix (ι × ι) (ι × ι) K) (x : ι → K) (t : ι × ι → K) :
    (cube23 X).mulVec (cubeTensorLeft x t) = cubeTensorLeft x (X.mulVec t) := by
  have h : (fun q : (ι × ι) × ι => x q.1.1 * t (q.1.2, q.2)) ∘ (Equiv.prodAssoc ι ι ι).symm =
      fun r : ι × (ι × ι) => x r.1 * t r.2 := by
    funext r
    rfl
  show (cube23 X).mulVec (fun q : (ι × ι) × ι => x q.1.1 * t (q.1.2, q.2)) =
    fun q : (ι × ι) × ι => x q.1.1 * X.mulVec t (q.1.2, q.2)
  rw [cube23, Matrix.submatrix_mulVec_equiv, h, kronecker_mulVec_pure, Matrix.one_mulVec]
  rfl

end QuantumInvariant

namespace QuantumGroup

open QuantumInvariant IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-! ### The lowering operators of the tensor cube -/

/-- The matrix of `F_i` on the tensor cube of the module `ρ`, for the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` applied twice: `Δ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, with the basis of the
cube indexed by `(ι × ι) × ι`. -/
noncomputable def cubeF (i : I) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) K :=
  tensorF C s ρ i ⊗ₖ ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
    (1 : Matrix (ι × ι) (ι × ι) K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)

/-- Coassociativity for `F_i`: the lowering operator of the cube is also
`F_i ⊗ Δ K_i⁻¹ + 1 ⊗ Δ F_i`. -/
theorem cubeF_eq_submatrix (i : I) :
    cubeF C s ρ i =
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
          tensorK C s ρ (-Finsupp.single i 1) +
        (1 : Matrix ι ι K) ⊗ₖ tensorF C s ρ i).submatrix
        (Equiv.prodAssoc ι ι ι) (Equiv.prodAssoc ι ι ι) := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  rw [cubeF, ← Matrix.one_kronecker_one (α := K) (m := ι) (n := ι)]
  simp only [tensorF, tensorK, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  ring

variable {C s ρ} in
/-- A braiding on the first two factors commutes with the lowering operators of the cube. -/
theorem IsBraiding.cube12_mul_cubeF {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c)
    (i : I) : cube12 c * cubeF C s ρ i = cubeF C s ρ i * cube12 c := by
  rw [cube12, cubeF, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hc.2.1 i]

variable {C s ρ} in
/-- A braiding on the last two factors commutes with the lowering operators of the cube. -/
theorem IsBraiding.cube23_mul_cubeF {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c)
    (i : I) : cube23 c * cubeF C s ρ i = cubeF C s ρ i * cube23 c := by
  rw [cube23, cubeF_eq_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hc.2.1 i, hc.2.2.1 (-Finsupp.single i 1)]

/-! ### The total weight on the tensor square -/

/-- The vectors of total weight `θ` of the tensor square of the module `ρ`: each `K_i ⊗ K_i`
multiplies them by `v ^ (d i * θ i)`. -/
def tensorWeightVectors (θ : I → ℤ) : Submodule K (ι × ι → K) where
  carrier := {t | ∀ i, (tensorK C s ρ (Finsupp.single i 1)).mulVec t =
    (((s ^ C.index) ^ ((C.d i : ℤ) * θ i) : Kˣ) : K) • t}
  add_mem' := fun {x y} hx hy i => by rw [Matrix.mulVec_add, hx i, hy i, smul_add]
  zero_mem' := fun i => by rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := fun a x hx i => by rw [Matrix.mulVec_smul, hx i, smul_comm]

variable {C s ρ} in
/-- The product of a vector of weight `α` and a vector of weight `β` has total weight
`α + β`. -/
theorem pure_mem_tensorWeightVectors {α β : I → ℤ} {a b : ι → K}
    (ha : a ∈ weightVectors C s ρ α) (hb : b ∈ weightVectors C s ρ β) :
    (fun p : ι × ι => a p.1 * b p.2) ∈ tensorWeightVectors C s ρ (α + β) := by
  intro i
  rw [tensorK, kronecker_mulVec_pure, ha i, hb i]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, zpow_add, Units.val_mul]
  ring

variable {C s ρ} in
/-- A braiding preserves the total weight. -/
theorem IsBraiding.mulVec_mem_tensorWeightVectors {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) {θ : I → ℤ} {t : ι × ι → K}
    (ht : t ∈ tensorWeightVectors C s ρ θ) : c.mulVec t ∈ tensorWeightVectors C s ρ θ := by
  intro i
  rw [Matrix.mulVec_mulVec, ← hc.2.2.1, ← Matrix.mulVec_mulVec, ht i, Matrix.mulVec_smul]

/-- When the parameter is not a root of unity, the spaces of vectors of given total weight of
the tensor square are independent. -/
theorem iSupIndep_tensorWeightVectors (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    iSupIndep (tensorWeightVectors C s ρ) := by
  have hcomm : ∀ i j : I, Commute
      (Matrix.toLin' (tensorK C s ρ (Finsupp.single i 1)))
      (Matrix.toLin' (tensorK C s ρ (Finsupp.single j 1))) := by
    intro i j
    show Matrix.toLin' _ ∘ₗ Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, tensorK, tensorK, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K, add_comm]
  have hle : ∀ θ : I → ℤ, tensorWeightVectors C s ρ θ ≤
      ⨅ i, Module.End.maxGenEigenspace (Matrix.toLin' (tensorK C s ρ (Finsupp.single i 1)))
        (((s ^ C.index) ^ ((C.d i : ℤ) * θ i) : Kˣ) : K) := by
    intro θ t ht
    rw [Submodule.mem_iInf]
    intro i
    refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
    rw [Matrix.toLin'_apply]
    exact ht i
  have h1 := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i : I => Matrix.toLin' (tensorK C s ρ (Finsupp.single i 1)))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  exact (h1.comp (injective_zpow_d_mul hq)).mono hle

variable {C s ρ} in
/-- In a module that is the sum of its weight spaces, a subspace of the tensor square that
contains the products of two weight vectors is the whole tensor square. -/
theorem eq_top_of_pure_weightVectors_mem (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (W : Submodule K (ι × ι → K))
    (h : ∀ (α β : I → ℤ) (a b : ι → K), a ∈ weightVectors C s ρ α → b ∈ weightVectors C s ρ β →
      (fun p : ι × ι => a p.1 * b p.2) ∈ W) : W = ⊤ := by
  have h1 : ∀ (β : I → ℤ) (b : ι → K), b ∈ weightVectors C s ρ β → ∀ x : ι → K,
      (fun p : ι × ι => x p.1 * b p.2) ∈ W := by
    intro β b hb x
    have hx : x ∈ ⨆ μ, weightVectors C s ρ μ := by
      rw [hW]
      trivial
    refine Submodule.iSup_induction _ (motive := fun x => (fun p : ι × ι => x p.1 * b p.2) ∈ W)
      hx (fun α a ha => h α β a b ha hb) ?_ fun u v hu hv => ?_
    · have h0 : (fun p : ι × ι => (0 : ι → K) p.1 * b p.2) = 0 := by
        funext p
        exact zero_mul _
      rw [h0]
      exact W.zero_mem
    · have h0 : (fun p : ι × ι => (u + v) p.1 * b p.2) =
          (fun p : ι × ι => u p.1 * b p.2) + fun p : ι × ι => v p.1 * b p.2 := by
        funext p
        exact add_mul _ _ _
      rw [h0]
      exact W.add_mem hu hv
  have h2 : ∀ x y : ι → K, (fun p : ι × ι => x p.1 * y p.2) ∈ W := by
    intro x y
    have hy : y ∈ ⨆ μ, weightVectors C s ρ μ := by
      rw [hW]
      trivial
    refine Submodule.iSup_induction _ (motive := fun y => (fun p : ι × ι => x p.1 * y p.2) ∈ W)
      hy (fun β b hb => h1 β b hb x) ?_ fun u v hu hv => ?_
    · have h0 : (fun p : ι × ι => x p.1 * (0 : ι → K) p.2) = 0 := by
        funext p
        exact mul_zero _
      rw [h0]
      exact W.zero_mem
    · have h0 : (fun p : ι × ι => x p.1 * (u + v) p.2) =
          (fun p : ι × ι => x p.1 * u p.2) + fun p : ι × ι => x p.1 * v p.2 := by
        funext p
        exact mul_add _ _ _
      rw [h0]
      exact W.add_mem hu hv
  rw [eq_top_iff]
  intro T _
  have hT : T = ∑ q : ι × ι, T q • fun p : ι × ι =>
      (Pi.single q.1 1 : ι → K) p.1 * (Pi.single q.2 1 : ι → K) p.2 := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      have h1 : (Pi.single q.1 1 : ι → K) p.1 * (Pi.single q.2 1 : ι → K) p.2 = 0 := by
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hq (Prod.ext h1.symm h2.symm)
          rw [Pi.single_eq_of_ne h2, mul_zero]
        · rw [Pi.single_eq_of_ne h1, zero_mul]
      rw [Pi.smul_apply, h1, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  rw [hT]
  exact W.sum_mem fun q _ => W.smul_mem _ (h2 _ _)

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of unity,
a vector of total weight `θ` of the tensor square is a combination of products of a vector of
weight `α` and a vector of weight `β` with `α + β = θ`. -/
theorem tensorWeightVectors_le_span (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (θ : I → ℤ) :
    tensorWeightVectors C s ρ θ ≤ Submodule.span K {t | ∃ (α β : I → ℤ) (a b : ι → K),
      α + β = θ ∧ a ∈ weightVectors C s ρ α ∧ b ∈ weightVectors C s ρ β ∧
        t = fun p : ι × ι => a p.1 * b p.2} := by
  set S : (I → ℤ) → Submodule K (ι × ι → K) := fun θ =>
    Submodule.span K {t | ∃ (α β : I → ℤ) (a b : ι → K),
      α + β = θ ∧ a ∈ weightVectors C s ρ α ∧ b ∈ weightVectors C s ρ β ∧
        t = fun p : ι × ι => a p.1 * b p.2} with hS
  have hST : ∀ θ, S θ ≤ tensorWeightVectors C s ρ θ := by
    intro θ
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, β, a, b, rfl, ha, hb, rfl⟩
    exact pure_mem_tensorWeightVectors ha hb
  have htop : ⨆ θ, S θ = ⊤ := by
    refine eq_top_of_pure_weightVectors_mem hW _ fun α β a b ha hb => ?_
    exact Submodule.mem_iSup_of_mem (α + β)
      (Submodule.subset_span ⟨α, β, a, b, rfl, ha, hb, rfl⟩)
  intro t ht
  have ht' : t ∈ S θ ⊔ ⨆ (θ') (_ : θ' ≠ θ), S θ' := by
    rw [← iSup_split_single, htop]
    trivial
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 ht'
  have hw' : w ∈ ⨆ (θ') (_ : θ' ≠ θ), tensorWeightVectors C s ρ θ' :=
    (iSup₂_mono fun θ' _ => hST θ') hw
  have hwθ : w ∈ tensorWeightVectors C s ρ θ := by
    have h := Submodule.sub_mem _ ht (hST θ hy)
    rwa [add_sub_cancel_left] at h
  have hw0 : w = 0 :=
    Submodule.disjoint_def.1 (iSupIndep_tensorWeightVectors C s ρ hq θ) w hwθ hw'
  rw [hw0, add_zero]
  exact hy

/-! ### The braiding past a singular vector -/

variable {C s ρ} in
/-- Two braidings move a singular vector `z` of weight `ν` from the right of `a ⊗ b` to its left,
at the cost of the scalar `v ^ (α + β, ν)`, when `a` has weight `α` and `b` has weight `β`. -/
theorem IsBraiding.cube12_cube23_mulVec_pure {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) {α β ν : I → ℤ} {a b z : ι → K}
    (ha : a ∈ weightVectors C s ρ α) (hb : b ∈ weightVectors C s ρ β)
    (hz : IsWeightVector C s ρ ν z) (hzs : IsSingular C s ρ z) :
    (cube12 c).mulVec ((cube23 c).mulVec
        (cubeTensorRight z fun p : ι × ι => a p.1 * b p.2)) =
      ((s ^ C.scaledWeightForm (α + β) ν : Kˣ) : K) •
        cubeTensorLeft z fun p : ι × ι => a p.1 * b p.2 := by
  rw [cubeTensorRight_pure, cube23_mulVec, hc.2.2.2 β ν b z hb hz hzs, map_smul,
    ← cubeTensorRight_pure, Matrix.mulVec_smul, cube12_mulVec, hc.2.2.2 α ν a z ha hz hzs,
    map_smul, cubeTensorRight_pure, smul_smul, C.scaledWeightForm_add_left, zpow_add,
    Units.val_mul, mul_comm]

variable {C s ρ} in
/-- Two braidings move a singular vector `z` of weight `ν` from the right of a vector `t` of
total weight `θ` of the tensor square to its left, at the cost of the scalar `v ^ (θ, ν)`. -/
theorem IsBraiding.cube12_cube23_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) {ν : I → ℤ} {z : ι → K}
    (hz : IsWeightVector C s ρ ν z) (hzs : IsSingular C s ρ z) {θ : I → ℤ} {t : ι × ι → K}
    (ht : t ∈ tensorWeightVectors C s ρ θ) :
    (cube12 c).mulVec ((cube23 c).mulVec (cubeTensorRight z t)) =
      ((s ^ C.scaledWeightForm θ ν : Kˣ) : K) • cubeTensorLeft z t := by
  have hle : Submodule.span K {t | ∃ (α β : I → ℤ) (a b : ι → K),
      α + β = θ ∧ a ∈ weightVectors C s ρ α ∧ b ∈ weightVectors C s ρ β ∧
        t = fun p : ι × ι => a p.1 * b p.2} ≤
      LinearMap.eqLocus
        ((cube12 c).mulVecLin ∘ₗ (cube23 c).mulVecLin ∘ₗ cubeTensorRight z)
        (((s ^ C.scaledWeightForm θ ν : Kˣ) : K) • cubeTensorLeft z) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, β, a, b, rfl, ha, hb, rfl⟩
    exact hc.cube12_cube23_mulVec_pure ha hb hz hzs
  exact hle (tensorWeightVectors_le_span C s ρ hq hW θ ht)

/-! ### The Yang–Baxter equation -/

variable {C s ρ} in
/-- The Yang–Baxter equation on the tensor cube with basis indexed by `(ι × ι) × ι`. -/
theorem IsBraiding.cube_yangBaxter (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (col : ι → I → ℤ) (hρ : IsLinkValue.IsHighestWeightSum C s ρ col)
    {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c) :
    cube12 c * cube23 c * cube12 c = cube23 c * cube12 c * cube23 c := by
  have hW := hρ.iSup_weightVectors_eq_top hq
  have h12 : ∀ i, Commute (cube12 c) (cubeF C s ρ i) := fun i => hc.cube12_mul_cubeF i
  have h23 : ∀ i, Commute (cube23 c) (cubeF C s ρ i) := fun i => hc.cube23_mul_cubeF i
  have hAF : ∀ i, Commute (cube12 c * cube23 c * cube12 c) (cubeF C s ρ i) := fun i =>
    ((h12 i).mul_left (h23 i)).mul_left (h12 i)
  have hBF : ∀ i, Commute (cube23 c * cube12 c * cube23 c) (cubeF C s ρ i) := fun i =>
    ((h23 i).mul_left (h12 i)).mul_left (h23 i)
  have htop : LinearMap.eqLocus (cube12 c * cube23 c * cube12 c).mulVecLin
      (cube23 c * cube12 c * cube23 c).mulVecLin = ⊤ := by
    refine tensor_induction C s ρ hq col hρ (fun i => tensorF C s ρ i) _ ?_ ?_
    · intro t z ν hz hzs
      have h2 : LinearMap.eqLocus
          ((cube12 c * cube23 c * cube12 c).mulVecLin ∘ₗ cubeTensorRight z)
          ((cube23 c * cube12 c * cube23 c).mulVecLin ∘ₗ cubeTensorRight z) = ⊤ := by
        refine eq_top_of_pure_weightVectors_mem hW _ fun α β a b ha hb => ?_
        have hab := pure_mem_tensorWeightVectors ha hb
        have hA : (cube12 c * cube23 c * cube12 c).mulVec
            (cubeTensorRight z fun p : ι × ι => a p.1 * b p.2) =
            ((s ^ C.scaledWeightForm (α + β) ν : Kˣ) : K) •
              cubeTensorLeft z (c.mulVec fun p : ι × ι => a p.1 * b p.2) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [cube12_mulVec,
            hc.cube12_cube23_mulVec hq hW hz hzs (hc.mulVec_mem_tensorWeightVectors hab)]
        have hB : (cube23 c * cube12 c * cube23 c).mulVec
            (cubeTensorRight z fun p : ι × ι => a p.1 * b p.2) =
            ((s ^ C.scaledWeightForm (α + β) ν : Kˣ) : K) •
              cubeTensorLeft z (c.mulVec fun p : ι × ι => a p.1 * b p.2) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hc.cube12_cube23_mulVec hq hW hz hzs hab, Matrix.mulVec_smul, cube23_mulVec]
        exact hA.trans hB.symm
      have h3 : t ∈ LinearMap.eqLocus
          ((cube12 c * cube23 c * cube12 c).mulVecLin ∘ₗ cubeTensorRight z)
          ((cube23 c * cube12 c * cube23 c).mulVecLin ∘ₗ cubeTensorRight z) := by
        rw [h2]
        trivial
      exact h3
    · intro i T hT
      have hA := hAF i
      have hB := hBF i
      generalize cube12 c * cube23 c * cube12 c = A at hA hT ⊢
      generalize cube23 c * cube12 c * cube23 c = B at hB hT ⊢
      have hT' : A.mulVec T = B.mulVec T := hT
      show A.mulVec ((cubeF C s ρ i).mulVec T) = B.mulVec ((cubeF C s ρ i).mulVec T)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA.eq, hB.eq, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hT']
  refine matrix_ext_of_mulVec fun T => ?_
  have hT : T ∈ LinearMap.eqLocus (cube12 c * cube23 c * cube12 c).mulVecLin
      (cube23 c * cube12 c * cube23 c).mulVecLin := by
    rw [htop]
    trivial
  exact hT

/-- **Yang–Baxter.** A matrix with the two properties of the braiding of a sum of highest
weight modules satisfies the Yang–Baxter equation on the tensor cube. -/
theorem IsBraiding.yangBaxter (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) :
    siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c := by
  rw [siteOp_three_zero_eq_submatrix, siteOp_three_one_eq_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, hc.cube_yangBaxter hq col hρ]

end QuantumGroup
