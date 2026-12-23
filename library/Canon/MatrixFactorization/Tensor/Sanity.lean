import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Basic.Sanity
import Canon.MatrixFactorization.Operations
import Canon.MatrixFactorization.OfMatrix

/-!
# Tests for the tensor product of graded factorizations

The differential of `M ⊗ N` on `m ⊗ n`, for a basis element `m` of parity `i`, is
`d m ⊗ n + (-1)ⁱ m ⊗ d n`; it is computed on the basis elements of the tensor product of two
rank one factorizations `{a₁, b₁}` and `{a₂, b₂}`, which is the factorization of rank two with the
matrices `(a₁, b₂; a₂, -b₁)` and `(b₁, b₂; a₂, -a₁)`. Shifting the first factor changes the sign
of the whole differential, the sum without signs is not the differential, and the product of
factorizations of `w` and `-w` is a complex.
-/

namespace MatrixFactorization

section

open CategoryTheory MvPolynomial TensorProduct

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- Value. On `m ⊗ y`, for a basis element `m` of parity `i`, the differential of the tensor
product is `d m ⊗ y + (-1)ⁱ m ⊗ d y`. -/
theorem GradedFactorization.tensor_d_basis_tmul (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen) (y : N.carrier) :
    (M.tensor N).d (M.basis g ⊗ₜ[MvPolynomial ι ℚ] y)
      = M.d (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] y
        + paritySign (M.parity g) • (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.d y) := by
  have key : (M.tensor N).d (M.basis g ⊗ₜ[MvPolynomial ι ℚ] y)
      = M.d (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] y
        + M.sign (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] N.d y := rfl
  rw [key, GradedFactorization.sign, Module.Basis.constr_basis, TensorProduct.smul_tmul']

/-- The differential of `{a, b}` takes the even basis element to `a` times the odd one. -/
theorem koszul_d_basis_zero (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (0 : Fin 2))
      = a • (koszul n a b k ha hb).basis (1 : Fin 2) := by
  show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
    = a • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
  funext i
  fin_cases i <;> simp [Matrix.mulVec]

/-- The differential of `{a, b}` takes the odd basis element to `b` times the even one. -/
theorem koszul_d_basis_one (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (1 : Fin 2))
      = b • (koszul n a b k ha hb).basis (0 : Fin 2) := by
  show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1)
    = b • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0
  funext i
  fin_cases i <;> simp [Matrix.mulVec]

/-- Example. The differential of `{a, b} ⊗ N` on `e₀ ⊗ y` and on `e₁ ⊗ y`, for the even basis
element `e₀` and the odd basis element `e₁` of `{a, b}`: the term with the differential of `N`
carries a sign exactly on `e₁ ⊗ y`. -/
theorem koszul_tensor_d_tmul (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (N : GradedFactorization ι n w) (y : N.carrier) :
    let K := koszul n a b k ha hb
    let e₀ := K.basis (0 : Fin 2)
    let e₁ := K.basis (1 : Fin 2)
    (K.tensor N).d (e₀ ⊗ₜ[MvPolynomial ι ℚ] y)
      = a • (e₁ ⊗ₜ[MvPolynomial ι ℚ] y) + e₀ ⊗ₜ[MvPolynomial ι ℚ] N.d y
    ∧ (K.tensor N).d (e₁ ⊗ₜ[MvPolynomial ι ℚ] y)
      = b • (e₀ ⊗ₜ[MvPolynomial ι ℚ] y) - e₁ ⊗ₜ[MvPolynomial ι ℚ] N.d y := by
  intro K e₀ e₁
  have e0 : ((koszul n a b k ha hb).tensor N).d
        ((koszul n a b k ha hb).basis (0 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
      = (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (0 : Fin 2))
          ⊗ₜ[MvPolynomial ι ℚ] y
        + (1 : ℤ) • ((koszul n a b k ha hb).basis (0 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] N.d y) :=
    GradedFactorization.tensor_d_basis_tmul (koszul n a b k ha hb) N (0 : Fin 2) y
  have e1 : ((koszul n a b k ha hb).tensor N).d
        ((koszul n a b k ha hb).basis (1 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
      = (koszul n a b k ha hb).d ((koszul n a b k ha hb).basis (1 : Fin 2))
          ⊗ₜ[MvPolynomial ι ℚ] y
        + (-1 : ℤ) • ((koszul n a b k ha hb).basis (1 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] N.d y) :=
    GradedFactorization.tensor_d_basis_tmul (koszul n a b k ha hb) N (1 : Fin 2) y
  refine ⟨?_, ?_⟩
  · rw [e0, koszul_d_basis_zero, one_smul, TensorProduct.smul_tmul']
  · rw [e1, koszul_d_basis_one, neg_one_zsmul, TensorProduct.smul_tmul', sub_eq_add_neg]

/-- Example. The differential of `{a₁, b₁} ⊗ {a₂, b₂}` on the element `e₁ ⊗ e₁` of its basis,
`e₁` the odd basis element of each factor. -/
theorem koszul_tensor_koszul_d (n : ℕ) (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (k₁ k₂ : ℤ)
    (ha₁ : HasDegree a₁ k₁) (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) :
    ((koszul n a₁ b₁ k₁ ha₁ hb₁).tensor (koszul n a₂ b₂ k₂ ha₂ hb₂)).d
        ((koszul n a₁ b₁ k₁ ha₁ hb₁).basis (1 : Fin 2)
          ⊗ₜ[MvPolynomial ι ℚ] (koszul n a₂ b₂ k₂ ha₂ hb₂).basis (1 : Fin 2))
      = b₁ • ((koszul n a₁ b₁ k₁ ha₁ hb₁).basis (0 : Fin 2)
          ⊗ₜ[MvPolynomial ι ℚ] (koszul n a₂ b₂ k₂ ha₂ hb₂).basis (1 : Fin 2))
        - b₂ • ((koszul n a₁ b₁ k₁ ha₁ hb₁).basis (1 : Fin 2)
          ⊗ₜ[MvPolynomial ι ℚ] (koszul n a₂ b₂ k₂ ha₂ hb₂).basis (0 : Fin 2)) := by
  have h := (koszul_tensor_d_tmul n a₁ b₁ k₁ ha₁ hb₁ (koszul n a₂ b₂ k₂ ha₂ hb₂)
    ((koszul n a₂ b₂ k₂ ha₂ hb₂).basis (1 : Fin 2))).2
  rw [koszul_d_basis_one, TensorProduct.tmul_smul] at h
  exact h

/-- Value. The basis element `e₁ ⊗ e₁` of `{a₁, b₁} ⊗ {a₂, b₂}` is even, of degree
`2 (n + 1) - k₁ - k₂`. -/
theorem koszul_tensor_koszul_parity_deg (n : ℕ) (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (k₁ k₂ : ℤ)
    (ha₁ : HasDegree a₁ k₁) (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) :
    ((koszul n a₁ b₁ k₁ ha₁ hb₁).tensor (koszul n a₂ b₂ k₂ ha₂ hb₂)).parity
        ((1 : Fin 2), (1 : Fin 2)) = 0
      ∧ ((koszul n a₁ b₁ k₁ ha₁ hb₁).tensor (koszul n a₂ b₂ k₂ ha₂ hb₂)).deg
        ((1 : Fin 2), (1 : Fin 2)) = 2 * (n + 1) - k₁ - k₂ := by
  refine ⟨?_, ?_⟩
  · show (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) + (if (1 : Fin 2) = 0 then 0 else 1) = 0
    decide
  · show (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₁)
      + (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₂) = 2 * (n + 1) - k₁ - k₂
    rw [if_neg (by decide), if_neg (by decide)]
    ring

/-- Property. Shifting the first factor changes the sign of the differential of the tensor
product. -/
theorem GradedFactorization.shift_tensor_d (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) : (M.shift.tensor N).d = -(M.tensor N).d := by
  have hs : (M.basis.constr ℤ fun g => paritySign (M.parity g + 1) • M.basis g) = -M.sign := by
    refine M.basis.ext fun g => ?_
    rw [LinearMap.neg_apply, GradedFactorization.sign, Module.Basis.constr_basis,
      Module.Basis.constr_basis, paritySign_add_one, neg_smul]
  show (TensorProduct.map (-M.d) LinearMap.id
      + TensorProduct.map (M.basis.constr ℤ fun g => paritySign (M.parity g + 1) • M.basis g) N.d :
        M.carrier ⊗[MvPolynomial ι ℚ] N.carrier
          →ₗ[MvPolynomial ι ℚ] M.carrier ⊗[MvPolynomial ι ℚ] N.carrier)
    = -(TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d)
  rw [hs]
  refine TensorProduct.ext' fun x y => ?_
  show (-M.d x) ⊗ₜ[MvPolynomial ι ℚ] y + (-M.sign x) ⊗ₜ[MvPolynomial ι ℚ] N.d y
    = -(M.d x ⊗ₜ[MvPolynomial ι ℚ] y + M.sign x ⊗ₜ[MvPolynomial ι ℚ] N.d y)
  rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul, neg_add]

/-- Property. The tensor product of a factorization of `w` and a factorization of `-w` is a
complex: its differential squares to zero. -/
theorem GradedFactorization.tensor_d_comp_d_of_neg (M : GradedFactorization ι n w)
    (N : GradedFactorization ι n (-w)) : (M.tensor N).d ∘ₗ (M.tensor N).d = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, (M.tensor N).d_sq, LinearMap.zero_apply]
  exact (congrArg (· • x) (add_neg_cancel w)).trans (zero_smul _ x)

/-- Non-example. If `M` has an odd basis element and the differential of `N` takes some basis
element to a nonzero multiple of a basis element, then the sum `d ⊗ 1 + 1 ⊗ d` without signs is
not the differential of `M ⊗ N`. -/
theorem GradedFactorization.tensor_d_ne_map_add_map (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (g : M.Gen) (hg : M.parity g = 1) (h h' : N.Gen)
    (p : MvPolynomial ι ℚ) (hp : p ≠ 0) (hd : N.d (N.basis h) = p • N.basis h') :
    (M.tensor N).d
      ≠ TensorProduct.map M.d LinearMap.id + TensorProduct.map LinearMap.id N.d := by
  intro e
  have h1 : ((M.tensor N).d (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h) :
        M.carrier ⊗[MvPolynomial ι ℚ] N.carrier)
      = M.d (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] N.basis h
        + paritySign (M.parity g) • (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.d (N.basis h)) :=
    GradedFactorization.tensor_d_basis_tmul M N g (N.basis h)
  have h2 : ((M.tensor N).d (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h) :
        M.carrier ⊗[MvPolynomial ι ℚ] N.carrier)
      = M.d (M.basis g) ⊗ₜ[MvPolynomial ι ℚ] N.basis h
        + M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.d (N.basis h) :=
    LinearMap.congr_fun e (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h)
  have hs : paritySign (1 : ZMod 2) = -1 := rfl
  rw [h2, hg, hs, neg_one_zsmul, hd, TensorProduct.tmul_smul] at h1
  have h3 : p • (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h')
      = -(p • (M.basis g ⊗ₜ[MvPolynomial ι ℚ] N.basis h')) :=
    add_left_cancel (G := M.carrier ⊗[MvPolynomial ι ℚ] N.carrier) h1
  have h4 := congrArg (fun t => (M.basis.tensorProduct N.basis).repr t (g, h')) h3
  simp only [map_smul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h4
  have h5 : (2 : MvPolynomial ι ℚ) * p = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h4]
    exact add_neg_cancel p
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact two_ne_zero h6
  · exact hp h6

/-- Non-example. The sum `d ⊗ 1 + 1 ⊗ d` without signs is not the differential of the tensor
product of the factorization with maps `x` and `xⁿ` with itself. -/
theorem tensor_xFactorization_d_ne_map_add_map (n : ℕ) :
    ((xFactorization n).tensor (xFactorization n)).d
      ≠ TensorProduct.map (xFactorization n).d LinearMap.id
        + TensorProduct.map LinearMap.id (xFactorization n).d :=
  GradedFactorization.tensor_d_ne_map_add_map (xFactorization n) (xFactorization n) (1 : Fin 2)
    (by
      show (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) = 1
      decide) (0 : Fin 2) (1 : Fin 2) (X ()) (X_ne_zero ())
    (koszul_d_basis_zero n (X ()) (X () ^ n) 2 (hasDegree_X ()) (hasDegree_X_pow_sub n))

/-- The bijection between the basis `1, ab, a, b` of a factorization of rank two given by
matrices and the basis of a tensor product of two factorizations of rank one. -/
def basisSumEquivProd : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun := Sum.elim (fun i => (i, i)) (fun i => (1 - i, i))
  invFun x := if x.1 = x.2 then Sum.inl x.1 else Sum.inr x.2
  left_inv := by decide
  right_inv := by decide

/-- Value. The tensor product `{a₁, b₁} ⊗ {a₂, b₂}` of two factorizations of rank one is the
factorization of rank two with the matrices `(a₁, b₂; a₂, -b₁)` from the even to the odd part and
`(b₁, b₂; a₂, -a₁)` back, in the basis `e₀ ⊗ e₀`, `-e₁ ⊗ e₁` of the even part, of degrees `0` and
`2 (n + 1) - k₁ - k₂`, and the basis `e₁ ⊗ e₀`, `e₀ ⊗ e₁` of the odd part, of degrees
`n + 1 - k₁` and `n + 1 - k₂`. -/
theorem nonempty_ofMatrix_iso_koszul_tensor_koszul (n : ℕ) (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ)
    (k₁ k₂ : ℤ) (ha₁ : HasDegree a₁ k₁) (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁))
    (ha₂ : HasDegree a₂ k₂) (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂))
    (h₀ : ∀ i j, HasDegree ((!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) i j)
      ((![0, 2 * (n + 1) - k₁ - k₂] : Fin 2 → ℤ) j + (n + 1)
        - (![n + 1 - k₁, n + 1 - k₂] : Fin 2 → ℤ) i))
    (h₁ : ∀ i j, HasDegree ((!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) i j)
      ((![n + 1 - k₁, n + 1 - k₂] : Fin 2 → ℤ) j + (n + 1)
        - (![0, 2 * (n + 1) - k₁ - k₂] : Fin 2 → ℤ) i))
    (h₁₀ : (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) * !![a₁, b₂; a₂, -b₁]
      = (a₁ * b₁ + a₂ * b₂) • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (h₀₁ : (!![a₁, b₂; a₂, -b₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) * !![b₁, b₂; a₂, -a₁]
      = (a₁ * b₁ + a₂ * b₂) • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))) :
    Nonempty (GradedFactorization.ofMatrix (n := n) ![0, 2 * (n + 1) - k₁ - k₂]
        ![n + 1 - k₁, n + 1 - k₂] !![a₁, b₂; a₂, -b₁] !![b₁, b₂; a₂, -a₁] h₀ h₁ h₁₀ h₀₁
      ≅ (koszul n a₁ b₁ k₁ ha₁ hb₁).tensor (koszul n a₂ b₂ k₂ ha₂ hb₂)) := by
  have hM : ∀ g : Fin 2 ⊕ Fin 2, Matrix.toLin' (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g)
      = fun h => (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        h g := by
    intro g
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  have hM0 : Matrix.toLin' (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0))
      = a₁ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + a₂ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [Pi.basisFun_apply]
  have hM1 : Matrix.toLin' (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1))
      = b₂ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + (-b₁) • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [Pi.basisFun_apply]
  have hM2 : Matrix.toLin' (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0))
      = b₁ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        + a₂ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [Pi.basisFun_apply]
  have hM3 : Matrix.toLin' (Matrix.fromBlocks 0
        (!![b₁, b₂; a₂, -a₁] : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) !![a₁, b₂; a₂, -b₁] 0)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1))
      = b₂ • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        + (-a₁) • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [Pi.basisFun_apply]
  set K₁ := koszul n a₁ b₁ k₁ ha₁ hb₁ with hK₁
  set K₂ := koszul n a₂ b₂ k₂ ha₂ hb₂ with hK₂
  have T0 : ∀ y : K₂.carrier, (K₁.tensor K₂).d (K₁.basis (0 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
      = a₁ • (K₁.basis (1 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
        + K₁.basis (0 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] K₂.d y :=
    fun y => (koszul_tensor_d_tmul n a₁ b₁ k₁ ha₁ hb₁ K₂ y).1
  have T1 : ∀ y : K₂.carrier, (K₁.tensor K₂).d (K₁.basis (1 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
      = b₁ • (K₁.basis (0 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] y)
        - K₁.basis (1 : Fin 2) ⊗ₜ[MvPolynomial ι ℚ] K₂.d y :=
    fun y => (koszul_tensor_d_tmul n a₁ b₁ k₁ ha₁ hb₁ K₂ y).2
  have D0 : K₂.d (K₂.basis (0 : Fin 2)) = a₂ • K₂.basis (1 : Fin 2) :=
    koszul_d_basis_zero n a₂ b₂ k₂ ha₂ hb₂
  have D1 : K₂.d (K₂.basis (1 : Fin 2)) = b₂ • K₂.basis (0 : Fin 2) :=
    koszul_d_basis_one n a₂ b₂ k₂ ha₂ hb₂
  have hB : ∀ a b : Fin 2, (K₁.tensor K₂).basis (a, b)
      = K₁.basis a ⊗ₜ[MvPolynomial ι ℚ] K₂.basis b :=
    fun a b => Module.Basis.tensorProduct_apply _ _ a b
  have N00 : (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2)))
      = a₁ • (K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2))
        + a₂ • (K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2)) := by
    rw [hB, hB, hB, T0, D0, TensorProduct.tmul_smul]
    rfl
  have N11 : (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2)))
      = b₁ • (K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2))
        - b₂ • (K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2)) := by
    rw [hB, hB, hB, T1, D1, TensorProduct.tmul_smul]
    rfl
  have N10 : (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2)))
      = b₁ • (K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2))
        - a₂ • (K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2)) := by
    rw [hB, hB, hB, T1, D0, TensorProduct.tmul_smul]
    rfl
  have N01 : (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2)))
      = a₁ • (K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2))
        + b₂ • (K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2)) := by
    rw [hB, hB, hB, T0, D1, TensorProduct.tmul_smul]
    rfl
  set M := GradedFactorization.ofMatrix (n := n) ![0, 2 * (n + 1) - k₁ - k₂]
    ![n + 1 - k₁, n + 1 - k₂] !![a₁, b₂; a₂, -b₁] !![b₁, b₂; a₂, -a₁] h₀ h₁ h₁₀ h₀₁ with hMdef
  have M0 : M.d (M.basis (Sum.inl 0)) = a₁ • M.basis (Sum.inr 0) + a₂ • M.basis (Sum.inr 1) := hM0
  have M1 : M.d (M.basis (Sum.inl 1)) = b₂ • M.basis (Sum.inr 0) + (-b₁) • M.basis (Sum.inr 1) :=
    hM1
  have M2 : M.d (M.basis (Sum.inr 0)) = b₁ • M.basis (Sum.inl 0) + a₂ • M.basis (Sum.inl 1) := hM2
  have M3 : M.d (M.basis (Sum.inr 1)) = b₂ • M.basis (Sum.inl 0) + (-a₁) • M.basis (Sum.inl 1) :=
    hM3
  obtain ⟨c, hc0, hc1, hc2, hc3⟩ : ∃ c : Fin 2 ⊕ Fin 2 → ℚ, c (Sum.inl 0) = 1 ∧ c (Sum.inl 1) = -1
      ∧ c (Sum.inr 0) = 1 ∧ c (Sum.inr 1) = 1 :=
    ⟨Sum.elim ![1, -1] (fun _ => 1), rfl, rfl, rfl, rfl⟩
  have hφ : ∀ g : M.Gen, M.basis.constr (MvPolynomial ι ℚ)
      (fun g : M.Gen => (MvPolynomial.C (c g) : MvPolynomial ι ℚ)
        • (K₁.tensor K₂).basis (basisSumEquivProd g)) (M.basis g)
      = (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • (K₁.tensor K₂).basis (basisSumEquivProd g) :=
    fun g => Module.Basis.constr_basis _ _ _ g
  have s0 : basisSumEquivProd (Sum.inl 0) = ((0 : Fin 2), (0 : Fin 2)) := rfl
  have s1 : basisSumEquivProd (Sum.inl 1) = ((1 : Fin 2), (1 : Fin 2)) := rfl
  have s2 : basisSumEquivProd (Sum.inr 0) = ((1 : Fin 2), (0 : Fin 2)) := rfl
  have s3 : basisSumEquivProd (Sum.inr 1) = ((0 : Fin 2), (1 : Fin 2)) := rfl
  refine GradedFactorization.nonempty_iso_of_basis_equiv (M := M) (N := K₁.tensor K₂)
    basisSumEquivProd c ?_ ?_ ?_ ?_
  · rintro (g | g) <;> revert g <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · rw [hc0]
      exact one_ne_zero
    · rw [hc1]
      exact neg_ne_zero.mpr one_ne_zero
    · rw [hc2]
      exact one_ne_zero
    · rw [hc3]
      exact one_ne_zero
  · rintro (g | g) <;> revert g <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · show (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1)
        + (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1) = 0
      decide
    · show (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1)
        + (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) = 0
      decide
    · show (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1)
        + (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1) = 1
      decide
    · show (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1)
        + (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) = 1
      decide
  · rintro (g | g) <;> revert g <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · show (if (0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₁)
        + (if (0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₂) = 0
      simp
    · show (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₁)
        + (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₂) = 2 * (n + 1) - k₁ - k₂
      simp
      ring
    · show (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₁)
        + (if (0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₂) = n + 1 - k₁
      simp
    · show (if (0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₁)
        + (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k₂) = n + 1 - k₂
      simp
  · rintro (g | g) <;> revert g <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · rw [M0, map_add, map_smul, map_smul]
      erw [hφ, hφ]
      rw [hc0, hc2, hc3]
      show a₁ • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2)))
          + a₂ • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2)))
        = (MvPolynomial.C 1 : MvPolynomial ι ℚ)
          • (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2)))
      rw [N00, map_one, one_smul, one_smul, one_smul]
    · rw [M1, map_add, map_smul, map_smul]
      erw [hφ, hφ]
      rw [hc1, hc2, hc3]
      show b₂ • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2)))
          + (-b₁) • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2)))
        = (MvPolynomial.C (-1) : MvPolynomial ι ℚ)
          • (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2)))
      rw [N11, map_neg, map_one, one_smul, one_smul]
      module
    · rw [M2, map_add, map_smul, map_smul]
      erw [hφ, hφ]
      rw [hc0, hc1, hc2]
      show b₁ • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2)))
          + a₂ • ((MvPolynomial.C (-1) : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2)))
        = (MvPolynomial.C 1 : MvPolynomial ι ℚ)
          • (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((1 : Fin 2), (0 : Fin 2)))
      rw [N10, map_neg, map_one, one_smul, one_smul]
      module
    · rw [M3, map_add, map_smul, map_smul]
      erw [hφ, hφ]
      rw [hc0, hc1, hc3]
      show b₂ • ((MvPolynomial.C 1 : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((0 : Fin 2), (0 : Fin 2)))
          + (-a₁) • ((MvPolynomial.C (-1) : MvPolynomial ι ℚ)
            • (K₁.tensor K₂).basis ((1 : Fin 2), (1 : Fin 2)))
        = (MvPolynomial.C 1 : MvPolynomial ι ℚ)
          • (K₁.tensor K₂).d ((K₁.tensor K₂).basis ((0 : Fin 2), (1 : Fin 2)))
      rw [N01, map_neg, map_one, one_smul, one_smul]
      module

/-- Value. The same, for matrices, degrees and a potential that are only known to be equal to
those of the tensor product. -/
theorem nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq (n : ℕ)
    (a₁ b₁ a₂ b₂ : MvPolynomial ι ℚ) (k₁ k₂ : ℤ) (ha₁ : HasDegree a₁ k₁)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - k₁)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (hw : a₁ * b₁ + a₂ * b₂ = w) (deg₀ deg₁ : Fin 2 → ℤ)
    (D₀ D₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)))
    (hdeg₀ : deg₀ = ![0, 2 * (n + 1) - k₁ - k₂]) (hdeg₁ : deg₁ = ![n + 1 - k₁, n + 1 - k₂])
    (hD₀ : D₀ = !![a₁, b₂; a₂, -b₁]) (hD₁ : D₁ = !![b₁, b₂; a₂, -a₁]) :
    Nonempty (GradedFactorization.ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁
      ≅ ((koszul n a₁ b₁ k₁ ha₁ hb₁).tensor (koszul n a₂ b₂ k₂ ha₂ hb₂)).ofEq hw) := by
  subst hw hdeg₀ hdeg₁ hD₀ hD₁
  exact nonempty_ofMatrix_iso_koszul_tensor_koszul n a₁ b₁ a₂ b₂ k₁ k₂ ha₁ hb₁ ha₂ hb₂ h₀ h₁ h₁₀ h₀₁

end

end MatrixFactorization
