/-
Matrix coefficients of a bialgebra and module algebra structures from maps to convolution algebras.
-/
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Bialgebra.Hom
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra

/-!
# Module algebras from homomorphisms to convolution algebras

A module algebra structure of a bialgebra `H` on `A` is the same as a homomorphism from `A` to the
convolution algebra of linear maps `H → A` with a multiplicativity condition, which only has to be
checked on generators.  If a matrix of generators is sent to `S M T`, with `S`, `T` the matrices
of coefficients of two representations, then `H` acts on its entries through their tensor product.

* `QuantumGroup.QuiverFrobenius.kronRep`: the tensor product of two matrix representations.
* `QuantumGroup.QuiverFrobenius.constHom`, `rowCoeff`, `colCoeff`: constants and coefficients in
  the convolution algebra, with `coeff_conj_apply`.
* `QuantumGroup.QuiverFrobenius.rowCoeff_exchange`: the exchange relation of coefficients of an
  intertwining matrix.
* `QuantumGroup.QuiverFrobenius.moduleAlgebraOfHom`, `actionHom`: the two directions.
* `QuantumGroup.QuiverFrobenius.exists_moduleAlgebra_of_gauge`: commuting module algebras from
  homomorphisms that gauge matrices of generators.
-/

noncomputable section

open Matrix WithConv Coalgebra
open scoped Kronecker TensorProduct

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {H : Type*} [Ring H] [Bialgebra k H] {A : Type*} [Ring A]
  [Algebra k A] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The tensor product of two matrix representations of a bialgebra. -/
def kronRep (ρ : H →ₐ[k] Matrix m m k) (σ : H →ₐ[k] Matrix n n k) :
    H →ₐ[k] Matrix (m × n) (m × n) k :=
  (kroneckerAlgEquiv m n k).toAlgHom.comp
    ((Algebra.TensorProduct.map ρ σ).comp (Bialgebra.comulAlgHom k H))

theorem kronRep_of_comul (ρ : H →ₐ[k] Matrix m m k) (σ : H →ₐ[k] Matrix n n k) {ι : Type*}
    (s : Finset ι) (l r : ι → H) {h : H} (hΔ : comul (R := k) h = ∑ i ∈ s, l i ⊗ₜ r i) :
    kronRep ρ σ h = ∑ i ∈ s, ρ (l i) ⊗ₖ σ (r i) := by
  simp [kronRep, hΔ, kroneckerAlgEquiv_apply]

/-- The tensor product of representations pulled back along a homomorphism of bialgebras. -/
theorem kronRep_apply_map {K : Type*} [Ring K] [Bialgebra k K] (f : K →ₐc[k] H)
    {ρ : H →ₐ[k] Matrix m m k} {σ : H →ₐ[k] Matrix n n k} {ρ' : K →ₐ[k] Matrix m m k}
    {σ' : K →ₐ[k] Matrix n n k} (hρ : ∀ x, ρ (f x) = ρ' x) (hσ : ∀ x, σ (f x) = σ' x) (x : K) :
    kronRep ρ σ (f x) = kronRep ρ' σ' x := by
  have h : comul (R := k) (f x) =
      ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) ⊗ₜ[k] f ((ℛ k x).right i) := by
    rw [← CoalgHomClass.map_comp_comul_apply, ← (ℛ k x).eq, map_sum]
    rfl
  rw [kronRep_of_comul ρ σ _ _ _ h, kronRep_of_comul ρ' σ' _ _ _ (ℛ k x).eq.symm]
  simp only [hρ, hσ]

/-- The constants in the convolution algebra. -/
def constHom : A →ₐ[k] WithConv (H →ₗ[k] A) :=
  AlgHom.ofLinearMap
    { toFun := fun a => toConv ((counit (R := k) (A := H)).smulRight a)
      map_add' := fun a b => by ext h; simp
      map_smul' := fun c a => by ext h; simp [smul_comm c] }
    (by ext h; simp [Algebra.algebraMap_eq_smul_one])
    (fun a b => by
      ext h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, (ℛ k h).convMul_apply, LinearMap.smulRight_apply,
        smul_mul_smul_comm, ← Finset.sum_smul]
      conv_lhs => rw [← sum_counit_smul (ℛ k h)]
      simp [map_sum, Finset.sum_smul])

@[simp]
theorem constHom_apply (a : A) (h : H) :
    (constHom a : WithConv (H →ₗ[k] A)).ofConv h = counit (R := k) h • a := rfl

/-- A linear form as an element of the convolution algebra. -/
def formHom (f : H →ₗ[k] k) : WithConv (H →ₗ[k] A) := toConv (f.smulRight 1)

@[simp]
theorem formHom_apply (f : H →ₗ[k] k) (h : H) :
    (formHom f : WithConv (H →ₗ[k] A)).ofConv h = f h • (1 : A) := rfl

theorem formHom_mul_apply (f : H →ₗ[k] k) (φ : WithConv (H →ₗ[k] A)) (h : H) :
    (formHom f * φ).ofConv h =
      ∑ i ∈ (ℛ k h).index, f ((ℛ k h).left i) • φ.ofConv ((ℛ k h).right i) := by
  simp [(ℛ k h).convMul_apply]

theorem mul_formHom_apply (f : H →ₗ[k] k) (φ : WithConv (H →ₗ[k] A)) (h : H) :
    (φ * formHom f).ofConv h =
      ∑ i ∈ (ℛ k h).index, f ((ℛ k h).right i) • φ.ofConv ((ℛ k h).left i) := by
  simp [(ℛ k h).convMul_apply]

theorem formHom_mul_constHom (f : H →ₗ[k] k) (a : A) :
    formHom f * constHom a = (toConv (f.smulRight a) : WithConv (H →ₗ[k] A)) := by
  ext h
  rw [formHom_mul_apply f _ h]
  have e := congr(TensorProduct.lift ((LinearMap.mul k k).comp f)
    $(sum_tmul_counit_eq (R := k) (ℛ k h)))
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply',
    mul_one] at e
  simp only [constHom_apply, smul_smul, ← Finset.sum_smul, e, LinearMap.smulRight_apply]

theorem constHom_mul_formHom (f : H →ₗ[k] k) (a : A) :
    constHom a * formHom f = (toConv (f.smulRight a) : WithConv (H →ₗ[k] A)) := by
  ext h
  rw [mul_formHom_apply f _ h]
  have e : h = ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).left i) • (ℛ k h).right i :=
    (sum_counit_smul (ℛ k h)).symm
  conv_rhs => rw [e]
  simp only [LinearMap.smulRight_apply, map_sum, map_smul, constHom_apply, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem commute_constHom_formHom (f : H →ₗ[k] k) (a : A) :
    Commute (constHom a) (formHom f : WithConv (H →ₗ[k] A)) :=
  (constHom_mul_formHom f a).trans (formHom_mul_constHom f a).symm

/-- The transposed matrix of coefficients of a representation. -/
def rowCoeff (A : Type*) [Ring A] [Algebra k A] (ρ : H →ₐ[k] Matrix m m k) :
    Matrix m m (WithConv (H →ₗ[k] A)) :=
  Matrix.of fun i l => formHom ((entryLinearMap k k l i).comp ρ.toLinearMap)

/-- The matrix of coefficients of a representation. -/
def colCoeff (A : Type*) [Ring A] [Algebra k A] (σ : H →ₐ[k] Matrix n n k) :
    Matrix n n (WithConv (H →ₗ[k] A)) :=
  Matrix.of fun l j => formHom ((entryLinearMap k k l j).comp σ.toLinearMap)

theorem rowCoeff_apply (ρ : H →ₐ[k] Matrix m m k) (i l : m) :
    rowCoeff A ρ i l = formHom ((entryLinearMap k k l i).comp ρ.toLinearMap) := rfl

theorem colCoeff_apply (σ : H →ₐ[k] Matrix n n k) (l j : n) :
    colCoeff A σ l j = formHom ((entryLinearMap k k l j).comp σ.toLinearMap) := rfl

theorem commute_constHom_rowCoeff (ρ : H →ₐ[k] Matrix m m k) (a : A) (i l : m) :
    Commute (constHom a) (rowCoeff A ρ i l) :=
  commute_constHom_formHom _ a

/-- `H` acts on the entries of `M` through the tensor product of the two representations if `M`
goes to `S M T`. -/
theorem coeff_conj_apply (ρ : H →ₐ[k] Matrix m m k) (σ : H →ₐ[k] Matrix n n k)
    (M : Matrix m n A) (i : m) (j : n) (h : H) :
    ((rowCoeff A ρ * M.map constHom * colCoeff A σ : Matrix m n (WithConv (H →ₗ[k] A))) i j).ofConv h
      = ∑ x : m × n, kronRep ρ σ h x (i, j) • M x.1 x.2 := by
  have hR := kronRep_of_comul ρ σ (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq.symm
  simp only [Matrix.mul_apply, Finset.sum_mul, ofConv_sum, LinearMap.sum_apply, Matrix.map_apply,
    rowCoeff_apply, colCoeff_apply, formHom_mul_constHom, mul_formHom_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    entryLinearMap_apply, hR, Matrix.sum_apply, kroneckerMap_apply, smul_smul, Finset.sum_smul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]

/-- The coefficients of `ρ` and `σ` are inverse if `ρᵀ σ = ε` and `σ ρᵀ = ε`. -/
theorem rowCoeff_mul_colCoeff (ρ σ : H →ₐ[k] Matrix m m k)
    (hρ : ∀ h : H, ∀ i j, ∑ l, kronRep ρ σ h (l, l) (i, j) = counit h * if i = j then 1 else 0) :
    (rowCoeff A ρ * colCoeff A σ : Matrix m m (WithConv (H →ₗ[k] A))) = 1 := by
  refine Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => ?_)
  have e := coeff_conj_apply ρ σ (1 : Matrix m m A) i j h
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at e
  rw [e, Fintype.sum_prod_type]
  have hs := hρ h i j
  simp only [Matrix.one_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_smul, hs]
  split_ifs with hij <;> simp [Algebra.algebraMap_eq_smul_one]

theorem colCoeff_mul_rowCoeff (ρ σ : H →ₐ[k] Matrix m m k)
    (hρ : ∀ h : H, ∀ i j, ∑ l, kronRep σ ρ h (i, j) (l, l) = counit h * if i = j then 1 else 0) :
    (colCoeff A σ * rowCoeff A ρ : Matrix m m (WithConv (H →ₗ[k] A))) = 1 := by
  refine Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun h => ?_)
  have hR := kronRep_of_comul σ ρ (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq.symm
  have hs := hρ h i j
  simp only [hR, Matrix.sum_apply, kroneckerMap_apply] at hs
  simp only [Matrix.mul_apply, ofConv_sum, LinearMap.sum_apply, rowCoeff_apply, colCoeff_apply,
    formHom_mul_apply, formHom_apply, smul_smul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, entryLinearMap_apply, ← Finset.sum_smul]
  rw [hs]
  split_ifs with hij <;> simp [hij, Matrix.one_apply, Algebra.algebraMap_eq_smul_one]

/-- `R S₂ S₁ = S₁ S₂ R` for the coefficients of a representation that `R` intertwines with its
opposite tensor square. -/
theorem rowCoeff_exchange (ρ : H →ₐ[k] Matrix m m k) (R : Matrix (m × m) (m × m) k)
    (hR : ∀ h : H, R * ((kronRep ρ ρ h).submatrix Prod.swap Prod.swap)ᵀ = (kronRep ρ ρ h)ᵀ * R) :
    R.map (algebraMap k (WithConv (H →ₗ[k] A))) * ((1 : Matrix m m _) ⊗ₖ rowCoeff A ρ) *
        (rowCoeff A ρ ⊗ₖ (1 : Matrix m m _)) =
      (rowCoeff A ρ ⊗ₖ (1 : Matrix m m _)) * ((1 : Matrix m m _) ⊗ₖ rowCoeff A ρ) *
        R.map (algebraMap k (WithConv (H →ₗ[k] A))) := by
  set S := rowCoeff A ρ with hS
  have e : ∀ (a b c d : m) (h : H), (S a b * S c d).ofConv h =
      kronRep ρ ρ h (b, d) (a, c) • (1 : A) := fun a b c d h => by
    rw [hS, rowCoeff_apply, rowCoeff_apply, formHom_mul_apply]
    simp [smul_smul, ← Finset.sum_smul,
      kronRep_of_comul ρ ρ (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq.symm,
      Matrix.sum_apply]
  have e₁ : ∀ z y : m × m, (((1 : Matrix m m (WithConv (H →ₗ[k] A))) ⊗ₖ S) *
      (S ⊗ₖ (1 : Matrix m m (WithConv (H →ₗ[k] A))))) z y =
      S z.2 y.2 * S z.1 y.1 := fun z y => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply]
  have e₂ : ∀ z y : m × m, ((S ⊗ₖ (1 : Matrix m m (WithConv (H →ₗ[k] A)))) *
      ((1 : Matrix m m (WithConv (H →ₗ[k] A))) ⊗ₖ S)) z y =
      S z.1 y.1 * S z.2 y.2 := fun z y => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply]
  refine Matrix.ext fun x y => WithConv.ext (LinearMap.ext fun h => ?_)
  rw [mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  have hxy := congrFun (congrFun (hR h) x) y
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply] at hxy
  simp only [Matrix.map_apply, e₁, e₂, ← Algebra.smul_def, ← Algebra.commutes, ofConv_sum,
    ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply, e, Prod.mk.eta, smul_smul,
    ← Finset.sum_smul]
  exact congrArg (· • (1 : A)) (hxy.trans (Finset.sum_congr rfl fun z _ => mul_comm _ _))

/-- Evaluation at `1` of the convolution algebra. -/
def evalOne : WithConv (H →ₗ[k] A) →ₐ[k] A where
  toFun φ := φ.ofConv 1
  map_one' := by simp
  map_mul' φ ψ := by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  map_zero' := by simp
  map_add' φ ψ := by simp
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem evalOne_apply (φ : WithConv (H →ₗ[k] A)) : evalOne φ = φ.ofConv 1 := rfl

/-- The homomorphism to the convolution algebra of a module algebra. -/
def actionHom (M : Bialgebra.ModuleAlgebra k H A) : A →ₐ[k] WithConv (H →ₗ[k] A) :=
  AlgHom.ofLinearMap
    { toFun := fun a => toConv (M.act.toLinearMap.flip a)
      map_add' := fun a b => by ext h; simp
      map_smul' := fun c a => by ext h; simp }
    (by ext h; simp [M.act_one, Algebra.algebraMap_eq_smul_one])
    (fun a b => by
      ext h
      simp [M.act_mul, (ℛ k h).convMul_apply, ← (ℛ k h).eq, TensorProduct.sum_tmul])

@[simp]
theorem actionHom_apply (M : Bialgebra.ModuleAlgebra k H A) (a : A) (h : H) :
    (actionHom M a).ofConv h = M.act h a := rfl

/-- The module algebra of a homomorphism to the convolution algebra that is multiplicative on
generators. -/
def moduleAlgebraOfHom (θ : A →ₐ[k] WithConv (H →ₗ[k] A)) (s : Set A)
    (hs : Algebra.adjoin k s = ⊤) (h₁ : ∀ a ∈ s, (θ a).ofConv 1 = a)
    (h₂ : ∀ a ∈ s, ∀ g h : H, (θ a).ofConv (g * h) = (θ ((θ a).ofConv h)).ofConv g) :
    Bialgebra.ModuleAlgebra k H A where
  act := AlgHom.ofLinearMap
    { toFun := fun h =>
        { toFun := fun a => (θ a).ofConv h
          map_add' := fun a b => by simp
          map_smul' := fun c a => by simp }
      map_add' := fun g h => by ext a; simp
      map_smul' := fun c h => by ext a; simp }
    (LinearMap.ext fun a => DFunLike.congr_fun
      (AlgHom.ext_of_adjoin_eq_top hs (φ₁ := evalOne.comp θ) (φ₂ := AlgHom.id k A)
        fun b hb => by simpa using h₁ b hb) a)
    (fun g h => LinearMap.ext fun a => by
      revert g h
      refine Algebra.adjoin_induction (s := s)
        (p := fun a _ => ∀ g h : H, (θ a).ofConv (g * h) = (θ ((θ a).ofConv h)).ofConv g)
        (fun a ha => h₂ a ha) (fun c g h => ?_) (fun a b _ _ ha hb g h => ?_)
        (fun a b _ _ ha hb g h => ?_) (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin k s)
      · simp [Bialgebra.counit_mul, mul_comm, mul_left_comm, smul_smul,
          Algebra.algebraMap_eq_smul_one]
      · simp [ha g h, hb g h]
      · rw [map_mul θ, (ℛ k h).convMul_apply, map_sum, ofConv_sum, LinearMap.sum_apply,
          ((ℛ k g).mul (ℛ k h)).convMul_apply]
        simp only [map_mul, (ℛ k g).convMul_apply, (ℛ k g).mul_index (ℛ k h), Finset.sum_product,
          (ℛ k g).mul_left (ℛ k h), (ℛ k g).mul_right (ℛ k h), ha, hb]
        exact Finset.sum_comm)
  act_mul h a b := by
    simp [(ℛ k h).convMul_apply, ← (ℛ k h).eq, TensorProduct.sum_tmul]
  act_one h := by simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem moduleAlgebraOfHom_act (θ : A →ₐ[k] WithConv (H →ₗ[k] A)) (s : Set A)
    (hs : Algebra.adjoin k s = ⊤) (h₁ h₂) (h : H) (a : A) :
    (moduleAlgebraOfHom θ s hs h₁ h₂).act h a = (θ a).ofConv h := rfl

/-- A matrix that a homomorphism `θ` to the convolution algebra gauges by the coefficients of two
representations. -/
def IsGaugedBy (ρ : H →ₐ[k] Matrix m m k) (σ : H →ₐ[k] Matrix n n k)
    (θ : A →ₐ[k] WithConv (H →ₗ[k] A)) (M : Matrix m n A) : Prop :=
  M.map θ = rowCoeff A ρ * M.map constHom * colCoeff A σ

theorem IsGaugedBy.apply {ρ : H →ₐ[k] Matrix m m k} {σ : H →ₐ[k] Matrix n n k}
    {θ : A →ₐ[k] WithConv (H →ₗ[k] A)} {M : Matrix m n A} (hM : IsGaugedBy ρ σ θ M) (i : m) (j : n)
    (h : H) : (θ (M i j)).ofConv h = ∑ x : m × n, kronRep ρ σ h x (i, j) • M x.1 x.2 := by
  rw [← Matrix.map_apply (M := M) (f := θ), hM, coeff_conj_apply]

theorem commute_kronRep {K : Type*} [Ring K] [Bialgebra k K] (ρ : H →ₐ[k] Matrix m m k)
    (σ : H →ₐ[k] Matrix n n k) (ρ' : K →ₐ[k] Matrix m m k) (σ' : K →ₐ[k] Matrix n n k)
    (hρ : ∀ g h, Commute (ρ g) (ρ' h)) (hσ : ∀ g h, Commute (σ g) (σ' h)) (g : H) (h : K) :
    Commute (kronRep ρ σ g) (kronRep ρ' σ' h) := by
  rw [kronRep_of_comul ρ σ _ _ _ (ℛ k g).eq.symm,
    kronRep_of_comul ρ' σ' _ _ _ (ℛ k h).eq.symm]
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, (hρ _ _).eq, (hσ _ _).eq]

/-- Actions at two vertices commute if they do on generators. -/
theorem commute_act_of_adjoin {K : Type*} [Ring K] [Bialgebra k K]
    (M : Bialgebra.ModuleAlgebra k H A) (N : Bialgebra.ModuleAlgebra k K A) {s : Set A}
    (hs : Algebra.adjoin k s = ⊤)
    (h₀ : ∀ a ∈ s, ∀ g h, M.act g (N.act h a) = N.act h (M.act g a)) (g : H) (h : K) :
    Commute (M.act g) (N.act h) := by
  refine LinearMap.ext fun a => ?_
  show M.act g (N.act h a) = N.act h (M.act g a)
  revert g h
  refine Algebra.adjoin_induction (s := s)
    (p := fun a _ => ∀ g h, M.act g (N.act h a) = N.act h (M.act g a)) h₀ (fun c g h => ?_)
    (fun a b _ _ ha hb g h => ?_) (fun a b _ _ ha hb g h => ?_)
    (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin k s)
  · simp only [Algebra.algebraMap_eq_smul_one, map_smul, M.act_one, N.act_one, smul_smul]
    ring_nf
  · simp [ha g h, hb g h]
  · have hM : ∀ a b (g : H), M.act g (a * b) =
        ∑ i ∈ (ℛ k g).index,
          M.act ((ℛ k g).left i) a *
            M.act ((ℛ k g).right i) b := fun a b g => by
      rw [← actionHom_apply, map_mul, (ℛ k g).convMul_apply]
      rfl
    have hN : ∀ a b (h : K), N.act h (a * b) =
        ∑ i ∈ (ℛ k h).index,
          N.act ((ℛ k h).left i) a *
            N.act ((ℛ k h).right i) b := fun a b h => by
      rw [← actionHom_apply, map_mul, (ℛ k h).convMul_apply]
      rfl
    simp only [hM, hN, map_sum, ha, hb]
    exact Finset.sum_comm

section Family

variable {V : Type*} {d : V → ℕ} {H : V → Type*} [∀ w, Ring (H w)] [∀ w, Bialgebra k (H w)]
  (R R' : ∀ w r, H w →ₐ[k] Matrix (Fin (d r)) (Fin (d r)) k)

/-- The entries of the matrices that every vertex gauges. -/
def gaugedEntries (θ : ∀ w, A →ₐ[k] WithConv (H w →ₗ[k] A)) : Set A :=
  {a | ∃ (r c : V) (M : Matrix (Fin (d r)) (Fin (d c)) A) (i : Fin (d r)) (j : Fin (d c)),
    (∀ w, IsGaugedBy (R w r) (R' w c) (θ w) M) ∧ a = M i j}

/-- Homomorphisms to the convolution algebras that gauge matrices of generators by commuting
representations come from commuting module algebras. -/
theorem exists_moduleAlgebra_of_gauge (θ : ∀ w, A →ₐ[k] WithConv (H w →ₗ[k] A))
    (hs : Algebra.adjoin k (gaugedEntries R R' θ) = ⊤)
    (hR : ∀ u w r, u ≠ w → ∀ g h, Commute (R u r g) (R w r h))
    (hR' : ∀ u w r, u ≠ w → ∀ g h, Commute (R' u r g) (R' w r h)) :
    ∃ τ : ∀ w, Bialgebra.ModuleAlgebra k (H w) A,
      (∀ w h a, (τ w).act h a = (θ w a).ofConv h) ∧
        ∀ u w, u ≠ w → ∀ g h, Commute ((τ u).act g) ((τ w).act h) := by
  have h₁ : ∀ w, ∀ a ∈ gaugedEntries R R' θ, (θ w a).ofConv 1 = a := by
    rintro w a ⟨r, c, M, i, j, hM, rfl⟩
    rw [(hM w).apply, map_one, Fintype.sum_eq_single (i, j) fun x hx => by simp [hx]]
    simp
  have h₂ : ∀ w, ∀ a ∈ gaugedEntries R R' θ, ∀ g h : H w,
      (θ w a).ofConv (g * h) = (θ w ((θ w a).ofConv h)).ofConv g := by
    rintro w a ⟨r, c, M, i, j, hM, rfl⟩ g h
    rw [(hM w).apply, (hM w).apply, map_sum, ofConv_sum, LinearMap.sum_apply]
    simp only [map_smul, ofConv_smul, LinearMap.smul_apply, (hM w).apply, map_mul,
      Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  refine ⟨fun w => moduleAlgebraOfHom (θ w) _ hs (h₁ w) (h₂ w), fun w h a => rfl,
    fun u w huw g h => ?_⟩
  refine commute_act_of_adjoin _ _ hs ?_ g h
  rintro a ⟨r, c, M, i, j, hM, rfl⟩ g h
  simp only [moduleAlgebraOfHom_act]
  rw [(hM w).apply, (hM u).apply, map_sum, map_sum, ofConv_sum, ofConv_sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [map_smul, ofConv_smul, LinearMap.smul_apply, (hM w).apply, (hM u).apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  refine congrArg (· • M x.1 x.2) ?_
  have := congrFun (congrFun (commute_kronRep _ _ _ _ (hR u w r huw) (hR' u w c huw) g h).eq x)
    (i, j)
  simpa only [Matrix.mul_apply, mul_comm] using this

end Family

end QuantumGroup.QuiverFrobenius

end
