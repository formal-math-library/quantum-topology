/-
The twist of the dual of a module of the restricted quantum group is the transpose of the twist,
on lattice modules and on all their base changes.
-/
import Canon.Lemmas.QuantumInvariant.TwistDual
import Canon.Lemmas.QuantumGroup.RestrictedWord
import Canon.Lemmas.QuantumGroup.RestrictedDualBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedDualFinite
import Canon.Lemmas.QuantumGroup.RestrictedTensorBaseChange

/-!
# The twist of the dual module of the restricted quantum group

The twist `θ = ∑ β K_{2ρ} α` of a module of the restricted quantum group at `q = s ^ D`
(`QuantumGroup.RestrictedUq.twist`, with `R = ∑ α ⊗ β` the R-matrix of the module with itself)
acts on the dual module by the transpose of its action on the module.  This file proves it on
the modules of the source, in every finite type:

* `toMatrixAlgEquiv_twist`: in a basis, the twist is the partial trace over the first factor,
  twisted by `K_{2ρ}`, of the matrix of the braiding of the module with itself.
* `toMatrixAlgEquiv_twist_dualRep_of_field`: over an algebraically closed field of
  characteristic zero, at a parameter that is not a root of unity, the matrix of the twist of
  the dual in the dual basis is the transpose of the matrix of the twist.  There the module is
  a sum of highest weight modules, the twist commutes with the quantum group and multiplies a
  highest weight vector of weight `ν` by `q ^ (ν, ν + 2ρ)`, and the dual of a highest weight
  module of lowest weight `w₀ ν` has highest weight `-w₀ ν`
  (`QuantumGroup.twistedTrace_submatrix_swap_braiding_of_dual`).
* `toMatrixAlgEquiv_twist_of_baseChange`: the matrix of the twist commutes with base change.
* `toMatrixAlgEquiv_twist_dualRep_of_isDomain`: the same transposition on modules of type 1 on
  free modules of finite rank over a domain `B₀` that is a `ℚ`-algebra, at `q₀ = s₀ ^ D` not a
  root of unity (for instance `ℚ[T, T⁻¹]` at `T ^ D`), through the algebraic closure of the
  field of fractions.
* `twist_dualRep_of_baseChange`: hence on all base changes of such modules along a ring
  homomorphism `φ : B₀ →+* B`, at the image `s` of `s₀`, the twist of the dual module is the
  transpose of the twist; here `q = s ^ D` may be a root of unity.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

open scoped Matrix

/-! ### The matrix of the twist -/

section Matrices

variable {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The twisted partial trace commutes with a homomorphism of the rings of entries. -/
theorem twistedTrace_map {B' : Type*} [CommRing B'] (φ : B →+* B') (G : Matrix ι ι B)
    (M : Matrix (ι × ι) (ι × ι) B) :
    twistedTrace (G.map φ) (M.map φ) = (twistedTrace G M).map φ := by
  ext a b
  simp [twistedTrace_apply, map_sum, map_mul]

/-- For a matrix `G` and an element `X = ∑ α ⊗ β` of the tensor square of the matrix algebra,
the matrix `∑ β G α` is the partial trace over the first factor, twisted by `G`, of the matrix
of `x ⊗ y ↦ ∑ β y ⊗ α x` on pairs. -/
theorem mul'_comm_tmul_one_mul (G : Matrix ι ι B) (X : Matrix ι ι B ⊗[B] Matrix ι ι B) :
    LinearMap.mul' B (Matrix ι ι B)
        (TensorProduct.comm B (Matrix ι ι B) (Matrix ι ι B) ((G ⊗ₜ[B] 1) * X)) =
      twistedTrace G (((Matrix.kroneckerAlgEquiv ι ι B X).submatrix id Prod.swap).submatrix
        Prod.swap Prod.swap) := by
  induction X using TensorProduct.induction_on with
  | zero =>
    ext a b
    simp [twistedTrace_apply]
  | tmul A A' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.comm_tmul,
      LinearMap.mul'_apply, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
    ext x y
    rw [twistedTrace_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  | add X Y hX hY =>
    rw [mul_add, map_add, map_add, hX, hY, map_add, ← twistedTrace_add]
    rfl

end Matrices

section Twist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {B : Type*} [CommRing B]
  {s : Bˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module B V]

/-- **The matrix of the twist.**  In a basis of the module, the twist `∑ β K_{2ρ} α` is the
partial trace over the first factor, twisted by the matrix of `K_{2ρ}`, of the matrix on pairs
of `x ⊗ y ↦ ∑ β y ⊗ α x`, where `R = ∑ α ⊗ β` is the R-matrix of the module with itself. -/
theorem toMatrixAlgEquiv_twist
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (b : Basis ι B V) (w : List I) :
    LinearMap.toMatrixAlgEquiv b (twist C s ρ w) =
      twistedTrace
        (LinearMap.toMatrixAlgEquiv b (ρ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho)))
        (((Matrix.kroneckerAlgEquiv ι ι B (Algebra.TensorProduct.congr
          (LinearMap.toMatrixAlgEquiv b) (LinearMap.toMatrixAlgEquiv b)
            (rMatrix C s ρ ρ w))).submatrix id Prod.swap).submatrix Prod.swap Prod.swap) := by
  rw [← mul'_comm_tmul_one_mul, twist, ← map_mul'_comm (LinearMap.toMatrixAlgEquiv b), map_mul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  rfl

end Twist

/-! ### Over an algebraically closed field, at a parameter that is not a root of unity -/

section Field

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V]
  [Module k V]
  {hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0}
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {b : Basis ι k V}

omit [Algebra ℚ k] in
/-- For a module of type 1 over a field, at a parameter that is not a root of unity, the matrix
of the twist is the partial trace over the first factor of the braiding of the matrix module,
twisted by `K_{2ρ}`. -/
theorem toMatrixAlgEquiv_twist_of_field (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.toMatrixAlgEquiv b (twist C s ρ w) =
      twistedTrace (uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((QuantumGroup.braiding C s (uqMatrix hζ ρ b) (uqMatrix hζ ρ b) w).submatrix
          Prod.swap Prod.swap) := by
  rw [toMatrixAlgEquiv_twist, rMatrix_eq_rMatrixAlong s ρ ρ hw,
    congr_toMatrixAlgEquiv_rMatrixAlong (hζ := hζ) hq hρ hρ w, braiding_of_isLongestWord hw,
    uqMatrix_K]

/-- In the matrix module of the dual of a module, with the dual basis, `K_μ` acts by the
transpose of the matrix of `K_{-μ}`. -/
theorem uqMatrix_dualRep_K (μ : I →₀ ℤ) :
    uqMatrix hζ (Hopf.dualRep ρ) b.dualBasis
        (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ) =
      (uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (-μ)))ᵀ := by
  rw [uqMatrix_K, uqMatrix_K, toMatrixAlgEquiv_dualRep, antipode_K]

/-- In the matrix module of the dual of a module, with the dual basis, `E_i` acts by the
transpose of the matrix of `-E_i K_i⁻¹`. -/
theorem uqMatrix_dualRep_E (i : I) :
    uqMatrix hζ (Hopf.dualRep ρ) b.dualBasis
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(uqMatrix hζ ρ b (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) *
        uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C)
          (-Finsupp.single i 1)))ᵀ := by
  have h1 : ∀ (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V),
      uqMatrix hζ σ b (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b (σ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1)) := by
    intro σ
    change LinearMap.toMatrixAlgEquiv b
      (σ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.E k _ _ i))) = _
    rw [ofUq_E]
  have h2 : uqMatrix hζ (Hopf.dualRep ρ) b.dualBasis
      (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) =
      LinearMap.toMatrixAlgEquiv b.dualBasis
        (Hopf.dualRep ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1)) := by
    change LinearMap.toMatrixAlgEquiv b.dualBasis
      (Hopf.dualRep ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.E k _ _ i))) = _
    rw [ofUq_E]
  rw [h2, h1, uqMatrix_K, toMatrixAlgEquiv_dualRep, antipode_E_one, map_neg, map_neg, map_mul,
    map_mul, Matrix.transpose_neg]
  rfl

/-- In the matrix module of the dual of a module, with the dual basis, `F_i` acts by the
transpose of the matrix of `-K_i F_i`. -/
theorem uqMatrix_dualRep_F (i : I) :
    uqMatrix hζ (Hopf.dualRep ρ) b.dualBasis
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
        uqMatrix hζ ρ b (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i))ᵀ := by
  have h1 : ∀ (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V),
      uqMatrix hζ σ b (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b (σ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1)) := by
    intro σ
    change LinearMap.toMatrixAlgEquiv b
      (σ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.F k _ _ i))) = _
    rw [ofUq_F]
  have h2 : uqMatrix hζ (Hopf.dualRep ρ) b.dualBasis
      (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) =
      LinearMap.toMatrixAlgEquiv b.dualBasis
        (Hopf.dualRep ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1)) := by
    change LinearMap.toMatrixAlgEquiv b.dualBasis
      (Hopf.dualRep ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.F k _ _ i))) = _
    rw [ofUq_F]
  rw [h2, h1, uqMatrix_K, toMatrixAlgEquiv_dualRep, antipode_F_one, map_neg, map_neg, map_mul,
    map_mul, Matrix.transpose_neg]
  rfl

/-- **The twist of the dual over an algebraically closed field.**  Over an algebraically closed
field of characteristic zero, at a parameter `q = s ^ D` that is not a root of unity, let `ρ` be
a module of type 1 of the restricted quantum group with a finite basis `b`.  In the dual basis,
the matrix of the twist of the dual module is the transpose of the matrix of the twist
of `ρ`. -/
theorem toMatrixAlgEquiv_twist_dualRep_of_field [IsAlgClosed k]
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (b : Basis ι k V)
    {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.toMatrixAlgEquiv b.dualBasis (twist C s (Hopf.dualRep ρ) w) =
      (LinearMap.toMatrixAlgEquiv b (twist C s ρ w))ᵀ := by
  have hζ := val_qRoot_sub_val_inv_ne_zero (C := C) hq
  have hfin : Module.Finite k V := Module.Finite.of_basis b
  have hρ' : IsTypeOne (Hopf.dualRep ρ) := hρ.dualRep_of_finite
  have h2 : (2 : k) ≠ 0 := by
    have := algebraRat.charZero k
    exact two_ne_zero
  rw [toMatrixAlgEquiv_twist_of_field (hζ := hζ) hq hρ' hw,
    toMatrixAlgEquiv_twist_of_field (hζ := hζ) hq hρ hw]
  exact twistedTrace_submatrix_swap_braiding_of_dual h2 hq
    (iSup_weightVectors_uqMatrix (hζ := hζ) (b := b) hρ)
    (iSup_weightVectors_uqMatrix (hζ := hζ) (b := b.dualBasis) hρ')
    uqMatrix_dualRep_K uqMatrix_dualRep_E uqMatrix_dualRep_F hw

end Field

/-! ### Lattice modules and their base changes -/

section BaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ : Type*} [CommRing B₀] [IsDomain B₀] {s₀ : B₀ˣ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V₀ : Type*} [AddCommGroup V₀] [Module B₀ V₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}

/-- **The twist commutes with base change.**  Let `B₀` be a domain, `s₀` a unit of `B₀` such
that `q₀ = s₀ ^ D` is not a root of unity, and `ρ₀` a module of type 1 of the restricted quantum
group at `q₀` on a free `B₀`-module with a finite basis `b₀`.  Let `φ : B₀ →+* B` be a ring
homomorphism, `s` the image of `s₀`, and `ρ` a module over `B`, with a basis `b`, that is a base
change of `ρ₀`.  The matrix of the twist of `ρ` is the image under `φ` of the matrix of the
twist of `ρ₀`. -/
theorem toMatrixAlgEquiv_twist_of_baseChange (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V : Type*} [AddCommGroup V] [Module B V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    (b : Basis ι B V)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.toMatrixAlgEquiv b (twist C s ρ w) =
      (LinearMap.toMatrixAlgEquiv b₀ (twist C s₀ ρ₀ w)).map φ := by
  by_cases hw : C.IsLongestWord w
  · obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
    have hfin := finite_support_weightProj_of_isDomain hρ₀ b₀
    have key := mapMatrixTensor_rMatrixAlong hs hρ hρ hρ₀ hρ₀ N hN hN hfin hfin w
    have hK : LinearMap.toMatrixAlgEquiv b
        (ρ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho)) =
        (LinearMap.toMatrixAlgEquiv b₀
          (ρ₀ (K (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) C.twoRho))).map φ :=
      hρ ⟨_, Algebra.subset_adjoin (Or.inr ⟨C.twoRho, rfl⟩)⟩
    rw [toMatrixAlgEquiv_twist, toMatrixAlgEquiv_twist, rMatrix_eq_rMatrixAlong s ρ ρ hw,
      rMatrix_eq_rMatrixAlong s₀ ρ₀ ρ₀ hw, ← key, kroneckerAlgEquiv_mapMatrixTensor, hK,
      ← twistedTrace_map]
    rfl
  · rw [twist, twist, rMatrix_of_not_isLongestWord s ρ ρ hw,
      rMatrix_of_not_isLongestWord s₀ ρ₀ ρ₀ hw]
    simp

/-- **The twist of the dual of a lattice module.**  Let `B₀` be a domain that is a
`ℚ`-algebra, `s₀` a unit of `B₀` such that `q₀ = s₀ ^ D` is not a root of unity, and `ρ₀` a
module of type 1 of the restricted quantum group at `q₀` on a free `B₀`-module with a finite
basis `b₀`.  In the dual basis, the matrix of the twist of the dual module is the transpose of
the matrix of the twist of `ρ₀`. -/
theorem toMatrixAlgEquiv_twist_dualRep_of_isDomain [Algebra ℚ B₀]
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀)
    {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.toMatrixAlgEquiv b₀.dualBasis (twist C s₀ (Hopf.dualRep ρ₀) w) =
      (LinearMap.toMatrixAlgEquiv b₀ (twist C s₀ ρ₀ w))ᵀ := by
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hfin : Module.Finite B₀ V₀ := Module.Finite.of_basis b₀
  have hρ₀' : IsTypeOne (Hopf.dualRep ρ₀) := hρ₀.dualRep_of_finite
  have hL := toMatrixAlgEquiv_twist_dualRep_of_field (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hb hρ₀) (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι) hw
  rw [toMatrixAlgEquiv_twist_of_baseChange hq hρ₀ b₀ (toAlgClosure B₀) rfl
      (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι) hb w,
    toMatrixAlgEquiv_twist_of_baseChange hq hρ₀' b₀.dualBasis (toAlgClosure B₀) rfl
      (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι).dualBasis
      (toMatrixAlgEquiv_dualRep_of_baseChange _ (toAlgClosure B₀) hb) w,
    ← Matrix.transpose_map] at hL
  exact Matrix.map_injective (toAlgClosure_injective B₀) hL

/-- **The twist of the dual of a base change of a lattice module.**  Let `B₀` be a domain that
is a `ℚ`-algebra, `s₀` a unit of `B₀` such that `q₀ = s₀ ^ D` is not a root of unity, and `ρ₀` a
module of type 1 of the restricted quantum group at `q₀` on a free `B₀`-module with a finite
basis.  Let `φ : B₀ →+* B` be a homomorphism to a commutative `ℚ`-algebra, `s` the image of
`s₀`, and `ρ` a module of the restricted quantum group at `q = s ^ D` over `B`, with a basis,
that is a base change of `ρ₀`.  The twist of the dual module of `ρ` is the transpose of the
twist of `ρ`.  Here `q` may be a root of unity. -/
theorem twist_dualRep_of_baseChange [Algebra ℚ B₀]
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀)
    {B : Type*} [CommRing B] [Algebra ℚ B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) {V : Type*} [AddCommGroup V] [Module B V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    (b : Basis ι B V)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    {w : List I} (hw : C.IsLongestWord w) :
    twist C s (Hopf.dualRep ρ) w = Module.Dual.transpose (R := B) (twist C s ρ w) := by
  have hfin : Module.Finite B₀ V₀ := Module.Finite.of_basis b₀
  refine (LinearMap.toMatrixAlgEquiv b.dualBasis).injective ?_
  have ht : LinearMap.toMatrixAlgEquiv b.dualBasis
      (Module.Dual.transpose (R := B) (twist C s ρ w)) =
      (LinearMap.toMatrixAlgEquiv b (twist C s ρ w))ᵀ :=
    LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b) _
  rw [ht, toMatrixAlgEquiv_twist_of_baseChange hq hρ₀.dualRep_of_finite b₀.dualBasis φ hs
      b.dualBasis (toMatrixAlgEquiv_dualRep_of_baseChange _ φ hρ) w,
    toMatrixAlgEquiv_twist_of_baseChange hq hρ₀ b₀ φ hs b hρ w,
    toMatrixAlgEquiv_twist_dualRep_of_isDomain hq hρ₀ b₀ hw, Matrix.transpose_map]

end BaseChange

end RestrictedUq

end QuantumGroup
