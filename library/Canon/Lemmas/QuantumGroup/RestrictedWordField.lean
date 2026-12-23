/-
The product formula for the R-matrix of the restricted quantum group over a field, at a
parameter that is not a root of unity, does not depend on the reduced word.
-/
import Canon.Lemmas.QuantumInvariant.BraidingWord
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.Lemmas.Tilting.TypeOneDecomposition

/-!
# The product formula over a field at a generic parameter

Let `k` be a field and `s` a unit of `k` such that `q = s ^ D` is not a root of unity.  A module
`ρ` of the restricted quantum group at `q` on a vector space with a finite basis `b` is a
matrix module of the quantum group `Uq k q` (`QuantumGroup.RestrictedUq.uqMatrix`): `E_i` and
`F_i` act as the first divided powers.

* The divided powers of the generators act on it as the divided powers of the restricted quantum
  group (`uqMatrix_dividedPower_E`, `uqMatrix_dividedPower_F`), so these vanish from some index
  on (`exists_forall_E_F_eq_zero_of_field`).
* The weight vectors of `ρ` are weight vectors of the matrix module, and for `ρ` of type 1 the
  weight projections agree (`toMatrixAlgEquiv_weightProj`).
* Hence the product formula `rMatrixAlong` of two modules of type 1 is carried to the product
  formula of the matrix modules (`congr_toMatrixAlgEquiv_rMatrixAlong`), and, over an
  algebraically closed field in which `2 ≠ 0`, it does not depend on the reduced word of the
  longest element (`rMatrixAlong_eq_of_isLongestWord_of_field`).
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- When `q = s ^ D` is not a root of unity, `q_i ≠ q_i⁻¹` for every index `i`. -/
theorem val_qRoot_sub_val_inv_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (i : I) :
    (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  have h1 : (s ^ C.index) ^ C.d i = ((s ^ C.index) ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.1 h)
  have h2 : (s ^ C.index) ^ (C.d i * 2) = 1 := by
    rw [pow_mul, pow_two]
    exact mul_eq_one_iff_eq_inv.2 h1
  exact hq (C.d i * 2) (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero) h2

/-- When `q = s ^ D` is not a root of unity, neither is `q_i`. -/
theorem qRoot_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (i : I) (n : ℕ)
    (hn : n ≠ 0) : ((s ^ C.index) ^ C.d i) ^ n ≠ 1 := by
  rw [← pow_mul]
  exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)

/-- The matrix module of the quantum group at `q = s ^ D` over a field given by a module `ρ` of
the restricted quantum group at `q` and a finite basis `b` of its vector space, when
`q_i ≠ q_i⁻¹` for all `i`: the generators `E_i` and `F_i` act as the first divided powers
`E_i^(1)` and `F_i^(1)`, and `K_μ` as `K_μ`, in the basis `b`. -/
noncomputable def uqMatrix
    (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
    (b : Basis ι k V) : Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Matrix ι ι k :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    (ρ.comp (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ))

variable {hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) -
    ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0}
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}
  {b : Basis ι k V} {c : Basis ι' k W}

omit [Fintype I] [DecidableEq I] in
/-- The matrix of a linear map in a basis acts on the coordinates of a vector as the map acts
on the vector. -/
theorem toMatrixAlgEquiv_mulVec_equivFun {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Basis ι R M) (f : Module.End R M) (v : M) :
    (LinearMap.toMatrixAlgEquiv b f).mulVec (b.equivFun v) = b.equivFun (f v) :=
  LinearMap.toMatrix_mulVec_repr b b f v

/-- In the matrix module `K_μ` acts as `K_μ` of the restricted quantum group. -/
theorem uqMatrix_K (μ : I →₀ ℤ) :
    uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ) =
      LinearMap.toMatrixAlgEquiv b (ρ (K (RootDatum.rootLattice C) k (s ^ C.index) μ)) := by
  change LinearMap.toMatrixAlgEquiv b
    (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (Uq.K k _ _ μ))) = _
  rw [ofUq_K]

/-- In the matrix module the divided powers of `E_i` act as the divided powers `E_i^(t)` of the
restricted quantum group, at a parameter that is not a root of unity. -/
theorem uqMatrix_dividedPower_E (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (i : I) (t : ℕ) :
    uqMatrix hζ ρ b (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) t) =
      LinearMap.toMatrixAlgEquiv b (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i t)) := by
  change LinearMap.toMatrixAlgEquiv b
    (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (dividedPowerB _ (Uq.E k _ _ i) t))) = _
  rw [map_dividedPower, ofUq_E, ← E_eq_dividedPower _ _ _ i t
    (IsUnit.mk0 _ (KBinomial.qFactorial_ne_zero (qRoot_pow_ne_one hq i) t))]

/-- In the matrix module the divided powers of `F_i` act as the divided powers `F_i^(t)` of the
restricted quantum group, at a parameter that is not a root of unity. -/
theorem uqMatrix_dividedPower_F (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (i : I) (t : ℕ) :
    uqMatrix hζ ρ b (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) t) =
      LinearMap.toMatrixAlgEquiv b (ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i t)) := by
  change LinearMap.toMatrixAlgEquiv b
    (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ (dividedPowerB _ (Uq.F k _ _ i) t))) = _
  rw [map_dividedPower, ofUq_F, ← F_eq_dividedPower _ _ _ i t
    (IsUnit.mk0 _ (KBinomial.qFactorial_ne_zero (qRoot_pow_ne_one hq i) t))]

/-- The coordinates of a vector of weight `x` of a module of the restricted quantum group form
a vector of weight `x` of its matrix module. -/
theorem equivFun_mem_weightVectors {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) :
    b.equivFun v ∈ weightVectors C s (uqMatrix hζ ρ b) x := by
  rw [mem_weightVectors]
  intro i
  have hr : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  rw [uqMatrix_K, toMatrixAlgEquiv_mulVec_equivFun, ← hr, (hv i).1, map_smul, zpow_mul,
    zpow_natCast]

/-- The matrix module of a module of type 1 is the sum of its weight spaces. -/
theorem iSup_weightVectors_uqMatrix (hρ : IsTypeOne ρ) :
    ⨆ μ, weightVectors C s (uqMatrix hζ ρ b) μ = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have h : ∀ v : V, b.equivFun v ∈ ⨆ μ, weightVectors C s (uqMatrix hζ ρ b) μ := by
    intro v
    refine hρ.induction (p := fun v => b.equivFun v ∈ ⨆ μ, weightVectors C s (uqMatrix hζ ρ b) μ)
      ?_ (fun a a' ha ha' => ?_) (fun x v hv => ?_) v
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ ha ha'
    · exact Submodule.mem_iSup_of_mem x (equivFun_mem_weightVectors hv)
  have hy := h (b.equivFun.symm y)
  rwa [LinearEquiv.apply_symm_apply] at hy

/-- For a module of type 1 at a parameter that is not a root of unity, the matrix in the basis
`b` of the weight projection is the weight projection of the matrix module. -/
theorem toMatrixAlgEquiv_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (x : I → ℤ) :
    LinearMap.toMatrixAlgEquiv b (weightProj ρ x) =
      QuantumGroup.weightProj C s (uqMatrix hζ ρ b) x := by
  classical
  have hW := iSup_weightVectors_uqMatrix (hζ := hζ) (b := b) hρ
  refine matrix_ext_of_mulVec fun y => ?_
  have h : ∀ v : V, (LinearMap.toMatrixAlgEquiv b (weightProj ρ x)).mulVec (b.equivFun v) =
      (QuantumGroup.weightProj C s (uqMatrix hζ ρ b) x).mulVec (b.equivFun v) := by
    intro v
    refine hρ.induction (p := fun v =>
      (LinearMap.toMatrixAlgEquiv b (weightProj ρ x)).mulVec (b.equivFun v) =
        (QuantumGroup.weightProj C s (uqMatrix hζ ρ b) x).mulVec (b.equivFun v))
      ?_ (fun a a' ha ha' => ?_) (fun z v hv => ?_) v
    · rw [map_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · rw [map_add, Matrix.mulVec_add, Matrix.mulVec_add, ha, ha']
    · rw [toMatrixAlgEquiv_mulVec_equivFun, hρ.weightProj_apply_eq_ite hv x]
      split_ifs with hzx
      · subst hzx
        rw [weightProj_mulVec_of_mem hq hW (equivFun_mem_weightVectors hv)]
      · rw [weightProj_mulVec_of_mem_of_ne hq hW (equivFun_mem_weightVectors hv) hzx, map_zero]
  have hy := h (b.equivFun.symm y)
  rwa [LinearEquiv.apply_symm_apply] at hy

/-- On a module of type 1 of finite dimension over a field, at a parameter that is not a root of
unity, the divided powers `E_i^(t)` and `F_i^(t)` vanish for all large `t`, with a bound that
does not depend on `i`. -/
theorem exists_forall_E_F_eq_zero_of_field (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (b : Basis ι k V) :
    ∃ N : ℕ, ∀ (i : I) (t : ℕ), N ≤ t →
      ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i t) = 0 ∧
        ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i t) = 0 := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero hq
    (iSup_weightVectors_uqMatrix (hζ := val_qRoot_sub_val_inv_ne_zero hq) (b := b) hρ)
  refine ⟨N, fun i t ht => ⟨?_, ?_⟩⟩
  · have h := (hN i t ht).1
    rw [uqMatrix_dividedPower_E hq] at h
    exact (LinearMap.toMatrixAlgEquiv b).injective (h.trans (map_zero _).symm)
  · have h := (hN i t ht).2
    rw [uqMatrix_dividedPower_F hq] at h
    exact (LinearMap.toMatrixAlgEquiv b).injective (h.trans (map_zero _).symm)

/-- For two modules of type 1 at a parameter that is not a root of unity, the matrices in two
bases carry the product formula `rMatrixAlong` along any word to the product formula of the
matrix modules. -/
theorem congr_toMatrixAlgEquiv_rMatrixAlong (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (w : List I) :
    Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b) (LinearMap.toMatrixAlgEquiv c)
        (rMatrixAlong C s ρ σ w) =
      QuantumGroup.rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : kˣ) : k))
        (fun i => (s ^ C.index) ^ C.d i)
        (fun i t => uqMatrix hζ ρ b (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => uqMatrix hζ ρ b (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (QuantumGroup.weightProj C s (uqMatrix hζ ρ b))
        (fun i t => uqMatrix hζ σ c (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => uqMatrix hζ σ c (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (QuantumGroup.weightProj C s (uqMatrix hζ σ c)) w := by
  have hPρ : QuantumGroup.weightProj C s (uqMatrix hζ ρ b) =
      fun μ => LinearMap.toMatrixAlgEquiv b (weightProj ρ μ) :=
    funext fun μ => (toMatrixAlgEquiv_weightProj hq hρ μ).symm
  have hPσ : QuantumGroup.weightProj C s (uqMatrix hζ σ c) =
      fun μ => LinearMap.toMatrixAlgEquiv c (weightProj σ μ) :=
    funext fun μ => (toMatrixAlgEquiv_weightProj hq hσ μ).symm
  rw [rMatrixAlong_eq_rMatrix, map_rMatrix, hPρ, hPσ]
  simp only [uqMatrix_dividedPower_E hq, uqMatrix_dividedPower_F hq]

/-- **Over a field, at a parameter that is not a root of unity, the product formula for the
R-matrix does not depend on the reduced word.**  Let `k` be an algebraically closed field in
which `2 ≠ 0`, let `q = s ^ D` not be a root of unity, and let `ρ` and `σ` be modules of type 1
of the restricted quantum group at `q` on vector spaces with finite bases.  The product formulas
along any two reduced words of the longest element of the Weyl group are equal. -/
theorem rMatrixAlong_eq_of_isLongestWord_of_field [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (b : Basis ι k V) (c : Basis ι' k W) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : rMatrixAlong C s ρ σ w = rMatrixAlong C s ρ σ w' := by
  have hζ := val_qRoot_sub_val_inv_ne_zero (C := C) hq
  have hb := braiding_eq_of_isLongestWord h2 hq
    (iSup_weightVectors_uqMatrix (hζ := hζ) (b := c) hσ)
    (iSup_weightVectors_uqMatrix (hζ := hζ) (b := b) hρ) hw hw'
  rw [braiding_of_isLongestWord hw, braiding_of_isLongestWord hw',
    ← congr_toMatrixAlgEquiv_rMatrixAlong hq hρ hσ w,
    ← congr_toMatrixAlgEquiv_rMatrixAlong hq hρ hσ w'] at hb
  have hb' := congrArg (fun M : Matrix (ι × ι') (ι' × ι) k => M.submatrix id Prod.swap) hb
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Prod.swap_swap_eq,
    Matrix.submatrix_id_id] at hb'
  exact (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b)
    (LinearMap.toMatrixAlgEquiv c)).injective ((Matrix.kroneckerAlgEquiv ι ι' k).injective hb')

end RestrictedUq

end QuantumGroup
