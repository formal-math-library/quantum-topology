import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Block
import Canon.Lemmas.QuantumSl2.RMatrix
import Canon.Published3.QuantumSl2.QuasiRMatrix
import Canon.Published3.QuantumSl2.TensorProduct

/-!
# The R-matrix between a block of sites and the last site

On the tensor power of a Weyl module of quantum `sl₂` some proofs use a quasi-R-matrix and a Cartan
twist between the first `p` factors and the last one.  The first `p` factors form an official weight
module, the tensor power of the Weyl module.  The two operators are the official quasi-R-matrix and
Cartan factor of this module and the last factor, at the inverse of the parameter; the two versions
of the Cartan factor differ by a scalar.

## Main definitions

* `Published3.Links.SiteRMatrix.siteModule`, `Published3.Links.SiteRMatrix.blockModule`: the Weyl
  module and its tensor power as official weight modules, with the matrices of the proofs.

## Main results

* `Published3.Links.SiteRMatrix.blockModule_succ`: the tensor power is the official one.
* `Published3.Links.SiteRMatrix.thetaLast_eq`: the quasi-R-matrix.
* `Published3.Links.SiteRMatrix.cartanLast_eq`: the Cartan factor.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix
open QuantumSl2 (WeightModuleB)
open scoped Kronecker

namespace Published3.Links.SiteRMatrix

universe u

variable {k : Type u} [Field k] (v : kˣ) (n : ℕ)

/-- The Weyl module of highest weight `n` in its basis of divided powers `F ^ j / [j]!`, as an
official weight module. -/
def siteModule : WeightModuleB v where
  ι := Fin (n + 1)
  wt i := (n : ℤ) - 2 * ((i : ℕ) : ℤ)
  E := Sl2Weyl.E v n
  F := Sl2Weyl.F v n
  E_wt i j h := by
    rw [Sl2Weyl.E_apply] at h
    split_ifs at h with hij
    · rw [← hij]
      push_cast
      ring
    · exact absurd rfl h
  F_wt i j h := by
    rw [Sl2Weyl.F_apply] at h
    split_ifs at h with hij
    · rw [hij]
      push_cast
      ring
    · exact absurd rfl h
  comm := by
    ext i j
    rw [Matrix.sub_apply, Sl2Weyl.E_mul_F_apply, Sl2Weyl.F_mul_E_apply, Matrix.diagonal_apply]
    split_ifs
    · have hi : ((n - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - (i : ℕ) := by
        have := i.isLt
        omega
      have h := qInt_mul_qInt_sub_cyclic v ((n : ℤ) - (i : ℕ)) (i : ℕ) (-1)
      have h1 : (-1 - ((n : ℤ) - (i : ℕ))) = -((n : ℤ) - (i : ℕ) + 1) := by ring
      have h2 : (n : ℤ) - (i : ℕ) - (i : ℕ) = n - 2 * (i : ℕ) := by ring
      rw [sub_neg_eq_add, qInt_neg_one, h1, h2, qInt_neg] at h
      rw [hi]
      linear_combination h
    · rw [sub_zero]

/-- A labelling of `p + 1` sites as the label of the last site and the labels of the first ones. -/
abbrev lastFirst (p : ℕ) : Fin (n + 1) × (Fin p → Fin (n + 1)) ≃ (Fin (p + 1) → Fin (n + 1)) :=
  Fin.snocEquiv fun _ => Fin (n + 1)

/-- The action of `E` on `p + 1` sites is `E ⊗ K + 1 ⊗ E`, with the last site as the left tensor
factor. -/
theorem eAll_succ_submatrix (p : ℕ) :
    (eAll v n (p + 1)).submatrix (lastFirst n p) (lastFirst n p) =
      Sl2Weyl.E v n ⊗ₖ kSet v n Finset.univ + 1 ⊗ₖ eAll v n p := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.submatrix_apply, eAll_succ_last, Matrix.add_apply, extend_mul_single_last_apply,
    extend_apply]
  simp [Fin.snocEquiv, Matrix.one_apply, add_comm, mul_comm]

/-- The action of `F` on `p + 1` sites is `F ⊗ 1 + K⁻¹ ⊗ F`, with the last site as the left tensor
factor. -/
theorem fAll_succ_submatrix (p : ℕ) :
    (fAll v n (p + 1)).submatrix (lastFirst n p) (lastFirst n p) =
      Sl2Weyl.F v n ⊗ₖ 1 + Sl2Weyl.Kinv v n ⊗ₖ fAll v n p := by
  ext ⟨x, a⟩ ⟨y, b⟩
  have h := one_mul (single (Fin.last p) (Sl2Weyl.F v n))
  rw [← extend_one] at h
  rw [Matrix.submatrix_apply, fAll_succ_last, ← h, Matrix.add_apply, extend_mul_single_last_apply,
    extend_mul_single_last_apply]
  simp [Fin.snocEquiv, Matrix.one_apply, add_comm, mul_comm]

/-- The weight of a labelling of `p + 1` sites is the sum of the weights of the last site and of the
first sites. -/
theorem weight_succ (p : ℕ) (x : Fin (n + 1) × (Fin p → Fin (n + 1))) :
    weight n (p + 1) (lastFirst n p x) = (siteModule v n).wt x.1 + weight n p x.2 := by
  rw [weight, weight, Fin.sum_univ_castSucc, add_comm]
  simp [Fin.snocEquiv, siteModule]

/-- The matrix of `K⁻¹` on the Weyl module. -/
theorem Kinv_siteModule : (siteModule v n).Kinv = Sl2Weyl.Kinv v n := by
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  exact congrArg (fun a : ℤ => ((v ^ a : kˣ) : k)) (neg_sub _ _)

/-- The matrices of `E` and `F` on the tensor power satisfy the relations of a weight module. -/
theorem isWeightModule (p : ℕ) :
    (∀ a b, eAll v n p a b ≠ 0 → weight n p a = weight n p b + 2) ∧
      (∀ a b, fAll v n p a b ≠ 0 → weight n p a = weight n p b - 2) ∧
      eAll v n p * fAll v n p - fAll v n p * eAll v n p =
        Matrix.diagonal fun a => qInt v (weight n p a) := by
  induction p with
  | zero =>
    refine ⟨fun a b h => absurd (by simp [eAll]) h, fun a b h => absurd (by simp [fAll]) h, ?_⟩
    simp [eAll, fAll, weight, ← Matrix.diagonal_zero]
  | succ p ih =>
    let Y : WeightModuleB v :=
      ⟨Fin p → Fin (n + 1), weight n p, eAll v n p, fAll v n p, ih.1, ih.2.1, ih.2.2⟩
    have hE := eAll_succ_submatrix v n p
    have hF := fAll_succ_submatrix v n p
    rw [← Kinv_siteModule] at hF
    have hEx (x y) := congrFun (congrFun hE x) y
    have hFx (x y) := congrFun (congrFun hF x) y
    refine ⟨fun a b h => ?_, fun a b h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (lastFirst n p).surjective a
      obtain ⟨y, rfl⟩ := (lastFirst n p).surjective b
      rw [weight_succ v, weight_succ v]
      exact WeightModuleB.tensor_E_wt (siteModule v n) Y x y fun h0 => h ((hEx x y).trans h0)
    · obtain ⟨x, rfl⟩ := (lastFirst n p).surjective a
      obtain ⟨y, rfl⟩ := (lastFirst n p).surjective b
      rw [weight_succ v, weight_succ v]
      exact WeightModuleB.tensor_F_wt (siteModule v n) Y x y fun h0 => h ((hFx x y).trans h0)
    · refine (Matrix.reindex (lastFirst n p).symm (lastFirst n p).symm).injective ?_
      have h := WeightModuleB.tensor_comm (siteModule v n) Y
      refine Eq.trans ?_ (h.trans ?_)
      · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
          ← Matrix.submatrix_mul_equiv _ _ _ (lastFirst n p),
          ← Matrix.submatrix_mul_equiv _ _ _ (lastFirst n p), hE, hF]
        rfl
      · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_diagonal_equiv]
        exact congrArg Matrix.diagonal (funext fun x => congrArg _ (weight_succ v n p x).symm)

/-- The `p`-th tensor power of the Weyl module, with the matrices of the proofs, as an official
weight module. -/
def blockModule (p : ℕ) : WeightModuleB v where
  ι := Fin p → Fin (n + 1)
  wt := weight n p
  E := eAll v n p
  F := fAll v n p
  E_wt := (isWeightModule v n p).1
  F_wt := (isWeightModule v n p).2.1
  comm := (isWeightModule v n p).2.2

/-- The tensor power is the official one: a further site is tensored from the left. -/
theorem blockModule_succ (p : ℕ) :
    (blockModule v n (p + 1)).wt ∘ lastFirst n p =
        (QuantumSl2.tensorProduct (siteModule v n) (blockModule v n p)).wt ∧
      (blockModule v n (p + 1)).E.submatrix (lastFirst n p) (lastFirst n p) =
        (QuantumSl2.tensorProduct (siteModule v n) (blockModule v n p)).E ∧
      (blockModule v n (p + 1)).F.submatrix (lastFirst n p) (lastFirst n p) =
        (QuantumSl2.tensorProduct (siteModule v n) (blockModule v n p)).F :=
  ⟨funext (weight_succ v n p), eAll_succ_submatrix v n p,
    (fAll_succ_submatrix v n p).trans (by rw [← Kinv_siteModule]; rfl)⟩

variable {v n} in
/-- A weight module at `q` is a weight module at `q⁻¹` with the same matrices `E` and `F`: quantum
integers do not change when `q` is inverted. -/
def atInverse {q : kˣ} (X : WeightModuleB q⁻¹) : WeightModuleB q where
  ι := X.ι
  wt := X.wt
  E := X.E
  F := X.F
  E_wt := X.E_wt
  F_wt := X.F_wt
  comm := by simpa only [qInt_inv] using X.comm

/-- The coefficients of the two quasi-R-matrices, at inverse parameters. -/
theorem coeff_inv (q : kˣ) (r : ℕ) :
    coeff q⁻¹ r = QuantumSl2.qExpCoeff q r * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ r := by
  have h : (-1 : k) ^ r * (((q⁻¹ : kˣ) : k) - (q : k)) ^ r = ((q : k) - ((q⁻¹ : kˣ) : k)) ^ r := by
    rw [← mul_pow, neg_one_mul, neg_sub]
  rw [coeff, QuantumSl2.qExpCoeff_eq, qFactorial_inv, inv_inv, ← h]
  ring

/-- A labelling of `p + 1` sites as the labels of the first `p` sites and the label of the last
one. -/
def split (p : ℕ) : (Fin (p + 1) → Fin (n + 1)) ≃ (Fin p → Fin (n + 1)) × Fin (n + 1) :=
  (lastFirst n p).symm.trans (Equiv.prodComm _ _)

/-- **The quasi-R-matrix between the first `p` sites and the last one**, at the parameter `q⁻¹`, is
the official quasi-R-matrix at `q` of the tensor power and the Weyl module, with the same matrices
`E` and `F`. -/
theorem thetaLast_eq (q : kˣ) (p : ℕ) :
    thetaLast q⁻¹ n p = (QuantumSl2.quasiRMatrix (atInverse (blockModule q⁻¹ n p))
      (atInverse (siteModule q⁻¹ n))).submatrix (split n p) (split n p) := by
  set z : Matrix ((Fin p → Fin (n + 1)) × Fin (n + 1)) ((Fin p → Fin (n + 1)) × Fin (n + 1)) k :=
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (eAll q⁻¹ n p ⊗ₖ Sl2Weyl.F q⁻¹ n) with hz
  have hpow (r : ℕ) : z ^ r =
      ((q : k) - ((q⁻¹ : kˣ) : k)) ^ r • ((eAll q⁻¹ n p ^ r) ⊗ₖ (Sl2Weyl.F q⁻¹ n ^ r)) := by
    rw [hz, smul_pow, QuantumSl2.kronecker_pow]
  have h1 : z ^ (n + 1) = 0 := by
    rw [hpow, Sl2Weyl.F_pow_succ, Matrix.kronecker_zero, smul_zero]
  have h2 : z ^ Fintype.card (Fin p → Fin (n + 1)) = 0 := by
    have h : eAll q⁻¹ n p ^ Fintype.card (Fin p → Fin (n + 1)) = 0 :=
      (atInverse (blockModule q⁻¹ n p)).E_pow_eq_zero le_rfl
    rw [hpow, h, Matrix.zero_kronecker, smul_zero]
  have h3 : QuantumSl2.quasiRMatrix (atInverse (blockModule q⁻¹ n p))
      (atInverse (siteModule q⁻¹ n)) = QuantumSl2.qExp q (n + 1) z :=
    (QuantumSl2.qExp_eq_of_pow_eq_zero (le_max_left _ _) h2).symm.trans
      (QuantumSl2.qExp_eq_of_pow_eq_zero (le_max_right _ _) h1)
  refine Eq.trans (Matrix.ext fun b a => ?_) (congrArg (fun M : Matrix ((Fin p → Fin (n + 1)) ×
    Fin (n + 1)) _ k => M.submatrix (split n p) (split n p)) h3).symm
  rw [thetaLast, QuantumSl2.qExp, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hE : extend (eAll q⁻¹ n p) ^ r = extend (eAll q⁻¹ n p ^ r) :=
    (map_pow extendHom (eAll q⁻¹ n p) r).symm
  have hF : single (Fin.last p) (Sl2Weyl.F q⁻¹ n) ^ r =
      single (Fin.last p) (Sl2Weyl.F q⁻¹ n ^ r) := (map_pow (singleHom (Fin.last p)) _ r).symm
  rw [hE, hF, hpow, smul_smul, ← coeff_inv, Matrix.smul_apply, Matrix.smul_apply,
    extend_mul_single_last_apply]
  rfl

/-- **The Cartan twist between the first `p` sites and the last one**, at the parameter `s⁻²`, is
the official Cartan factor at `q = s²` of the tensor power and the Weyl module, times a power of
`s`. -/
theorem cartanLast_eq (s : kˣ) (p : ℕ) :
    cartanLast (s ^ 2)⁻¹ n p = ((s ^ (-(p * n ^ 2 : ℤ)) : kˣ) : k) •
      (QuantumSl2.cartanFactor (atInverse (blockModule (s ^ 2)⁻¹ n p))
        (atInverse (siteModule (s ^ 2)⁻¹ n))).submatrix (split n p) (split n p) := by
  have hsum (f : Fin p → ℤ) : s ^ ∑ i, f i = ∏ i, s ^ f i :=
    map_sum (zmultiplesHom (Additive kˣ) (.ofMul s)) f Finset.univ
  refine Eq.trans ?_ (congrArg _ (Matrix.submatrix_diagonal_equiv _ (split n p)).symm)
  rw [cartanLast, ← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  have hterm (x y : ℤ) : (s ^ 2)⁻¹ ^ ((n : ℤ) * (x + y) - 2 * x * y) =
      s ^ (-(n : ℤ) ^ 2 + ((n : ℤ) - 2 * x) * ((n : ℤ) - 2 * y)) := by
    rw [inv_zpow', ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  have h (x : Fin p → ℤ) (y : ℤ) : ∏ i, (s ^ 2)⁻¹ ^ ((n : ℤ) * (x i + y) - 2 * x i * y) =
      s ^ (-(p * n ^ 2 : ℤ)) * s ^ ((∑ i, ((n : ℤ) - 2 * x i)) * ((n : ℤ) - 2 * y)) := by
    rw [Finset.prod_congr rfl fun i _ => hterm (x i) y, ← hsum, Finset.sum_add_distrib, zpow_add,
      Finset.sum_mul]
    simp
  have h' := congrArg (Units.val : kˣ → k)
    (h (fun i => (a i.castSucc : ℕ)) (a (Fin.last p) : ℕ))
  rw [Units.coe_prod, Units.val_mul] at h'
  exact h'

end Published3.Links.SiteRMatrix
