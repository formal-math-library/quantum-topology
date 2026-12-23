/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.Links3.Proofs.QuantumGroup.ThetaCoefficient
import Canon.Lemmas.QuantumGroup.DCK.StringSerre
import Canon.Lemmas.QuantumGroup.RMatrix.OrthogonalExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Theta
import Canon.Published3.QuantumGroup.QuasiRMatrix

/-!
# The quasi-R-matrix along a word

For a word in the simple reflections with the root vectors `E_r` and `F_r`, the proofs use the
product, in increasing order, of the `q`-exponentials `exp (E_r ⊗ F_r)`;
`Canon.QuantumGroup.quasiRPart` is its component of a given degree.  The official quasi-R-matrix
`Published3.quasiRMatrix` is the product, in decreasing order, of the inverse `q`-exponentials of
the `F_r ⊗ E_r`.

## Main definitions and results

* `Published3.Links.QuasiRComponent.swap`: the isomorphism of the tensor squares of the two quantum
  groups that exchanges the factors.
* `Published3.Links.QuasiRComponent.sum_swap_quasiRPart_mul`: it takes the series of the components
  of the proofs to the inverse of the official series, for every reduced word.
* `Published3.Links.QuasiRComponent.eq_zero_of_not_nonneg`: in the other degrees both are zero.
-/

noncomputable section

namespace Published3.Links.QuasiRComponent

open Finset

section Series

variable {A : Type*} [Ring A]

/-- If the series with the coefficients `f r` and `g r` are inverse to each other for every `r`,
then the product of the former in increasing order is inverse to the product of the latter in
decreasing order, in each multidegree `N`. -/
private theorem sum_prod_mul_reverse_prod (t : ℕ) (f g : Fin t → ℕ → A)
    (h : ∀ r n, ∑ p ∈ antidiagonal n, f r p.1 * g r p.2 = if n = 0 then 1 else 0)
    (N : Fin t → ℕ) :
    ∑ p ∈ Fintype.piFinset fun r => antidiagonal (N r),
      (List.ofFn fun r => f r (p r).1).prod * (List.ofFn fun r => g r (p r).2).reverse.prod =
        if N = 0 then 1 else 0 := by
  induction t with
  | zero =>
    rw [if_pos (Subsingleton.elim _ _)]
    simp
  | succ t ih =>
    have e := sum_nbij' (s := Fintype.piFinset fun r => antidiagonal (N r))
      (t := antidiagonal (N 0) ×ˢ Fintype.piFinset fun r : Fin t => antidiagonal (N r.succ))
      (f := fun p => (List.ofFn fun r => f r (p r).1).prod *
        (List.ofFn fun r => g r (p r).2).reverse.prod)
      (g := fun x => f 0 x.1.1 * ((List.ofFn fun r : Fin t => f r.succ (x.2 r).1).prod *
        (List.ofFn fun r : Fin t => g r.succ (x.2 r).2).reverse.prod) * g 0 x.1.2)
      (fun p => (p 0, fun r => p r.succ)) (fun x => Fin.cons x.1 x.2)
      (fun p hp => by
        rw [Fintype.mem_piFinset] at hp
        exact mem_product.2 ⟨hp 0, Fintype.mem_piFinset.2 fun r => hp r.succ⟩)
      (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_product.1 hx
        refine Fintype.mem_piFinset.2 fun r => ?_
        refine Fin.cases ?_ (fun r => ?_) r
        · exact h1
        · exact Fintype.mem_piFinset.1 h2 r)
      (fun p _ => Fin.cons_self_tail p) (fun x _ => by simp) (fun p _ => by
        simp [List.ofFn_succ, mul_assoc])
    simp only [e, sum_product, ← sum_mul, ← mul_sum]
    rw [ih _ _ (fun r n => h r.succ n) fun r => N r.succ]
    have h0 : N = 0 ↔ N 0 = 0 ∧ (fun r : Fin t => N r.succ) = 0 := by
      simp only [funext_iff, Fin.forall_fin_succ, Pi.zero_apply]
    by_cases hN : (fun r : Fin t => N r.succ) = 0
    · rw [if_pos hN]
      simp only [mul_one, h, h0, hN, and_true]
    · rw [if_neg fun h' => hN (h0.1 h').2]
      simp only [if_neg hN, mul_zero, zero_mul, sum_const_zero]

/-- The product of two families of components, each of which is the sum of the terms of its degree,
is the sum of the products of terms. -/
private theorem sum_antidiagonal_mul {ι : Type*} {t : ℕ} {γ : Fin t → ι →₀ ℤ} (hγ : ∀ r, 0 ≤ γ r)
    {S : (ι →₀ ℤ) → Finset (Fin t → ℕ)} (hS : ∀ ν m, m ∈ S ν ↔ ∑ r, m r • γ r = ν)
    [DecidableEq ι] (F G : (Fin t → ℕ) → A) (n : ι →₀ ℕ) :
    ∑ x ∈ antidiagonal n, (∑ m ∈ S (x.1.mapRange Nat.cast Nat.cast_zero), F m) *
        ∑ m ∈ S (x.2.mapRange Nat.cast Nat.cast_zero), G m =
      ∑ N ∈ S (n.mapRange Nat.cast Nat.cast_zero),
        ∑ p ∈ Fintype.piFinset fun r => antidiagonal (N r),
          F (fun r => (p r).1) * G fun r => (p r).2 := by
  have hcast : ∀ m : Fin t → ℕ, ((∑ r, m r • γ r).mapRange Int.toNat rfl).mapRange Nat.cast
      Nat.cast_zero = ∑ r, m r • γ r := fun m => by
    ext i
    simp only [Finsupp.mapRange_apply, Int.toNat_eq_max]
    refine max_eq_left ?_
    rw [Finsupp.finsetSum_apply]
    exact sum_nonneg fun r _ => by
      rw [Finsupp.smul_apply]
      exact nsmul_nonneg (hγ r i) _
  have htoNat : ∀ a : ι →₀ ℕ, (a.mapRange Nat.cast Nat.cast_zero : ι →₀ ℤ).mapRange Int.toNat rfl =
      a := fun a => by
    ext i
    simp
  simp only [sum_mul_sum, ← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun z => ⟨fun r => z.2.1 r + z.2.2 r, fun r => (z.2.1 r, z.2.2 r)⟩)
    (fun y => ⟨((∑ r, (y.2 r).1 • γ r).mapRange Int.toNat rfl,
      (∑ r, (y.2 r).2 • γ r).mapRange Int.toNat rfl), fun r => (y.2 r).1, fun r => (y.2 r).2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, m, m'⟩ hz
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal, hS,
      Fintype.mem_piFinset] at hz ⊢
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨?_, fun _ => trivial⟩
    simp only [add_smul, sum_add_distrib, h2, h3, ← h1]
    ext i
    simp
  · rintro ⟨N, p⟩ hy
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal, hS,
      Fintype.mem_piFinset] at hy ⊢
    obtain ⟨h1, h2⟩ := hy
    refine ⟨?_, (hcast _).symm, (hcast _).symm⟩
    refine Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) Nat.cast_zero Nat.cast_injective ?_
    rw [Finsupp.mapRange_add Nat.cast_add, hcast, hcast, ← sum_add_distrib, ← h1]
    exact sum_congr rfl fun r _ => by rw [← add_smul, h2]
  · rintro ⟨x, m, m'⟩ hz
    simp only [mem_sigma, mem_product, HasAntidiagonal.mem_antidiagonal, hS] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    simp only [h2, h3, htoNat]
  · rintro ⟨N, p⟩ hy
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Fintype.mem_piFinset] at hy
    simp only [hy.2]
  · rintro ⟨x, m, m'⟩ _
    rfl

end Series

section Coefficients

open _root_.QuantumGroup (curlyQFactorial)

variable {k : Type*} [Field k]

/-- `(v - v⁻¹) (v ^ 2 - v ^ (-2)) ⋯ (v ^ n - v ^ (-n)) = (v - v⁻¹) ^ n [n]!`. -/
private theorem curlyQFactorial_eq (v : kˣ) (n : ℕ) : curlyQFactorial v n =
    ((v : k) - ((v⁻¹ : kˣ) : k)) ^ n * _root_.QuantumGroup.qFactorial v n := by
  rw [curlyQFactorial, _root_.QuantumGroup.qFactorial, pow_eq_prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [_root_.QuantumGroup.sub_inv_mul_qInt, zpow_neg]
  norm_cast

/-- The coefficients of the two `q`-exponentials are those of inverse series. -/
private theorem sum_coeff_mul_coeff (p : kˣ)
    (hp : ∀ n, _root_.QuantumGroup.qFactorial p n ≠ (0 : k)) (n : ℕ) :
    ∑ x ∈ antidiagonal n, Canon.QuantumGroup.quasiRCoefficient p x.1 *
      ((-1) ^ x.2 * ((p ^ (-(x.2.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial p x.2 *
        (_root_.QuantumGroup.qFactorial p x.2)⁻¹ * (_root_.QuantumGroup.qFactorial p x.2)⁻¹) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [curlyQFactorial, Canon.QuantumGroup.quasiRCoefficient, Canon.qFactorial_zero]
  rw [if_neg hn]
  have h := _root_.QuantumGroup.sum_neg_one_pow_qBinomial_zpow p hn (e := 1 - (n : ℤ)) (Or.inr rfl)
  rw [Finset.Nat.antidiagonal_eq_map', sum_map]
  refine (sum_congr rfl fun j hj => ?_).trans ((mul_sum _ _ (((p ^ n.choose 2 : kˣ) : k) *
    ((p : k) - ((p⁻¹ : kˣ) : k)) ^ n * (_root_.QuantumGroup.qFactorial p n)⁻¹)).symm.trans
      (by rw [h, mul_zero]))
  obtain ⟨i, rfl⟩ : ∃ i, n = i + j := ⟨n - j, by have := mem_range.1 hj; omega⟩
  have e1 := _root_.QuantumGroup.qBinomial_mul_qFactorial p (n := i + j) (k := j) (by omega)
  have hc : ∀ n : ℕ, 2 * ((n.choose 2 : ℕ) : ℤ) = n * (n - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      linear_combination ih
  have e2 : ((i.choose 2 : ℕ) : ℤ) + -((j.choose 2 : ℕ) : ℤ) =
      (((i + j).choose 2 : ℕ) : ℤ) + (j : ℤ) * (1 - ((i + j : ℕ) : ℤ)) := by
    have h1 := hc i
    have h2 := hc j
    have h3 := hc (i + j)
    push_cast at h3 ⊢
    linarith
  have e3 : ((p ^ i.choose 2 : kˣ) : k) * ((p ^ (-(j.choose 2 : ℤ)) : kˣ) : k) =
      ((p ^ (i + j).choose 2 : kˣ) : k) * ((p ^ ((j : ℤ) * (1 - ((i + j : ℕ) : ℤ))) : kˣ) : k) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add,
      e2]
  change Canon.QuantumGroup.quasiRCoefficient p (i + j - j) * ((-1) ^ j *
    ((p ^ (-(j.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial p j *
      (_root_.QuantumGroup.qFactorial p j)⁻¹ * (_root_.QuantumGroup.qFactorial p j)⁻¹) = _
  rw [Nat.add_sub_cancel] at e1 ⊢
  rw [quasiRCoefficient_eq_thetaCoeff, Crystal.thetaCoeff,
    curlyQFactorial_eq, ← e1, pow_add]
  have h1 := hp i
  have h2 := hp j
  have h3 := hp (i + j)
  have h4 : _root_.QuantumGroup.qBinomial p (i + j) j ≠ 0 := fun h0 =>
    h3 (by rw [← e1, h0, zero_mul])
  field_simp
  linear_combination ((p : k) - ((p⁻¹ : kˣ) : k)) ^ i * ((p : k) - ((p⁻¹ : kˣ) : k)) ^ j * e3

end Coefficients

section Products

variable {k U ι : Type*} [CommRing k] [Ring U] [Algebra k U]

open scoped TensorProduct

/-- A product of multiples of tensors. -/
private theorem prod_map_smul_tmul (l : List ι) (c : ι → k) (f g : ι → U) :
    (l.map fun r => c r • (f r ⊗ₜ[k] g r)).prod =
      (l.map c).prod • ((l.map f).prod ⊗ₜ[k] (l.map g).prod) := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons r l ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul]

end Products

section QuantumGroup

open _root_.QuantumGroup (CartanDatum Uq curlyQFactorial dividedPowerB)
open _root_.QuantumGroup.RootDatum (rootLattice)
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The isomorphism of the tensor squares of the two quantum groups which exchanges the two
factors. -/
def swap : Canon.QuantumGroup C.toOther.rootLattice q ⊗[k]
      Canon.QuantumGroup C.toOther.rootLattice q ≃ₐ[k]
    Uq k q (rootLattice C) ⊗[k] Uq k q (rootLattice C) :=
  (Algebra.TensorProduct.congr (Uq.otherEquiv C q).symm (Uq.otherEquiv C q).symm).trans
    (Algebra.TensorProduct.comm k _ _)

/-- The value on a tensor. -/
theorem swap_tmul (x y : Canon.QuantumGroup C.toOther.rootLattice q) :
    swap C q (x ⊗ₜ y) = (Uq.otherEquiv C q).symm y ⊗ₜ (Uq.otherEquiv C q).symm x :=
  rfl

variable [DecidableEq I]

/-- The terms of the quasi-R-matrix of the proofs as products over the positions of the word. -/
private theorem swap_quasiRMonomial (w : List I) (m : Fin w.length → ℕ) :
    swap C q (Canon.QuantumGroup.quasiRMonomial C.toOther q w m) =
      (List.ofFn fun r => Canon.QuantumGroup.quasiRCoefficient (q ^ C.d (w.get r)) (m r) •
        (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ m r).prod := by
  simp only [Algebra.TensorProduct.tmul_pow]
  rw [List.ofFn_eq_map, prod_map_smul_tmul, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    ← List.ofFn_eq_map, List.prod_ofFn, Canon.QuantumGroup.quasiRMonomial, map_smul, swap_tmul,
    map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  have hE : ∀ r, (Uq.otherEquiv C q).symm
      (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice q w r) = Uq.posRootVector k q C w r :=
    fun r => by rw [AlgEquiv.symm_apply_eq, RootVector.otherEquiv_posRootVector]
  have hF : ∀ r, (Uq.otherEquiv C q).symm
      (Canon.QuantumGroup.rootVectorF C.toOther.rootLattice q w r) = Uq.negRootVector k q C w r :=
    fun r => by rw [AlgEquiv.symm_apply_eq, RootVector.otherEquiv_negRootVector]
  simp only [Function.comp_def, map_pow, hE, hF]
  rfl

/-- The terms of the official quasi-R-matrix as products over the positions of the word. -/
private theorem smul_dividedMonomial (w : List I) (m : Fin w.length → ℕ) :
    (∏ r, (-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r)) •
      (Uq.negDividedMonomial k q C w m ⊗ₜ[k] Uq.posDividedMonomial k q C w m) =
    (List.ofFn fun r => ((-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r) *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) (m r))⁻¹ *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) (m r))⁻¹) •
      (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ m r).reverse.prod := by
  have h : ∀ r, ((-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r) *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) (m r))⁻¹ *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) (m r))⁻¹) •
      (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ m r =
    ((-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r)) •
      (dividedPowerB (q ^ C.d (w.get r)) (Uq.negRootVector k q C w r) (m r) ⊗ₜ[k]
        dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector k q C w r) (m r)) := fun r => by
    rw [dividedPowerB, dividedPowerB, Ring.inverse_eq_inv', TensorProduct.smul_tmul_smul,
      Algebra.TensorProduct.tmul_pow, smul_smul, mul_assoc]
  simp only [h]
  rw [List.ofFn_eq_map, ← List.map_reverse, prod_map_smul_tmul, List.map_reverse, List.map_reverse,
    List.map_reverse, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    (List.reverse_perm _).prod_eq, List.prod_ofFn]
  rfl

variable {q}

/-- The components of the quasi-R-matrix of the proofs, with the two tensor factors exchanged, and
those of the official one form inverse series. -/
theorem sum_swap_quasiRPart_mul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I}
    (hw : C.IsReducedWord w) (n : I →₀ ℕ) :
    ∑ x ∈ antidiagonal n,
      swap C q (Canon.QuantumGroup.quasiRPart C.toOther q w
          (x.1.mapRange Nat.cast Nat.cast_zero)) *
        quasiRMatrix k q C w (x.2.mapRange Nat.cast Nat.cast_zero) = if n = 0 then 1 else 0 := by
  have hfac : ∀ (r : Fin w.length) (j : ℕ),
      _root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) j ≠ (0 : k) := fun r j =>
    _root_.QuantumGroup.KBinomial.qFactorial_ne_zero (fun j hj h => by
      rw [← pow_mul] at h
      exact hq _ (Nat.mul_ne_zero (C.d_pos _).ne' hj) h) _
  have hmem : ∀ ν m, m ∈ Uq.pbwFiber C w ν ↔ ∑ r, m r • C.wordRoot w r = ν := fun ν m =>
    Uq.mem_pbwFiber hw
  have h1 : ∀ ν, swap C q (Canon.QuantumGroup.quasiRPart C.toOther q w ν) =
      ∑ m ∈ Uq.pbwFiber C w ν,
        swap C q (Canon.QuantumGroup.quasiRMonomial C.toOther q w m) := fun ν => by
    rw [Canon.QuantumGroup.quasiRPart, ← map_sum, ← finsum_mem_coe_finset]
    refine congrArg (fun S : Set (Fin w.length → ℕ) => swap C q (∑ᶠ m ∈ S,
      Canon.QuantumGroup.quasiRMonomial C.toOther q w m)) (Set.ext fun m => ?_)
    rw [Finset.mem_coe, hmem, Set.mem_ofPred_eq]
    refine Eq.congr_left (sum_congr rfl fun r _ => ?_)
    rw [Canon.CartanDatum.wordRoot, CartanDatum.wordRoot, CartanDatum.wordProd_toOther_apply]
  have h2 : ∀ ν, quasiRMatrix k q C w ν = ∑ m ∈ Uq.pbwFiber C w ν,
      (∏ r, (-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r)) •
      (Uq.negDividedMonomial k q C w m ⊗ₜ[k] Uq.posDividedMonomial k q C w m) := fun ν => by
    rw [quasiRMatrix, ← finsum_mem_coe_finset]
    simp only [Finset.mem_coe, hmem]
  simp only [h1, h2, swap_quasiRMonomial, smul_dividedMonomial]
  rw [sum_antidiagonal_mul (fun r => CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) hmem
    (fun m => (List.ofFn fun r => Canon.QuantumGroup.quasiRCoefficient (q ^ C.d (w.get r)) (m r) •
        (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ m r).prod)]
  rw [sum_congr rfl fun N _ => sum_prod_mul_reverse_prod _
    (fun r j => Canon.QuantumGroup.quasiRCoefficient (q ^ C.d (w.get r)) j •
      (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ j)
    (fun r j => ((-1) ^ j * (((q ^ C.d (w.get r)) ^ (-(j.choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) j *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) j)⁻¹ *
        (_root_.QuantumGroup.qFactorial (q ^ C.d (w.get r)) j)⁻¹) •
      (Uq.negRootVector k q C w r ⊗ₜ[k] Uq.posRootVector k q C w r) ^ j) (fun r j => ?_) N]
  · rw [sum_ite_eq' _ (0 : Fin w.length → ℕ)]
    refine if_congr ?_ rfl rfl
    rw [hmem]
    simp only [Pi.zero_apply, zero_smul, sum_const_zero]
    exact eq_comm.trans (Finsupp.mapRange_eq_zero Nat.cast_injective _)
  · simp only [smul_mul_smul_comm, ← pow_add]
    rw [sum_congr rfl fun x hx => by rw [HasAntidiagonal.mem_antidiagonal.1 hx], ← sum_smul,
      sum_coeff_mul_coeff _ (hfac r)]
    split_ifs with hj
    · rw [hj, pow_zero, one_smul]
    · rw [zero_smul]

/-- In a degree with a negative coordinate both components are zero. -/
theorem eq_zero_of_not_nonneg (q : kˣ) {w : List I} (hw : C.IsReducedWord w) {ν : I →₀ ℤ}
    (hν : ¬ 0 ≤ ν) :
    Canon.QuantumGroup.quasiRPart C.toOther q w ν = 0 ∧ quasiRMatrix k q C w ν = 0 := by
  have h : ∀ m : Fin w.length → ℕ, ∑ r, m r • C.wordRoot w r ≠ ν := fun m hm => hν (hm ▸
    sum_nonneg fun r _ => nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) _)
  refine ⟨finsum_mem_eq_zero_of_forall_eq_zero fun m hm => absurd ?_ (h m),
    finsum_eq_zero_of_forall_eq_zero fun m => ?_⟩
  · refine Eq.trans (sum_congr rfl fun r _ => ?_) hm
    rw [Canon.CartanDatum.wordRoot, CartanDatum.wordRoot, CartanDatum.wordProd_toOther_apply]
  · rw [finsum_eq_if, if_neg (h m)]

end QuantumGroup

end Published3.Links.QuasiRComponent

end
