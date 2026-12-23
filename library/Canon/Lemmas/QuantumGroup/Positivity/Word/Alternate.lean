/-
Alternating sums over the permutations of the levels.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SymmetricFree
import Canon.Lemmas.QuantumGroup.Positivity.Word.Degree

/-!
# Alternating sums over the levels

The alternating sum of a polynomial over the permutations of the levels is the product of the
differences between the levels times a symmetric polynomial.  As a pairing of the polynomials
over the symmetric ones it is perfect: the product of the differences between the first and the
second coordinates reproduces every polynomial, so every homogeneous basis has a dual one.

## Main definitions and results

* `QuantumGroup.PositivityRoute.levelVandermonde`, `QuantumGroup.PositivityRoute.alternate`
* `QuantumGroup.PositivityRoute.exists_alternate_eq`
* `QuantumGroup.PositivityRoute.exists_dual_family`
-/

open Finset MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {ν : I → ℕ}

variable (ν) in
/-- The product of the differences between the levels of each vertex. -/
noncomputable def levelVandermonde : Pol ν :=
  ∏ v : Var ν, ∏ s ∈ Ioi v.2, (X v - X ⟨v.1, s⟩)

variable (ν) in
/-- The alternating sum over the permutations of the levels. -/
noncomputable def alternate : Pol ν →ₗ[ℝ] Pol ν :=
  ∑ σ : ∀ i, Equiv.Perm (Fin (ν i)), ((levelSign σ : ℤ) : ℝ) •
    (rename (levelPerm ν σ)).toLinearMap

omit [LinearOrder I] in
theorem levelVandermonde_ne_zero : levelVandermonde ν ≠ 0 :=
  prod_ne_zero_iff.2 fun v _ => prod_ne_zero_iff.2 fun s hs => sub_ne_zero.2 fun h => by
    have := X_injective h
    exact (mem_Ioi.1 hs).ne (eq_of_heq (Sigma.mk.inj_iff.1 this).2)

theorem alternate_apply (q : Pol ν) :
    alternate ν q = ∑ σ : ∀ i, Equiv.Perm (Fin (ν i)),
      (C ((levelSign σ : ℤ) : ℝ) : Pol ν) * rename (levelPerm ν σ) q := by
  simp [alternate, LinearMap.sum_apply, smul_eq_C_mul]

omit [LinearOrder I] in
/-- The product of the differences changes by the sign. -/
theorem rename_levelVandermonde (σ : ∀ i, Equiv.Perm (Fin (ν i))) :
    rename (levelPerm ν σ) (levelVandermonde ν) =
      C ((levelSign σ : ℤ) : ℝ) * levelVandermonde ν := by
  rw [levelVandermonde, map_prod, levelSign, Units.coe_prod, Int.cast_prod, map_prod,
    Fintype.prod_sigma, Fintype.prod_sigma, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := (σ i).prod_Ioi_comp_eq_sign_mul_prod
    (f := fun r s : Fin (ν i) => (X (⟨i, r⟩ : Var ν) : Pol ν) - X (⟨i, s⟩ : Var ν))
    (fun r s => by ring)
  refine Eq.trans (Eq.trans ?_ h) (by rw [map_intCast])
  refine prod_congr rfl fun r _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [map_sub, rename_X, rename_X]
  rfl

/-- The alternating sum is linear over the symmetric polynomials. -/
theorem alternate_mul {s : Pol ν} (hs : s ∈ symmetricPart ν) (q : Pol ν) :
    alternate ν (s * q) = s * alternate ν q := by
  rw [alternate_apply, alternate_apply, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, show rename (levelPerm ν σ) s = s from hs σ, mul_left_comm]

theorem rename_alternate (τ : ∀ i, Equiv.Perm (Fin (ν i))) (q : Pol ν) :
    rename (levelPerm ν τ) (alternate ν q) = C ((levelSign τ : ℤ) : ℝ) * alternate ν q := by
  rw [alternate_apply, map_sum, mul_sum]
  refine sum_equiv (Equiv.mulLeft τ) (by simp) fun σ _ => ?_
  rw [map_mul, rename_C, rename_rename, Equiv.coe_mulLeft, levelSign_mul, ← mul_assoc, ← map_mul]
  congr 1
  rw [Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The alternating sum is the product of the differences times a symmetric polynomial. -/
theorem exists_alternate_eq (q : Pol ν) :
    ∃ t ∈ symmetricPart ν, alternate ν q = levelVandermonde ν * t := by
  let N := ∑ i, ν i
  let R := MvPolynomial (I × Fin N) ℝ
  let u : I × Fin N → FractionRing R := fun x => algebraMap R _ (X x)
  let z : Var ν → Fin N := fun v => Fin.castLE (single_le_sum (by simp) (mem_univ v.1)) v.2
  have hz : IsDistinct z := fun i r s h => Fin.castLE_injective _ h
  have hu : Function.Injective u := fun x y h =>
    X_injective (IsFractionRing.injective R _ h)
  let g : Var ν → I × Fin N := fun v => (v.1, z v)
  have hg : Function.Injective g := fun v w h => by
    obtain ⟨i, r⟩ := v
    obtain ⟨j, s⟩ := w
    obtain rfl : i = j := (Prod.ext_iff.1 h).1
    exact congrArg _ (hz i (Prod.ext_iff.1 h).2)
  have heval : ∀ p : Pol ν, evalVar u z p = algebraMap R _ (rename g p) := by
    intro p
    have : evalVar u z = (IsScalarTower.toAlgHom ℝ R (FractionRing R)).comp (rename g) :=
      algHom_ext fun v => by simp [evalVar, g, u, R]
    exact AlgHom.congr_fun this p
  obtain ⟨q', hq'⟩ := (isFlagOperator_stepList hu (cascadeExchanges ν)).exists_polynomial q
  have h := (stepList_cascadeExchanges u hu (fun y => evalVar u y q) hz).symm.trans (hq' z hz)
  have hterm : ∀ σ : ∀ i, Equiv.Perm (Fin (ν i)), evalVar u (z ∘ levelPerm ν σ) q =
      evalVar u z (rename (levelPerm ν σ) q) := fun σ => by rw [evalVar_rename]; rfl
  have hdelta : Stage.levelDelta u z = evalVar u z (levelVandermonde ν) := by
    simp [Stage.levelDelta, levelVandermonde, evalVar]
  have hsum : ∑ σ, ((levelSign σ : ℤ) : FractionRing R) * evalVar u (z ∘ levelPerm ν σ) q =
      evalVar u z (alternate ν q) := by
    simp [alternate_apply, hterm]
  rw [hsum, hdelta, div_eq_iff fun h0 => levelVandermonde_ne_zero
    (rename_injective g hg (IsFractionRing.injective R (FractionRing R)
      (by rw [← heval, h0, map_zero, map_zero])))] at h
  have h' : C ((cascadeSign ν : ℤ) : ℝ) * alternate ν q = q' * levelVandermonde ν := by
    apply rename_injective g hg
    apply IsFractionRing.injective R (FractionRing R)
    simp only [← heval, map_mul]
    rw [← h]
    simp [evalVar]
  refine ⟨C ((cascadeSign ν : ℤ) : ℝ) * q', fun σ => ?_, ?_⟩
  · refine mul_left_cancel₀ (mul_ne_zero ?_ levelVandermonde_ne_zero :
      (C ((levelSign σ : ℤ) : ℝ) : Pol ν) * levelVandermonde ν ≠ 0) ?_
    · simp
    have heq : alternate ν q = levelVandermonde ν * (C ((cascadeSign ν : ℤ) : ℝ) * q') := by
      rw [mul_left_comm, mul_comm _ q', ← h', ← mul_assoc, ← map_mul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self]
      simp
    change _ * rename (levelPerm ν σ) _ = _
    rw [← rename_levelVandermonde, ← map_mul, ← heq, rename_alternate, rename_levelVandermonde,
      heq]
    ring
  · rw [mul_left_comm, mul_comm _ q', ← h', ← mul_assoc, ← map_mul, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simp

omit [Fintype I] [LinearOrder I] in
/-- Different families of permutations differ at a pair of levels in order. -/
theorem exists_lt_perm_eq {σ : ∀ i, Equiv.Perm (Fin (ν i))} (hσ : σ ≠ 1) :
    ∃ i, ∃ r s : Fin (ν i), r < s ∧ σ i s = r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hσ
  refine ⟨i, ?_⟩
  by_contra hcon
  push Not at hcon
  have hle : ∀ s, s ≤ σ i s := fun s => not_lt.1 fun h => hcon _ s h rfl
  refine hi (Equiv.ext fun s => ?_)
  exact (Fin.ext ((sum_eq_sum_iff_of_le fun s _ => Fin.le_def.1 (hle s)).1
    (Equiv.sum_comp (σ i) fun s => (s : ℕ)).symm s (mem_univ s))).symm

theorem antisymmetrise_rename_mul (a : Pol ν) (f : MvPolynomial (Var ν ⊕ Var ν) ℝ) :
    antisymmetrise ν (rename Sum.inl a * f) = a * antisymmetrise ν f := by
  simp only [antisymmetrise, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_mul, rename_rename, mul_sum, mul_smul_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [show Sum.elim id ⇑(levelPerm ν σ) ∘ Sum.inl = id from rfl, rename_id_apply]

theorem antisymmetrise_rename_inr (v : Pol ν) :
    antisymmetrise ν (rename Sum.inr v) = alternate ν v := by
  simp only [antisymmetrise, alternate, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, rename_rename]
  rfl

variable (ν) in
/-- The product of the differences between a first and a higher second coordinate. -/
noncomputable def mixedVandermonde : MvPolynomial (Var ν ⊕ Var ν) ℝ :=
  ∏ v : Var ν, ∏ s ∈ Ioi v.2, (X (Sum.inl v) - X (Sum.inr ⟨v.1, s⟩))

/-- The product of the mixed differences reproduces every polynomial. -/
theorem antisymmetrise_mixedVandermonde_mul (v : Pol ν) :
    antisymmetrise ν (mixedVandermonde ν * rename Sum.inr v) = levelVandermonde ν * v := by
  simp only [antisymmetrise, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  rw [Fintype.sum_eq_single 1 fun σ hσ => ?_]
  · simp [levelSign, mixedVandermonde, levelVandermonde, rename_rename, levelPerm]
  · obtain ⟨i, r, s, hrs, he⟩ := exists_lt_perm_eq hσ
    rw [map_mul, mixedVandermonde, map_prod, prod_eq_zero (mem_univ (⟨i, r⟩ : Var ν)), zero_mul,
      smul_zero]
    rw [map_prod]
    refine prod_eq_zero (mem_Ioi.2 hrs) ?_
    simp [levelPerm, he]

/-- A basis over the symmetric polynomials has a dual family for the alternating sum. -/
theorem exists_dual_family {ι : Type} [Fintype ι] [DecidableEq ι] {U : ι → Pol ν}
    {c : ι → Module.End ℝ (Pol ν)} (h₂ : ∀ i j, c i (U j) = if i = j then 1 else 0)
    (h₃ : ∀ j f, c j f ∈ symmetricPart ν)
    (h₄ : ∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f) :
    ∃ V : ι → Pol ν,
      ∀ j k, alternate ν (U j * V k) = if j = k then levelVandermonde ν else 0 := by
  classical
  let E := sumAlgEquiv ℝ (Var ν) (Var ν) (mixedVandermonde ν)
  have hrep : ∀ v : Pol ν, levelVandermonde ν * v =
      ∑ d ∈ E.support, monomial d 1 * alternate ν (E.coeff d * v) := by
    intro v
    have hE : mixedVandermonde ν =
        ∑ d ∈ E.support, rename Sum.inl (monomial d (1 : ℝ)) * rename Sum.inr (E.coeff d) := by
      apply (sumAlgEquiv ℝ (Var ν) (Var ν)).injective
      rw [map_sum]
      change E = _
      conv_lhs => rw [E.as_sum]
      refine sum_congr rfl fun d _ => ?_
      have h1 : ∀ p : Pol ν, sumAlgEquiv ℝ (Var ν) (Var ν) (rename Sum.inl p) =
          MvPolynomial.map C p := fun p => by
        induction p using MvPolynomial.induction_on with
        | C r => simp
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f x hf => simp [map_mul, hf]
      have h2 : ∀ p : Pol ν, sumAlgEquiv ℝ (Var ν) (Var ν) (rename Sum.inr p) = C p := fun p => by
        induction p using MvPolynomial.induction_on with
        | C r => simp
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f x hf => simp [map_mul, hf]
      rw [map_mul, h1, h2, map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
    rw [← antisymmetrise_mixedVandermonde_mul, hE, sum_mul, map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_assoc, antisymmetrise_rename_mul, ← map_mul, antisymmetrise_rename_inr]
  refine ⟨fun k => ∑ d ∈ E.support, c k (monomial d 1) * E.coeff d, fun j k => ?_⟩
  have hsym : ∀ q, levelVandermonde ν * alternate ν q ∈ symmetricPart ν := fun q σ => by
    change rename (levelPerm ν σ) _ = _
    rw [map_mul, rename_levelVandermonde, rename_alternate, mul_mul_mul_comm, ← map_mul,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hsq : levelVandermonde ν * levelVandermonde ν ∈ symmetricPart ν := fun σ => by
    change rename (levelPerm ν σ) _ = _
    rw [map_mul, rename_levelVandermonde, mul_mul_mul_comm, ← map_mul,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have h := congrArg (fun t => c k (levelVandermonde ν * t)) (hrep (U j))
  simp only [← mul_assoc, h₄ k _ hsq, h₂, mul_sum, map_sum] at h
  have h' : levelVandermonde ν * alternate ν (U j * ∑ d ∈ E.support, c k (monomial d 1) * E.coeff d)
      = levelVandermonde ν * (levelVandermonde ν * if k = j then 1 else 0) := by
    rw [← mul_assoc, h, mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_left_comm (U j), alternate_mul (h₃ k _), mul_comm (U j)]
    rw [mul_right_comm (levelVandermonde ν) (monomial d (1 : ℝ)), h₄ k _ (hsym _)]
    ring
  rw [mul_left_cancel₀ levelVandermonde_ne_zero h']
  simp [eq_comm]

end QuantumGroup.PositivityRoute
