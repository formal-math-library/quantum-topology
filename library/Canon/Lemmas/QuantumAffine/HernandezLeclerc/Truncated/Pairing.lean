/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.PairingValue
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Span
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Raising currents on words of lowering currents

On the words of nonnegative lowering modes on a highest vector the Cartan series multiply the
polynomial of exponents by an explicit series, and a raising current removes one of the variables.
So a word of raising currents takes such a word to the multiple of the highest vector given by
`pairingValue`.

## Main definitions

* `QuantumAffine.LoopAction.wordVector`: the combination of lowering words of a polynomial.

## Main statements

* `QuantumAffine.LoopAction.cartan_wordVector`.
* `QuantumAffine.LoopAction.foldl_raising_wordVector`.
-/

open Module
open scoped Polynomial

namespace QuantumAffine

variable {K I σ : Type*} [Field K] [DecidableEq σ]

/-- Setting the variable `a` to one. -/
noncomputable def forgetVariable (a : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval (Function.update MvPolynomial.X a 1)

/-- A variable other than the forgotten one stays. -/
theorem forgetVariable_X_of_ne {a b : σ} (h : b ≠ a) :
    forgetVariable (K := K) a (MvPolynomial.X b) = MvPolynomial.X b := by
  simp [forgetVariable, h]

/-- Forgetting a variable on a monomial. -/
theorem forgetVariable_monomial (a : σ) (e : σ →₀ ℕ) :
    forgetVariable (K := K) a (MvPolynomial.monomial e 1) =
      MvPolynomial.monomial (e.erase a) 1 := by
  rw [forgetVariable, MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.monomial_eq,
    MvPolynomial.C_1, one_mul, Finsupp.prod, Finsupp.prod, Finsupp.support_erase]
  by_cases ha : a ∈ e.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self, one_pow, one_mul]
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb),
      Finsupp.erase_ne (Finset.ne_of_mem_erase hb)]
  · rw [Finset.erase_eq_of_notMem ha]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [Function.update_of_ne hba, Finsupp.erase_ne hba]

variable (node : σ → I) (t : I → I → K)

/-- Forgetting a variable outside a list fixes the series of the list. -/
theorem map_forgetVariable_wordSeries (ψ : I → PowerSeries K) (j : I) {a : σ} {l : List σ}
    (ha : a ∉ l) : PowerSeries.map (forgetVariable (K := K) a : MvPolynomial σ K →+* MvPolynomial σ K)
      (wordSeries node t ψ j l) = wordSeries node t ψ j l := by
  rw [wordSeries, map_mul, map_list_prod, List.map_map]
  congr 1
  · refine PowerSeries.ext fun n => ?_
    simp [forgetVariable]
  · refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
    rw [Function.comp_apply, map_currentFactor, forgetVariable_X_of_ne fun h : b = a => ha (h ▸ hb)]

omit [DecidableEq σ] in
/-- The constant coefficient of the series of a list. -/
theorem coeff_zero_wordSeries (ψ : I → PowerSeries K) (j : I) (l : List σ) :
    PowerSeries.coeff 0 (wordSeries node t ψ j l) =
      MvPolynomial.C (PowerSeries.coeff 0 (ψ j) * (l.map fun b => t j (node b)).prod) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wordSeries, map_mul, map_list_prod,
    List.map_map, map_mul MvPolynomial.C, map_list_prod, List.map_map]
  congr 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

omit [DecidableEq σ] in
/-- The recursion of the coefficients of the series of a longer list. -/
theorem coeff_succ_wordSeries_cons (ψ : I → PowerSeries K) (j : I) (a : σ) (l : List σ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (wordSeries node t ψ j (a :: l)) =
      t j (node a) • (MvPolynomial.X a * PowerSeries.coeff m (wordSeries node t ψ j (a :: l))) +
        t j (node a) • PowerSeries.coeff (m + 1) (wordSeries node t ψ j l) -
        MvPolynomial.X a * PowerSeries.coeff m (wordSeries node t ψ j l) := by
  have h := congrArg (PowerSeries.coeff (m + 1) <| wordSeries node t ψ j l * ·)
    (currentFactor_mul (t j (node a)) (MvPolynomial.X a : MvPolynomial σ K))
  simp only [← mul_assoc] at h
  rw [show wordSeries node t ψ j l * currentFactor (t j (node a)) (MvPolynomial.X a) =
      wordSeries node t ψ j (a :: l) by
    simp only [wordSeries, List.map_cons, List.prod_cons]; ring] at h
  simp only [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_C, MvPolynomial.algebraMap_eq] at h
  simp only [MvPolynomial.smul_eq_C_mul]
  linear_combination h

variable (ψ : I → PowerSeries K) (ψ' : I → K)

/-- Removing a variable commutes with forgetting another one outside the later variables. -/
theorem removeVariable_forgetVariable {j : I} {after : List σ} {a b : σ} (ha : a ∉ after)
    (hab : b ≠ a) (P : K[X]) (p : MvPolynomial σ K) :
    removeVariable node t ψ ψ' j after b P (forgetVariable a p) =
      forgetVariable a (removeVariable node t ψ ψ' j after b P p) := by
  have hsplit : splitVariable b (forgetVariable a p) =
      (splitVariable b p).map
        (forgetVariable (K := K) a : MvPolynomial σ K →+* MvPolynomial σ K) := by
    refine AlgHom.congr_fun (φ₁ := (splitVariable b).comp (forgetVariable a))
      (φ₂ := (Polynomial.mapAlgHom (forgetVariable a)).comp (splitVariable b))
      (MvPolynomial.algHom_ext fun c => ?_) p
    rcases eq_or_ne c a with rfl | hc
    · simp [forgetVariable, splitVariable, Polynomial.mapAlgHom, Ne.symm hab]
    · rcases eq_or_ne c b with rfl | hcb
      · simp [forgetVariable, splitVariable, Polynomial.mapAlgHom, hab]
      · simp [forgetVariable, splitVariable, Polynomial.mapAlgHom, hc, hcb]
  simp only [removeVariable, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply]
  have hC : wordZeroMode node t ψ' j after =
      (forgetVariable (K := K) a : MvPolynomial σ K →+* MvPolynomial σ K)
        (wordZeroMode node t ψ' j after) := by
    simp [wordZeroMode, forgetVariable]
  have hP : Polynomial.map MvPolynomial.C P = (Polynomial.map MvPolynomial.C P).map
      (forgetVariable (K := K) a : MvPolynomial σ K →+* MvPolynomial σ K) := by
    rw [Polynomial.map_map]
    refine congrArg (Polynomial.map · P) (RingHom.ext fun r => ?_)
    simp [forgetVariable]
  conv_lhs => rw [hsplit, hP, ← Polynomial.map_mul, hC,
    ← map_forgetVariable_wordSeries node t ψ j ha, ← map_modeFunctional]
  rfl

/-- Removing a variable is linear over the other variables. -/
theorem removeVariable_X_pow_mul {j : I} {after : List σ} {a b : σ} (hab : a ≠ b) (P : K[X])
    (n : ℕ) (p : MvPolynomial σ K) :
    removeVariable node t ψ ψ' j after b P (MvPolynomial.X a ^ n * p) =
      MvPolynomial.X a ^ n * removeVariable node t ψ ψ' j after b P p := by
  simp only [removeVariable, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_mul, map_pow]
  rw [show splitVariable (K := K) b (MvPolynomial.X a) = Polynomial.C (MvPolynomial.X a) by
    simp [splitVariable, hab], ← map_pow, mul_left_comm, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul]

section Sum

variable [DecidableEq I] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A map applied to a sum over removed variables. -/
theorem map_removeSum {j : I} {P : K[X]} {δ : K} {g : List σ → MvPolynomial σ K →ₗ[K] M}
    {g' : List σ → MvPolynomial σ K →ₗ[K] N} (f : M →ₗ[K] N) (p : MvPolynomial σ K) :
    ∀ before after : List σ,
    (∀ l, l.Sublist (before ++ after) → l.length + 1 = (before ++ after).length →
      ∀ r, f (g l r) = g' l r) →
      f (removeSum node t ψ ψ' j P δ g before after p) =
        removeSum node t ψ ψ' j P δ g' before after p
  | _, [], _ => map_zero f
  | before, a :: after, h => by
    rw [removeSum, removeSum, LinearMap.add_apply, LinearMap.add_apply, map_add,
      map_removeSum f p (before ++ [a]) after (by simpa using h)]
    congr 1
    split_ifs
    · simp [h (before ++ after) (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _))
        (by simp [Nat.add_assoc])]
    · simp

end Sum

namespace LoopAction

variable {V : Type*} [AddCommGroup V] [Module K V] {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}
  (A : LoopAction C d q V)

variable (C d q) in
/-- The degree of the exchange of the series of node `j` with a lowering current at node `i`. -/
def exchangeDegree (j i : I) : K :=
  ((q ^ (-((d j : ℤ) * C j i)) : Kˣ) : K)

/-- The combination, with the coefficients of a polynomial, of the words of lowering modes at the
nodes of a list with exponents as modes, on `v`. -/
noncomputable def wordVector (v : V) (l : List σ) : MvPolynomial σ K →ₗ[K] V :=
  (MvPolynomial.basisMonomials σ K).constr K fun e =>
    (l.map fun a => A.xMinus (node a) (e a)).prod v

omit [DecidableEq σ] in
/-- The value on a monomial. -/
theorem wordVector_monomial (v : V) (l : List σ) (e : σ →₀ ℕ) :
    A.wordVector node v l (MvPolynomial.monomial e 1) =
      (l.map fun a => A.xMinus (node a) (e a)).prod v := by
  rw [← show MvPolynomial.basisMonomials σ K e = MvPolynomial.monomial e 1 from
    congrFun (MvPolynomial.coe_basisMonomials σ K) e, wordVector, Basis.constr_basis]

omit [DecidableEq σ] in
/-- The empty word. -/
theorem wordVector_nil (v : V) (p : MvPolynomial σ K) :
    A.wordVector node v [] p = MvPolynomial.aeval (fun _ => (1 : K)) p • v := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [show MvPolynomial.monomial e r = r • MvPolynomial.monomial e 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul,
      wordVector_monomial, MvPolynomial.aeval_monomial, smul_assoc]
    simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_smul]

/-- A word does not depend on a variable which is not in its list. -/
theorem wordVector_forgetVariable (v : V) {a : σ} {l : List σ} (ha : a ∉ l)
    (p : MvPolynomial σ K) :
    A.wordVector node v l (forgetVariable a p) = A.wordVector node v l p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [show MvPolynomial.monomial e r = r • MvPolynomial.monomial e 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
      forgetVariable_monomial, wordVector_monomial, wordVector_monomial]
    refine congrArg (r • ·) (congrArg (fun L : List (End K V) => L.prod v)
      (List.map_congr_left fun b hb => ?_))
    rw [Finsupp.erase_ne (fun h : b = a => ha (h ▸ hb))]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The first letter of a word. -/
theorem wordVector_cons (v : V) {a : σ} {l : List σ} (ha : a ∉ l) (n : ℕ)
    (p : MvPolynomial σ K) :
    A.wordVector node v (a :: l) (MvPolynomial.X a ^ n * forgetVariable a p) =
      A.xMinus (node a) n (A.wordVector node v l p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [show MvPolynomial.monomial e r = r • MvPolynomial.monomial e 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm,
      map_smul, map_smul, map_smul, forgetVariable_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, wordVector_monomial, wordVector_monomial, List.map_cons,
      List.prod_cons, Module.End.mul_apply]
    congr 2
    · simp
    · refine congrArg (fun L : List (End K V) => L.prod v) (List.map_congr_left fun b hb => ?_)
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [Finsupp.single_eq_of_ne hba, Finsupp.erase_ne hba]
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, map_add]

/-- Words split off their first letter. -/
theorem eq_of_forall_wordVector_cons {N : Type*} [AddCommGroup N] [Module K N] {a : σ}
    {f g : MvPolynomial σ K →ₗ[K] N}
    (h : ∀ (n : ℕ) p, f (MvPolynomial.X a ^ n * forgetVariable a p) =
      g (MvPolynomial.X a ^ n * forgetVariable a p)) : f = g := by
  refine (MvPolynomial.basisMonomials σ K).ext fun e => ?_
  rw [MvPolynomial.coe_basisMonomials]
  have he : MvPolynomial.monomial e (1 : K) =
      MvPolynomial.X a ^ e a * forgetVariable a (MvPolynomial.monomial e 1) := by
    rw [forgetVariable_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      one_mul, Finsupp.single_add_erase]
  show f (MvPolynomial.monomial e 1) = g (MvPolynomial.monomial e 1)
  rw [he]
  exact h _ _

variable {v : V} {w : CartanIndex I → K} (hv : ∀ x, A.cartan x v = w x • v)
include hv

/-- **The Cartan series on a word**: it multiplies the polynomial by the series of the list. -/
theorem cartan_wordVector (j : I) {l : List σ} (hl : l.Nodup) (m : ℕ) :
    A.cartan (.inl (j, m)) ∘ₗ A.wordVector node v l =
      A.wordVector node v l ∘ₗ LinearMap.mulRight K (PowerSeries.coeff m
        (wordSeries node (exchangeDegree C d q)
          (fun i => PowerSeries.mk fun n => w (.inl (i, n))) j l)) := by
  induction l generalizing m with
  | nil =>
    refine LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, wordVector_nil, map_smul, hv,
      map_mul, smul_smul]
    congr 1
    simp [wordSeries, PowerSeries.coeff_map]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    set t := exchangeDegree C d q j (node a) with ht
    set s := fun k => PowerSeries.coeff k (wordSeries node (exchangeDegree C d q)
      (fun i => PowerSeries.mk fun n => w (.inl (i, n))) j l) with hs
    have hfix : ∀ k, forgetVariable a (s k) = s k := fun k => by
      have := congrArg (PowerSeries.coeff k) (map_forgetVariable_wordSeries (K := K) node
        (exchangeDegree C d q) (fun i => PowerSeries.mk fun n => w (.inl (i, n))) j ha)
      rwa [PowerSeries.coeff_map] at this
    -- a mode of the current, then the series
    have hx : ∀ (n k : ℕ) p, A.xMinus (node a) n (A.cartan (.inl (j, k))
        (A.wordVector node v l p)) =
        A.wordVector node v (a :: l) (MvPolynomial.X a ^ n * forgetVariable a p * s k) := by
      intro n k p
      rw [← LinearMap.comp_apply (A.cartan _), ih hl, LinearMap.comp_apply,
        LinearMap.mulRight_apply, ← A.wordVector_cons node v ha, map_mul (forgetVariable a), hfix,
        mul_assoc]
    induction m with
    | zero =>
      refine eq_of_forall_wordVector_cons (a := a) fun n p => ?_
      rw [LinearMap.comp_apply, A.wordVector_cons node v ha, LinearMap.comp_apply,
        LinearMap.mulRight_apply, ← Module.End.mul_apply, (A.lowering_exchange (node a)).zero j n,
        LinearMap.smul_apply, Module.End.mul_apply, hx, ← map_smul]
      congr 1
      simp only [hs, coeff_zero_wordSeries, List.map_cons, List.prod_cons,
        MvPolynomial.smul_eq_C_mul, map_mul]
      rw [show exchangeDegree C d q j (node a) = t from rfl]
      simp only [ht, exchangeDegree]
      ring
    | succ m ihm =>
      refine eq_of_forall_wordVector_cons (a := a) fun n p => ?_
      have h := LinearMap.congr_fun ((A.lowering_exchange (node a)).plus j m n)
        (A.wordVector node v l p)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
      rw [LinearMap.comp_apply, A.wordVector_cons node v ha, LinearMap.comp_apply,
        LinearMap.mulRight_apply, sub_eq_iff_eq_add.mp h, ← Nat.cast_succ, hx, hx,
        ← A.wordVector_cons node v ha, ← LinearMap.comp_apply (A.cartan _), ihm,
        LinearMap.comp_apply, LinearMap.mulRight_apply, ← map_smul, ← map_smul, ← map_sub,
        ← map_add]
      congr 1
      simp only [hs, coeff_succ_wordSeries_cons, MvPolynomial.smul_eq_C_mul, pow_succ]
      rw [show ((q ^ (-((d j : ℤ) * C j (node a))) : Kˣ) : K) =
        exchangeDegree C d q j (node a) from rfl]
      ring

variable (hne : v ≠ 0)
include hne

/-- The zero mode of the series at zero on a word. -/
theorem cartan_inr_wordVector (j : I) {l : List σ} (hl : l.Nodup) (p : MvPolynomial σ K) :
    A.cartan (.inr (j, 0)) (A.wordVector node v l p) = A.wordVector node v l
      (p * wordZeroMode node (exchangeDegree C d q) (fun i => w (.inr (i, 0))) j l) := by
  have hw : w (.inl (j, 0)) * w (.inr (j, 0)) = 1 := by
    refine smul_left_injective K hne ?_
    show (w (.inl (j, 0)) * w (.inr (j, 0))) • v = (1 : K) • v
    rw [one_smul, ← smul_smul, smul_comm, ← hv, ← map_smul, ← hv, ← Module.End.mul_apply,
      A.cartan_zero_mul, Module.End.one_apply]
  set z := wordZeroMode node (exchangeDegree C d q) (fun i => w (.inr (i, 0))) j l
  have h := LinearMap.congr_fun (A.cartan_wordVector node hv j hl 0) (p * z)
  have hinv : PowerSeries.coeff 0 (wordSeries node (exchangeDegree C d q)
      (fun i => PowerSeries.mk fun n => w (.inl (i, n))) j l) * z = 1 := by
    have ht : (l.map fun b => exchangeDegree C d q j (node b)).prod *
        (l.map fun b => (exchangeDegree C d q j (node b))⁻¹).prod = 1 := by
      rw [← List.prod_map_mul]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact mul_inv_cancel₀ (Units.ne_zero _)
    simp only [z, wordZeroMode, coeff_zero_wordSeries, PowerSeries.coeff_mk, ← map_mul]
    rw [mul_mul_mul_comm, hw, ht, one_mul, MvPolynomial.C_1]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, mul_comm z,
    hinv, mul_one] at h
  rw [← h, ← Module.End.mul_apply, ← (A.cartan_comm _ _).eq, A.cartan_zero_mul,
    Module.End.one_apply]

/-- The modes of `φ⁺ - φ⁻` on a word. -/
theorem cartanDifference_wordVector (j : I) {l : List σ} (hl : l.Nodup) (n : ℕ)
    (p : MvPolynomial σ K) :
    cartanDifference A.cartan j n (A.wordVector node v l p) = A.wordVector node v l
      (p * (PowerSeries.coeff n (wordSeries node (exchangeDegree C d q)
        (fun i => PowerSeries.mk fun k => w (.inl (i, k))) j l) -
          if n = 0 then wordZeroMode node (exchangeDegree C d q) (fun i => w (.inr (i, 0))) j l
          else 0)) := by
  rw [cartanDifference, if_pos (Int.natCast_nonneg n), Int.toNat_natCast, LinearMap.sub_apply,
    mul_sub, map_sub, ← LinearMap.comp_apply (A.cartan _), A.cartan_wordVector node hv j hl]
  congr 1
  rcases n with - | n
  · rw [if_pos (by simp), if_pos rfl]
    simpa using A.cartan_inr_wordVector node hv hne j hl p
  · rw [if_neg (show ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 by omega), if_neg n.succ_ne_zero, mul_zero, map_zero,
      LinearMap.zero_apply]

variable [DecidableEq I] (hplus : ∀ i n, A.xPlus i n v = 0) (hfull : A.IsFull)
  (hdq : ∀ i, (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0)
  (hown : ∀ i, ownDegree C d q⁻¹ i * ownDegree C d q⁻¹ i ≠ 1)
include hplus hfull hdq hown

/-- **A raising current removes a variable.** -/
theorem raising_wordVector (j : I) (P : K[X]) {l : List σ} (hl : l.Nodup) :
    A.swap.current j P ∘ₗ A.wordVector node v l =
      removeSum node (exchangeDegree C d q) (fun i => PowerSeries.mk fun k => w (.inl (i, k)))
        (fun i => w (.inr (i, 0))) j P ((q : K) ^ d j - ((q : K) ^ d j)⁻¹)⁻¹
        (A.wordVector node v) [] l := by
  set t := exchangeDegree C d q
  set ψ : I → PowerSeries K := fun i => PowerSeries.mk fun k => w (.inl (i, k))
  set ψ' : I → K := fun i => w (.inr (i, 0))
  set δ := ((q : K) ^ d j - ((q : K) ^ d j)⁻¹)⁻¹
  have hcur : ∀ u, A.swap.current j P u = P.sum fun k r => r • A.xPlus j k u := fun u => by
    rw [A.swap.current_apply (hown j), Polynomial.sum_def, LinearMap.sum_apply, Polynomial.sum_def]
    rfl
  induction l with
  | nil =>
    refine LinearMap.ext fun p => ?_
    simp [wordVector_nil, hcur, hplus, removeSum, Polynomial.sum_def]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    refine eq_of_forall_wordVector_cons (a := a) fun n p => ?_
    rw [LinearMap.comp_apply, A.wordVector_cons node v ha]
    -- the current moves past the first letter
    have hmove : ∀ (before after : List σ), a ∉ before ++ after →
        removeSum node t ψ ψ' j P δ (A.wordVector node v) (a :: before) after
            (MvPolynomial.X a ^ n * forgetVariable a p) =
          A.xMinus (node a) n
            (removeSum node t ψ ψ' j P δ (A.wordVector node v) before after p) := by
      intro before after
      induction after generalizing before with
      | nil => intro _; simp [removeSum]
      | cons b after iha =>
        intro hab
        simp only [List.mem_append, List.mem_cons, not_or] at hab
        rw [removeSum, removeSum, LinearMap.add_apply, LinearMap.add_apply, map_add,
          ← iha (before ++ [b]) (by simp [hab.1, hab.2.1, hab.2.2]), List.cons_append]
        congr 1
        split_ifs
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_apply,
            LinearMap.comp_apply, removeVariable_X_pow_mul node t ψ ψ' hab.2.1,
            removeVariable_forgetVariable node t ψ ψ' hab.2.2 (Ne.symm hab.2.1),
            A.wordVector_cons node v (by simp [hab.1, hab.2.2])]
        · simp
    rw [removeSum, LinearMap.add_apply, List.nil_append, List.nil_append, hmove [] l ha,
      ← LinearMap.congr_fun (ih hl) p, LinearMap.comp_apply, ← sub_eq_iff_eq_add]
    refine Eq.trans (LinearMap.congr_fun (show A.swap.current j P * A.xMinus (node a) n -
        A.xMinus (node a) n * A.swap.current j P = if node a = j then
          δ • P.sum (fun k r => r • cartanDifference A.cartan j (k + n : ℕ)) else 0 from ?_)
      (A.wordVector node v l p)) ?_
    rotate_left
    · by_cases hna : node a = j
      · rw [if_pos hna, if_pos hna, LinearMap.smul_apply, LinearMap.smul_apply, Polynomial.sum_def,
          LinearMap.sum_apply, LinearMap.comp_apply]
        congr 1
        simp only [LinearMap.smul_apply, A.cartanDifference_wordVector node hv hne j hl,
          ← map_smul, ← map_sum]
        rw [← A.wordVector_forgetVariable node v ha]
        congr 1
        -- the removed variable carries the modes
        have hs : ∀ k, forgetVariable a (PowerSeries.coeff k (wordSeries node t ψ j l)) =
            PowerSeries.coeff k (wordSeries node t ψ j l) := fun k => by
          have := congrArg (PowerSeries.coeff k) (map_forgetVariable_wordSeries node t ψ j ha)
          rwa [PowerSeries.coeff_map] at this
        have hz : forgetVariable a (wordZeroMode node t ψ' j l) = wordZeroMode node t ψ' j l := by
          simp [wordZeroMode, forgetVariable]
        have hsplit : splitVariable a (forgetVariable (K := K) a p) =
            Polynomial.C (forgetVariable a p) :=
          AlgHom.congr_fun (φ₁ := (splitVariable a).comp (forgetVariable a))
            (φ₂ := (IsScalarTower.toAlgHom K (MvPolynomial σ K) _).comp (forgetVariable a))
            (MvPolynomial.algHom_ext fun c => by
              rcases eq_or_ne c a with rfl | hc
              · simp [splitVariable, forgetVariable]
              · simp [splitVariable, forgetVariable, hc]) p
        simp only [removeVariable, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, hsplit,
          show splitVariable (K := K) a (MvPolynomial.X a) = Polynomial.X by simp [splitVariable]]
        conv_rhs => rw [← P.sum_monomial_eq, Polynomial.sum_def, Polynomial.map_sum,
          Finset.sum_mul, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.map_monomial, mul_comm (Polynomial.X ^ n), ← mul_assoc,
          Polynomial.monomial_mul_C, Polynomial.monomial_mul_X_pow,
          modeFunctional_apply, Polynomial.coeff_monomial,
          Polynomial.sum_monomial_index (MvPolynomial.C (P.coeff k) * forgetVariable a p)
            (fun n r => r * PowerSeries.coeff n (wordSeries node t ψ j l)) (zero_mul _),
          map_smul, map_mul, map_sub, hs, MvPolynomial.smul_eq_C_mul]
        split_ifs
        · rw [hz]; ring
        · rw [map_zero]; ring
      · rw [if_neg hna, if_neg hna, LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [A.swap.current_apply (hown j), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      split_ifs with hna
      · rw [Polynomial.sum_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm δ, Nat.cast_add]
        congr 1
        subst hna
        rw [eq_inv_smul_iff₀ (hdq _)]
        exact hfull _ _ _
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
        change P.coeff k • (A.xPlus j k * A.xMinus (node a) n -
          A.xMinus (node a) n * A.xPlus j k) = 0
        rw [(A.commutator_ne j (node a) k n (Ne.symm hna)).eq, sub_self, smul_zero]

/-- **A word of raising currents on a word of lowering currents** is a multiple of the highest
vector. -/
theorem foldl_raising_wordVector : ∀ (ys : List (I × K[X])) {l : List σ}, l.Nodup →
    ys.length = l.length → ∀ p,
    ys.foldl (fun u y => A.swap.current y.1 y.2 u) (A.wordVector node v l p) =
      pairingValue node (exchangeDegree C d q) (fun i => PowerSeries.mk fun k => w (.inl (i, k)))
        (fun i => w (.inr (i, 0))) (fun i => ((q : K) ^ d i - ((q : K) ^ d i)⁻¹)⁻¹) ys l p • v
  | [], l, _, hlen, p => by
    rw [List.eq_nil_of_length_eq_zero hlen.symm, List.foldl_nil, wordVector_nil, pairingValue]
    rfl
  | (j, P) :: ys, l, hl, hlen, p => by
    rw [List.foldl_cons, ← LinearMap.comp_apply, A.raising_wordVector node hv hne hplus hfull hdq
      hown j P hl, pairingValue]
    let F : V →ₗ[K] V :=
      { toFun := fun u => ys.foldl (fun u y => A.swap.current y.1 y.2 u) u
        map_add' := fun a b => by
          clear hlen
          induction ys generalizing a b with
          | nil => rfl
          | cons y ys ih => simp only [List.foldl_cons, map_add, ih]
        map_smul' := fun r a => by
          clear hlen
          induction ys generalizing a with
          | nil => rfl
          | cons y ys ih => simp only [List.foldl_cons, map_smul, ih] }
    change F _ = _
    refine (map_removeSum node _ _ _ F p [] l (g' := fun l => (LinearMap.toSpanSingleton K V v) ∘ₗ
      pairingValue node (exchangeDegree C d q) (fun i => PowerSeries.mk fun k => w (.inl (i, k)))
        (fun i => w (.inr (i, 0))) (fun i => ((q : K) ^ d i - ((q : K) ^ d i)⁻¹)⁻¹) ys l)
      fun l' hl' hlen' r => foldl_raising_wordVector ys (hl.sublist hl')
        (by rw [List.length_cons] at hlen; simp only [List.nil_append] at hlen'; omega) r).trans ?_
    exact (map_removeSum node _ _ _ (LinearMap.toSpanSingleton K V v) p [] l
      fun _ _ _ _ => rfl).symm

end LoopAction

end QuantumAffine
