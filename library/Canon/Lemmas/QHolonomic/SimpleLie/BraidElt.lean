/-
The braid element of a simple root in a module, as a finite sum of monomial operators.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.SchemeBasic
import Canon.Lemmas.QHolonomic.SimpleLie.VevCommute
import Canon.QuantumGroup.WeightBraiding

/-!
# The braid elements as sums of monomial operators

In a matrix module `ρ` of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)` which is
the sum of its weight spaces, Lusztig's braid element of the index `i`
(`QuantumGroup.braidElt`) is the sum over `a, b, c` of
`(-1) ^ b v_i ^ (b - a c) E_i^(a) F_i^(b) E_i^(c) P (b - a - c)`, where `P n` projects onto the
vectors whose weight has `i`-th coordinate `n`.  Each term is a monomial operator
(`QuantumGroup.monoOp`): its word `E_i^(a) F_i^(b) E_i^(c)` has the three parameters as
exponents, and its scalar is a `q`-proper function of the weight and of the parameters which
does not depend on the module.  The same holds for the inverse braid element, with the roles of
`E_i` and `F_i` exchanged.

## Main results

* `QuantumGroup.finite_support_monoOp`: a family of monomial operators in which every parameter
  is the exponent of a letter has finite support.
* `QuantumGroup.braidElt_eq_finsum_monoOp`, `QuantumGroup.braidElt_inv_eq_finsum_monoOp`: the
  braid element and its inverse as finite sums of monomial operators.
* `QuantumGroup.isQProper_braidCoeff`, `QuantumGroup.isQProper_braidInvCoeff`: their scalar
  functions are `q`-proper.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable {V : Type*}

/-! ### Finiteness of the support -/

variable {C s ρ}

/-- A word one of whose letters acts by zero acts by zero. -/
theorem map_wordElt_eq_zero {w : List (Letter I)} {l : Letter I} (hl : l ∈ w)
    (h : ρ (letterElt C s l) = 0) : ρ (wordElt C s w) = 0 := by
  induction w with
  | nil => exact absurd hl List.not_mem_nil
  | cons l' w ih =>
    rw [wordElt_cons, map_mul]
    rcases List.mem_cons.1 hl with rfl | hl'
    · rw [h, zero_mul]
    · rw [ih hl', mul_zero]

/-- A monomial operator vanishes at parameters where its word acts by zero. -/
theorem monoOp_eq_zero_of_map_wordElt (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ)
    (h : ρ (wordElt C s (w.eval κ)) = 0) : monoOp C s ρ g w κ = 0 := by
  simp [monoOp, h]

/-- In a module which is the sum of its weight spaces, the letters with large exponents act by
zero. -/
theorem exists_map_letterElt_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∃ N : ℕ, ∀ l : Letter I, (N : ℤ) ≤ l.2.2 → ρ (letterElt C s l) = 0 := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨b, i, a⟩ := l
  have ha : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg N) hl)
  have hNa : N ≤ a.toNat := by
    have hl' : (N : ℤ) ≤ a := hl
    omega
  rw [← ha, letterElt_natCast]
  cases b
  · exact (hN i a.toNat hNa).2
  · exact (hN i a.toNat hNa).1

/-- A family of monomial operators in which every parameter is the exponent of a letter of the
word has finite support: the exponents are bounded in a module which is the sum of its weight
spaces. -/
theorem finite_support_monoOp [Finite V] (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (g : (I ⊕ V → ℤ) → K) (w : PWord I V)
    (hw : ∀ x : V, ∃ l ∈ w, ∀ κ : V → ℤ, l.2.2 κ = κ x) :
    (Function.support (monoOp C s ρ g w)).Finite := by
  obtain ⟨N, hN⟩ := exists_map_letterElt_eq_zero (ρ := ρ) hq hW
  have hfin : {κ : V → ℤ | ∀ x, κ x ∈ Set.Ico (0 : ℤ) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Ico 0 (N : ℤ)
  refine hfin.subset fun κ hκ => ?_
  rw [Function.mem_support] at hκ
  refine fun x => ⟨?_, ?_⟩
  · by_contra hneg
    obtain ⟨l, hl, hlx⟩ := hw x
    exact hκ (monoOp_eq_zero_of_neg g w κ hl (by rw [hlx κ]; exact not_le.1 hneg))
  · by_contra hlarge
    obtain ⟨l, hl, hlx⟩ := hw x
    refine hκ (monoOp_eq_zero_of_map_wordElt g w κ ?_)
    refine map_wordElt_eq_zero (l := (l.1, l.2.1, l.2.2 κ)) (List.mem_map.2 ⟨l, hl, rfl⟩)
      (hN _ ?_)
    change (N : ℤ) ≤ l.2.2 κ
    rw [hlx κ]
    exact not_lt.1 hlarge

/-! ### Sums over triples of natural numbers -/

/-- The triple of integers of a triple of natural numbers. -/
def natTriple (x : ℕ × ℕ × ℕ) : Fin 3 → ℤ :=
  ![(x.1 : ℤ), (x.2.1 : ℤ), (x.2.2 : ℤ)]

/-- The map `natTriple` is injective. -/
theorem natTriple_injective : Function.Injective natTriple := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [natTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_inj] at h0 h1 h2
  rw [h0, h1, h2]

/-- A triple of integers that is not the triple of natural numbers has a negative entry. -/
theorem exists_neg_of_notMem_range_natTriple {κ : Fin 3 → ℤ} (h : κ ∉ Set.range natTriple) :
    ∃ j, κ j < 0 := by
  by_contra hcon
  have hnn : ∀ j, 0 ≤ κ j := fun j => not_lt.1 fun hj => hcon ⟨j, hj⟩
  refine h ⟨((κ 0).toNat, (κ 1).toNat, (κ 2).toNat), ?_⟩
  funext j
  fin_cases j
  · exact Int.toNat_of_nonneg (hnn 0)
  · exact Int.toNat_of_nonneg (hnn 1)
  · exact Int.toNat_of_nonneg (hnn 2)

/-- A sum over triples of integers of a function that vanishes at the triples with a negative
entry is the sum over the triples of natural numbers. -/
theorem finsum_fin_three_eq_finsum_nat {M : Type*} [AddCommMonoid M] (f : (Fin 3 → ℤ) → M)
    (h : ∀ κ : Fin 3 → ℤ, (∃ j, κ j < 0) → f κ = 0) :
    ∑ᶠ κ, f κ = ∑ᶠ x : ℕ × ℕ × ℕ, f (natTriple x) :=
  finsum_eq_finsum_comp_of_injective natTriple natTriple_injective f fun κ hκ =>
    h κ (exists_neg_of_notMem_range_natTriple hκ)

/-! ### The braid element -/

/-- The word `E_i^(k 0) F_i^(k 1) E_i^(k 2)` of the terms of the braid element of `i`. -/
def braidWord (i : I) : PWord I (Fin 3) :=
  [(true, i, fun k => k 0), (false, i, fun k => k 1), (true, i, fun k => k 2)]

/-- The word `F_i^(k 0) E_i^(k 1) F_i^(k 2)` of the terms of the inverse of the braid element
of `i`. -/
def braidInvWord (i : I) : PWord I (Fin 3) :=
  [(false, i, fun k => k 0), (true, i, fun k => k 1), (false, i, fun k => k 2)]

variable (C s)

/-- The scalar of the terms of the braid element of `i`, as a function of the weight `ν` and of
the exponents `k`: `(-1) ^ k₁ v_i ^ (k₁ - k₀ k₂)` when `ν_i = k₁ - k₀ - k₂`, and `0`
otherwise. -/
def braidCoeff (i : I) : (I ⊕ Fin 3 → ℤ) → K := fun z =>
  kron K (z (Sum.inr 1) - z (Sum.inr 0) - z (Sum.inr 2) - z (Sum.inl i)) * sgn K (z (Sum.inr 1)) *
    ((((s ^ C.index) ^ C.d i) ^ (z (Sum.inr 1) - z (Sum.inr 0) * z (Sum.inr 2)) : Kˣ) : K)

/-- The scalar of the terms of the inverse of the braid element of `i`, as a function of the
weight `ν` and of the exponents `k`: `(-1) ^ k₁ v_i ^ (-(k₁ - k₀ k₂))` when
`ν_i = -(k₁ - k₀ - k₂)`, and `0` otherwise. -/
def braidInvCoeff (i : I) : (I ⊕ Fin 3 → ℤ) → K := fun z =>
  kron K (z (Sum.inr 1) - z (Sum.inr 0) - z (Sum.inr 2) + z (Sum.inl i)) * sgn K (z (Sum.inr 1)) *
    ((((s ^ C.index) ^ C.d i) ^ (-(z (Sum.inr 1) - z (Sum.inr 0) * z (Sum.inr 2))) : Kˣ) : K)

variable {C s}

omit [Fintype I] [DecidableEq I] in
/-- The exponents of the word of the braid element are affine forms. -/
theorem braidWord_isAff (i : I) : (braidWord i).IsAff := by
  intro l hl
  simp only [braidWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact isAff_coord 0
  · exact isAff_coord 1
  · exact isAff_coord 2

omit [Fintype I] [DecidableEq I] in
/-- The exponents of the word of the inverse braid element are affine forms. -/
theorem braidInvWord_isAff (i : I) : (braidInvWord i).IsAff := by
  intro l hl
  simp only [braidInvWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact isAff_coord 0
  · exact isAff_coord 1
  · exact isAff_coord 2

omit [Fintype I] [DecidableEq I] in
/-- Every parameter is the exponent of a letter of the word of the braid element. -/
theorem exists_mem_braidWord (i : I) (x : Fin 3) :
    ∃ l ∈ braidWord i, ∀ κ : Fin 3 → ℤ, l.2.2 κ = κ x := by
  fin_cases x
  · exact ⟨(true, i, fun k => k 0), by simp [braidWord], fun _ => rfl⟩
  · exact ⟨(false, i, fun k => k 1), by simp [braidWord], fun _ => rfl⟩
  · exact ⟨(true, i, fun k => k 2), by simp [braidWord], fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- Every parameter is the exponent of a letter of the word of the inverse braid element. -/
theorem exists_mem_braidInvWord (i : I) (x : Fin 3) :
    ∃ l ∈ braidInvWord i, ∀ κ : Fin 3 → ℤ, l.2.2 κ = κ x := by
  fin_cases x
  · exact ⟨(false, i, fun k => k 0), by simp [braidInvWord], fun _ => rfl⟩
  · exact ⟨(true, i, fun k => k 1), by simp [braidInvWord], fun _ => rfl⟩
  · exact ⟨(false, i, fun k => k 2), by simp [braidInvWord], fun _ => rfl⟩

/-- The word of the braid element at natural exponents acts by the product of the divided
powers. -/
theorem map_wordElt_braidWord (i : I) (a b c : ℕ) :
    ρ (wordElt C s ((braidWord i).eval (natTriple (a, b, c)))) =
      eDiv C s ρ i a * fDiv C s ρ i b * eDiv C s ρ i c := by
  have h : (braidWord i).eval (natTriple (a, b, c)) =
      [(true, i, (a : ℤ)), (false, i, (b : ℤ)), (true, i, (c : ℤ))] := rfl
  rw [h, wordElt_cons, wordElt_cons, wordElt_cons, wordElt_nil, mul_one, letterElt_natCast,
    letterElt_natCast, letterElt_natCast, map_mul, map_mul, mul_assoc]
  rfl

/-- The word of the inverse braid element at natural exponents acts by the product of the
divided powers. -/
theorem map_wordElt_braidInvWord (i : I) (a b c : ℕ) :
    ρ (wordElt C s ((braidInvWord i).eval (natTriple (a, b, c)))) =
      fDiv C s ρ i a * eDiv C s ρ i b * fDiv C s ρ i c := by
  have h : (braidInvWord i).eval (natTriple (a, b, c)) =
      [(false, i, (a : ℤ)), (true, i, (b : ℤ)), (false, i, (c : ℤ))] := rfl
  rw [h, wordElt_cons, wordElt_cons, wordElt_cons, wordElt_nil, mul_one, letterElt_natCast,
    letterElt_natCast, letterElt_natCast, map_mul, map_mul, mul_assoc]
  rfl

/-- The monomial operator of the braid element at natural exponents is the term of the braid
element. -/
theorem monoOp_braidCoeff_natTriple (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (a b c : ℕ) :
    monoOp C s ρ (braidCoeff C s i) (braidWord i) (natTriple (a, b, c)) =
      braidTerm ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) a b c := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [braidTerm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    coordProj_weightProj_mulVec hq hW hx, monoOp_mulVec hq hW _ _ _ hx, map_wordElt_braidWord]
  have hg : braidCoeff C s i (Sum.elim μ (natTriple (a, b, c))) =
      kron K ((b : ℤ) - a - c - μ i) * sgn K (b : ℤ) *
        ((((s ^ C.index) ^ C.d i) ^ ((b : ℤ) - a * c) : Kˣ) : K) := rfl
  have hsgn : sgn K (b : ℤ) = (-1) ^ b := by simp [sgn]
  rw [hg, hsgn]
  by_cases h : μ i = (b : ℤ) - a - c
  · rw [if_pos h, h, sub_self]
    simp [kron]
  · rw [if_neg h]
    have h' : (b : ℤ) - a - c - μ i ≠ 0 := fun h0 => h (by omega)
    simp [kron, h']

/-- The monomial operator of the inverse braid element at natural exponents is the term of the
inverse braid element. -/
theorem monoOp_braidInvCoeff_natTriple (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (a b c : ℕ) :
    monoOp C s ρ (braidInvCoeff C s i) (braidInvWord i) (natTriple (a, b, c)) =
      braidTerm ((s ^ C.index) ^ C.d i)⁻¹ (fDiv C s ρ i) (eDiv C s ρ i)
        (fun n => coordProj (weightProj C s ρ) i (-n)) a b c := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [braidTerm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    coordProj_weightProj_mulVec hq hW hx, monoOp_mulVec hq hW _ _ _ hx,
    map_wordElt_braidInvWord]
  have hg : braidInvCoeff C s i (Sum.elim μ (natTriple (a, b, c))) =
      kron K ((b : ℤ) - a - c + μ i) * sgn K (b : ℤ) *
        ((((s ^ C.index) ^ C.d i) ^ (-((b : ℤ) - a * c)) : Kˣ) : K) := rfl
  have hsgn : sgn K (b : ℤ) = (-1) ^ b := by simp [sgn]
  rw [hg, hsgn, inv_zpow, ← zpow_neg]
  by_cases h : μ i = -((b : ℤ) - a - c)
  · rw [if_pos h, h, add_neg_cancel]
    simp [kron]
  · rw [if_neg h]
    have h' : (b : ℤ) - a - c + μ i ≠ 0 := fun h0 => h (by omega)
    simp [kron, h']

/-- The braid element of the index `i` in a module which is the sum of its weight spaces is a
finite sum of monomial operators, with a word and a scalar function that do not depend on the
module. -/
theorem braidElt_eq_finsum_monoOp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    (Function.support (monoOp C s ρ (braidCoeff C s i) (braidWord i))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i) =
        ∑ᶠ k : Fin 3 → ℤ, monoOp C s ρ (braidCoeff C s i) (braidWord i) k := by
  refine ⟨finite_support_monoOp hq hW _ _ (exists_mem_braidWord i), ?_⟩
  rw [finsum_fin_three_eq_finsum_nat _ fun κ ⟨j, hj⟩ => ?_, braidElt]
  · exact finsum_congr fun x => (monoOp_braidCoeff_natTriple hq hW i x.1 x.2.1 x.2.2).symm
  · obtain ⟨l, hl, hlx⟩ := exists_mem_braidWord i j
    exact monoOp_eq_zero_of_neg _ _ κ hl (by rw [hlx κ]; exact hj)

/-- The inverse of the braid element of the index `i` in a module which is the sum of its
weight spaces is a finite sum of monomial operators, with a word and a scalar function that do
not depend on the module. -/
theorem braidElt_inv_eq_finsum_monoOp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    (Function.support (monoOp C s ρ (braidInvCoeff C s i) (braidInvWord i))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d i)⁻¹ (fDiv C s ρ i) (eDiv C s ρ i)
          (fun n => coordProj (weightProj C s ρ) i (-n)) =
        ∑ᶠ k : Fin 3 → ℤ, monoOp C s ρ (braidInvCoeff C s i) (braidInvWord i) k := by
  refine ⟨finite_support_monoOp hq hW _ _ (exists_mem_braidInvWord i), ?_⟩
  rw [finsum_fin_three_eq_finsum_nat _ fun κ ⟨j, hj⟩ => ?_, braidElt]
  · exact finsum_congr fun x => (monoOp_braidInvCoeff_natTriple hq hW i x.1 x.2.1 x.2.2).symm
  · obtain ⟨l, hl, hlx⟩ := exists_mem_braidInvWord i j
    exact monoOp_eq_zero_of_neg _ _ κ hl (by rw [hlx κ]; exact hj)

/-! ### Properness of the scalars -/

/-- A power of the parameter `v_i = (s ^ D) ^ d i` is a power of `s`. -/
theorem pow_index_pow_d_zpow (i : I) (n : ℤ) :
    ((s ^ C.index) ^ C.d i) ^ n = s ^ (C.index * (C.d i : ℤ) * n) := by
  rw [← zpow_natCast (s ^ C.index), ← zpow_mul, ← zpow_mul, mul_assoc]

/-- The function `v_i ^ (ε (k₁ - k₀ k₂))` of the exponents, for an integer `ε`, is
`q`-proper. -/
theorem isQProper_braidPower (i : I) (ε : ℤ) :
    IsQProper s (fun z : I ⊕ Fin 3 → ℤ => ((((s ^ C.index) ^ C.d i) ^
      (ε * (z (Sum.inr 1) - z (Sum.inr 0) * z (Sum.inr 2))) : Kˣ) : K)) := by
  have h1 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ =>
      ((s ^ (C.index * (C.d i : ℤ) * ε * z (Sum.inr 1)) : Kˣ) : K)) :=
    isQProper_exp_aff s ((isAff_coord (Sum.inr 1)).const_mul _)
  have h2 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ =>
      ((s ^ (-(C.index * (C.d i : ℤ) * ε) * z (Sum.inr 0) * z (Sum.inr 2)) : Kˣ) : K)) :=
    isQProper_bilin_aff s ((isAff_coord (Sum.inr 0)).const_mul _) (isAff_coord (Sum.inr 2))
  have e : (fun z : I ⊕ Fin 3 → ℤ => ((((s ^ C.index) ^ C.d i) ^
      (ε * (z (Sum.inr 1) - z (Sum.inr 0) * z (Sum.inr 2))) : Kˣ) : K)) =
      (fun z : I ⊕ Fin 3 → ℤ => ((s ^ (C.index * (C.d i : ℤ) * ε * z (Sum.inr 1)) : Kˣ) : K)) *
        fun z : I ⊕ Fin 3 → ℤ =>
          ((s ^ (-(C.index * (C.d i : ℤ) * ε) * z (Sum.inr 0) * z (Sum.inr 2)) : Kˣ) : K) := by
    funext z
    rw [Pi.mul_apply, ← Units.val_mul, ← zpow_add, pow_index_pow_d_zpow]
    congr 2
    ring
  rw [e]
  exact h1.mul h2

/-- The scalar function of the terms of the braid element is `q`-proper. -/
theorem isQProper_braidCoeff (hs : ¬ IsOfFinOrder s) (i : I) :
    IsQProper s (braidCoeff C s i) := by
  have h1 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ =>
      kron K (z (Sum.inr 1) - z (Sum.inr 0) - z (Sum.inr 2) - z (Sum.inl i))) :=
    (isQProperOne_kron s (zpow_ne_one_of_not_isOfFinOrder hs)).comp_aff
      ((((isAff_coord (Sum.inr 1)).sub (isAff_coord (Sum.inr 0))).sub
        (isAff_coord (Sum.inr 2))).sub (isAff_coord (Sum.inl i)))
  have h2 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ => sgn K (z (Sum.inr 1))) :=
    (isQProperOne_sgn s).comp_aff (isAff_coord (Sum.inr 1))
  have h3 := isQProper_braidPower (C := C) (s := s) i 1
  simp only [one_mul] at h3
  exact (h1.mul h2).mul h3

/-- The scalar function of the terms of the inverse braid element is `q`-proper. -/
theorem isQProper_braidInvCoeff (hs : ¬ IsOfFinOrder s) (i : I) :
    IsQProper s (braidInvCoeff C s i) := by
  have h1 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ =>
      kron K (z (Sum.inr 1) - z (Sum.inr 0) - z (Sum.inr 2) + z (Sum.inl i))) :=
    (isQProperOne_kron s (zpow_ne_one_of_not_isOfFinOrder hs)).comp_aff
      ((((isAff_coord (Sum.inr 1)).sub (isAff_coord (Sum.inr 0))).sub
        (isAff_coord (Sum.inr 2))).add (isAff_coord (Sum.inl i)))
  have h2 : IsQProper s (fun z : I ⊕ Fin 3 → ℤ => sgn K (z (Sum.inr 1))) :=
    (isQProperOne_sgn s).comp_aff (isAff_coord (Sum.inr 1))
  have h3 := isQProper_braidPower (C := C) (s := s) i (-1)
  simp only [neg_one_mul] at h3
  exact (h1.mul h2).mul h3

end QuantumGroup

end
