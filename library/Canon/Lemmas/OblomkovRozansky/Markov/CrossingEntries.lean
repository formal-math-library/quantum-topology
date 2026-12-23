/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.BorelStable
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.GeneratorWeights
import Canon.Lemmas.OblomkovRozansky.Markov.Locus

/-!
# The components of a first crossing against the locus of the last strands

The generators of the crossing of the first two strands split into those of the first row of `X̃`,
of the first row of `u`, the equation of the crossing, and those of the block of rank one less.
The group keeps the number of generators outside the equations involving `X` and creates none of
those of the block of `u` among them; the differential lowers that number at most by one, only by
the contraction, which on the locus is that with the block of `u`.  Where the frames are `1` the
torus weights show that a root raises the number of generators of the first row of `X̃` at most
by one and lowers none, and that the part without forms raises it by the wedge with `M` only.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.vanX`, `OblomkovRozansky.Markov.vanU`,
  `OblomkovRozansky.Markov.blockU`: the classes of generators.
* `OblomkovRozansky.Markov.IsRaise`: how the group moves monomials.

## Main results

* `OblomkovRozansky.Markov.isRaise_of_coord_rep_ne_zero`.
* `OblomkovRozansky.Markov.sum_diff_single_mul_transition_eq_zero`.
* `OblomkovRozansky.Markov.card_vanX_of_entry_single_ne_zero`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

variable (n) in
/-- The roots of the entries of the first column of `X̃` below the diagonal. -/
def vanX : Finset (Root (n + 1) 2) :=
  Finset.univ.filter fun a => a.copy = 0 ∧ a.row = 0

/-- The roots of the entries of the first column of `u` below the crossing. -/
def vanU (i : Fin (n + 1 - 1)) : Finset (Root (n + 1) 2) :=
  Finset.univ.filter fun a => a ∉ crossingRoots i ∧ a.row = 0

variable (n) in
/-- The roots of the entries of the block of `u` below the diagonal. -/
def blockU : Finset (Root (n + 1) 2) :=
  Finset.univ.filter fun a => a.copy = 1 ∧ a.row ≠ 0

theorem mem_vanX {a : Root (n + 1) 2} : a ∈ vanX n ↔ a.copy = 0 ∧ a.row = 0 := by
  simp [vanX]

theorem mem_vanU {i : Fin (n + 1 - 1)} {a : Root (n + 1) 2} :
    a ∈ vanU i ↔ a ∉ crossingRoots i ∧ a.row = 0 := by
  simp [vanU]

theorem mem_blockU {a : Root (n + 1) 2} : a ∈ blockU n ↔ a.copy = 1 ∧ a.row ≠ 0 := by
  simp [blockU]

variable {i : Fin (n + 1 - 1)} (hi : i.val = 0)
include hi

theorem leftStrand_eq_zero : leftStrand (n := n + 1) i = 0 :=
  Fin.ext hi

theorem crossingRoot_row : (crossingRoot (n := n + 1) i).row = 0 :=
  leftStrand_eq_zero hi

theorem notMem_crossingRoots_iff {a : Root (n + 1) 2} :
    a ∉ crossingRoots i ↔ a ∈ vanU i ∨ a ∈ blockU n := by
  rw [mem_vanU, mem_blockU]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hr : a.row = 0
    · exact Or.inl ⟨h, hr⟩
    · exact Or.inr ⟨Fin.eq_one_of_ne_zero _ fun h0 => h (mem_crossingRoots.2 (Or.inl h0)), hr⟩
  · rintro (h | ⟨hc, hr⟩)
    · exact h.1
    · rw [mem_crossingRoots, not_or]
      exact ⟨fun h0 => absurd (h0.symm.trans hc) (by decide),
        fun h0 => hr (h0 ▸ crossingRoot_row hi)⟩

theorem card_vanU_add_card_blockU (A : Finset (Root (n + 1) 2)) :
    (A ∩ vanU i).card + (A ∩ blockU n).card = (A \ crossingRoots i).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, notMem_crossingRoots_iff hi]
    tauto
  · exact Finset.disjoint_left.2 fun a h h' =>
      (mem_blockU.1 (Finset.mem_inter.1 h').2).2 (mem_vanU.1 (Finset.mem_inter.1 h).2).2

omit hi in
theorem card_inter_insert {ι : Type*} [DecidableEq ι] (A S : Finset ι) {f : ι} (hf : f ∉ S) :
    (A ∩ insert f S).card = (A ∩ S).card + if f ∈ A then 1 else 0 := by
  split_ifs with h
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp [hf])]
  · rw [Finset.inter_insert_of_notMem h, add_zero]

omit hi in
/-- The generators of the second copy: the crossing and those not involving `X`. -/
theorem card_inter_copy_one (A : Finset (Root (n + 1) 2)) :
    (A ∩ Finset.univ.filter fun a => a.copy = 1).card =
      (A \ crossingRoots i).card + if crossingRoot i ∈ A then 1 else 0 := by
  have h : (Finset.univ.filter fun a : Root (n + 1) 2 => a.copy = 1) =
      insert (crossingRoot i) (Finset.univ \ crossingRoots i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff,
      mem_crossingRoots, not_or]
    by_cases ha : a = crossingRoot i
    · simp [ha, crossingRoot]
    · simp [ha, iff_def]
      omega
  rw [h, card_inter_insert A _ (by simp [mem_crossingRoots]), Finset.inter_sdiff_left_comm,
    Finset.univ_inter]

/-- The generators of the first row of the second copy. -/
theorem card_inter_copy_one_row (A : Finset (Root (n + 1) 2)) :
    (A ∩ Finset.univ.filter fun a => a.copy = 1 ∧ a.row = 0).card =
      (A ∩ vanU i).card + if crossingRoot i ∈ A then 1 else 0 := by
  have h : (Finset.univ.filter fun a : Root (n + 1) 2 => a.copy = 1 ∧ a.row = 0) =
      insert (crossingRoot i) (vanU i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_vanU,
      mem_crossingRoots, not_or]
    by_cases ha : a = crossingRoot i
    · simp [ha, crossingRoot_row hi]
      rfl
    · simp [ha, iff_def]
      omega
  rw [h, card_inter_insert A _ (by simp [mem_vanU, mem_crossingRoots])]

omit hi in
/-- A product of powers of one element over the classes of a monomial. -/
theorem prod_ite_mem_pow {ι : Type*} [DecidableEq ι] {M : Type*} [CommMonoid M] (u : M)
    (A S : Finset ι) : ∏ a ∈ A, (if a ∈ S then u else 1) = u ^ (A ∩ S).card := by
  rw [Finset.prod_ite_mem, Finset.prod_const]

omit hi in
/-- The unit `2`, of infinite order. -/
def twoUnit : ℂˣ :=
  Units.mk0 2 two_ne_zero

omit hi in
theorem twoUnit_pow_inj {a b : ℕ} : twoUnit ^ a = twoUnit ^ b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : ((2 : ℕ) : ℂ) ^ a = ((2 : ℕ) : ℂ) ^ b := by
    simpa [twoUnit] using congrArg Units.val h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h' : 2 ^ a = 2 ^ b)

omit hi in
/-- The element of the torus with `2` at the entry `p` of the copy `k`. -/
def torusTwo (k : Fin 2) (p : Fin (n + 1)) : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (1, Pi.mulSingle k (Pi.mulSingle p twoUnit), 1)

omit hi in
theorem rootValue_torusTwo (b : Root (n + 1) 2) (k : Fin 2) :
    rootValue b (torusTwo k 0) = twoUnit ^ (if b.copy = k ∧ b.row = 0 then 1 else 0 : ℕ) := by
  have hc : (0 : Fin (n + 1)) ≠ b.col :=
    (lt_of_le_of_lt (Fin.zero_le b.row) b.row_lt_col).ne
  by_cases hk : b.copy = k
  · subst hk
    by_cases hr : b.row = 0 <;> simp [rootValue, torusTwo, hr, hc.symm]
  · simp [rootValue, torusTwo, hk]

theorem crossingRowWeight_torusTwo_one (a : Root (n + 1) 2) :
    crossingRowWeight i a (torusTwo 1 0) =
      if a ∈ Finset.univ.filter (fun a : Root (n + 1) 2 => a.copy = 1 ∧ a.row = 0)
      then twoUnit else 1 := by
  by_cases ha : a = crossingRoot i
  · subst ha
    simp [crossingRowWeight, torusTwo, leftStrand_eq_zero hi, crossingRoot]
  · have hc : (0 : Fin (n + 1)) ≠ a.col :=
      (lt_of_le_of_lt (Fin.zero_le a.row) a.row_lt_col).ne
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;>
      by_cases hr : a.row = 0 <;>
      simp [crossingRowWeight, unitRowWeight, torusTwo, ha, h, hr]

theorem crossingRowWeight_torusTwo_zero (a : Root (n + 1) 2) :
    crossingRowWeight i a (torusTwo 0 0) =
      (if a ∈ vanX n then twoUnit else 1) * if a ∈ ({crossingRoot i} : Finset _) then twoUnit⁻¹
        else 1 := by
  by_cases ha : a = crossingRoot i
  · subst ha
    simp [crossingRowWeight, torusTwo, leftStrand_eq_zero hi, mem_vanX, crossingRoot]
  · have hc : (0 : Fin (n + 1)) ≠ a.col :=
      (lt_of_le_of_lt (Fin.zero_le a.row) a.row_lt_col).ne
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;>
      by_cases hr : a.row = 0 <;>
      simp [crossingRowWeight, unitRowWeight, torusTwo, mem_vanX, ha, h, hr, hc.symm]

omit hi in
/-- The element of the torus with `2` at every entry of the second copy. -/
def torusCopy : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (1, Pi.mulSingle 1 fun _ => twoUnit, 1)

omit hi in
theorem crossingRowWeight_torusCopy (a : Root (n + 1) 2) :
    crossingRowWeight i a torusCopy =
      if a ∈ Finset.univ.filter (fun a : Root (n + 1) 2 => a.copy = 1) then twoUnit else 1 := by
  by_cases ha : a = crossingRoot i
  · subst ha
    simp [crossingRowWeight, torusCopy, crossingRoot]
  · rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;>
      simp [crossingRowWeight, unitRowWeight, torusCopy, ha, h]

omit hi in
theorem rootValue_torusCopy (b : Root (n + 1) 2) : rootValue b torusCopy = 1 := by
  by_cases hk : b.copy = 1
  · simp [rootValue, torusCopy, hk]
  · simp [rootValue, torusCopy, hk]

/-! ### The group -/

omit hi in
/-- How the group moves monomials: the two degrees and the generator of the crossing are kept, and
neither class of generators of a first row is reduced. -/
structure IsRaise (i : Fin (n + 1 - 1)) (A A' : Finset (Root (n + 1) 2)) : Prop where
  card_eq : A'.card = A.card
  sdiff_eq : (A' \ crossingRoots i).card = (A \ crossingRoots i).card
  mem_iff : crossingRoot i ∈ A' ↔ crossingRoot i ∈ A
  vanX_le : (A ∩ vanX n).card ≤ (A' ∩ vanX n).card
  vanU_le : (A ∩ vanU i).card ≤ (A' ∩ vanU i).card

omit hi in
theorem IsRaise.refl (A : Finset (Root (n + 1) 2)) : IsRaise i A A :=
  ⟨rfl, rfl, Iff.rfl, le_rfl, le_rfl⟩

omit hi in
theorem IsRaise.trans {A A' A'' : Finset (Root (n + 1) 2)} (h : IsRaise i A A')
    (h' : IsRaise i A' A'') : IsRaise i A A'' :=
  ⟨h'.card_eq.trans h.card_eq, h'.sdiff_eq.trans h.sdiff_eq, h'.mem_iff.trans h.mem_iff,
    h.vanX_le.trans h'.vanX_le, h.vanU_le.trans h'.vanU_le⟩

/-- Monomials without generators of the block of `u` are moved only to such monomials. -/
theorem IsRaise.disjoint_blockU {A A' : Finset (Root (n + 1) 2)} (h : IsRaise i A A')
    (hA : Disjoint A (blockU n)) : Disjoint A' (blockU n) := by
  have h₁ := card_vanU_add_card_blockU hi A
  have h₂ := card_vanU_add_card_blockU hi A'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hA, Finset.card_empty] at h₁
  have := h.vanU_le
  have := h.sdiff_eq
  exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 (by omega))

section Crossing

variable {X : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ X.carrier}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
include hS

/-- The exponents of a weight `α ^ k`. -/
theorem exponents_of_weight {b : Root (n + 1) 2} {A A' : Finset (Root (n + 1) 2)} {k : ℕ}
    (h : ∀ s, ∏ a ∈ A', crossingRowWeight i a s =
      rootValue b s ^ k * ∏ a ∈ A, crossingRowWeight i a s) :
    A'.card = A.card ∧ (A' \ crossingRoots i).card = (A \ crossingRoots i).card ∧
      (crossingRoot i ∈ A' ↔ crossingRoot i ∈ A) ∧
      (A' ∩ vanX n).card = (A ∩ vanX n).card + (if b.copy = 0 ∧ b.row = 0 then k else 0) ∧
      (A' ∩ vanU i).card = (A ∩ vanU i).card + (if b.copy = 1 ∧ b.row = 0 then k else 0) := by
  have hpair : ∀ l μ : ℂˣ, rootValue b (scalingPair (n + 1) 2 l μ) = 1 := fun l μ => by
    simp [rootValue, scalingPair]
  have hprod : ∀ l μ (B : Finset (Root (n + 1) 2)),
      ∏ a ∈ B, crossingRowWeight i a (scalingPair (n + 1) 2 l μ) =
        (l ^ 2) ^ (B ∩ crossingRoots i).card * μ ^ B.card := fun l μ B => by
    rw [Finset.prod_congr rfl fun a _ => hS.weight a l μ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_ite_mem, Finset.prod_const]
  have hcard : A'.card = A.card := by
    simpa [hprod, hpair, twoUnit_pow_inj] using h (scalingPair (n + 1) 2 1 twoUnit)
  have hP : (A' ∩ crossingRoots i).card = (A ∩ crossingRoots i).card := by
    have h' := h (scalingPair (n + 1) 2 twoUnit 1)
    simp only [hprod, hpair, one_pow, mul_one, one_mul, ← pow_mul, twoUnit_pow_inj] at h'
    omega
  have hsd : (A' \ crossingRoots i).card = (A \ crossingRoots i).card := by
    have := Finset.card_sdiff_add_card_inter A (crossingRoots i)
    have := Finset.card_sdiff_add_card_inter A' (crossingRoots i)
    omega
  have h₁ := h torusCopy
  simp only [crossingRowWeight_torusCopy, prod_ite_mem_pow, rootValue_torusCopy, one_pow, one_mul,
    twoUnit_pow_inj, card_inter_copy_one (i := i)] at h₁
  have hmem : crossingRoot i ∈ A' ↔ crossingRoot i ∈ A := by
    by_cases hA : crossingRoot i ∈ A <;> by_cases hA' : crossingRoot i ∈ A' <;>
      simp [hA, hA'] at h₁ ⊢ <;> omega
  have h₂ := h (torusTwo 1 0)
  simp only [crossingRowWeight_torusTwo_one hi, prod_ite_mem_pow, rootValue_torusTwo,
    card_inter_copy_one_row hi, ← pow_mul, ← pow_add, twoUnit_pow_inj, hmem] at h₂
  simp only [ite_mul, one_mul, zero_mul] at h₂
  have h₃ := h (torusTwo 0 0)
  simp only [crossingRowWeight_torusTwo_zero hi, Finset.prod_mul_distrib, prod_ite_mem_pow,
    rootValue_torusTwo, ← pow_mul] at h₃
  rw [show A' ∩ {crossingRoot i} = A ∩ {crossingRoot i} by
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor <;> rintro ⟨ha, rfl⟩
    exacts [⟨hmem.1 ha, rfl⟩, ⟨hmem.2 ha, rfl⟩], ← mul_assoc, mul_left_inj, ← pow_add,
    twoUnit_pow_inj] at h₃
  simp only [ite_mul, one_mul, zero_mul] at h₃
  exact ⟨hcard, hsd, hmem, by omega, by omega⟩

/-- A component of a root subgroup raises. -/
theorem isRaise_of_coord_rootSubgroup_ne_zero {b : Root (n + 1) 2}
    {A A' : Finset (Root (n + 1) 2)} {t : ℂ}
    (h : e.coord A' (X.rep (rootSubgroup b t) (e A)) ≠ 0) : IsRaise i A A' := by
  obtain ⟨k, hk⟩ := hS.exists_coord_rootSubgroup_weight h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := exponents_of_weight hi hS hk
  exact ⟨h₁, h₂, h₃, by omega, by omega⟩

/-- **A component of the group raises.** -/
theorem isRaise_of_coord_rep_ne_zero
    {s : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2} {A A' : Finset (Root (n + 1) 2)}
    (h : e.coord A' (X.rep s (e A)) ≠ 0) : IsRaise i A A' := by
  classical
  by_contra hne
  let U : Submodule ℂ X.carrier := Submodule.span ℂ (e '' {B | IsRaise i A B})
  have hU : ∀ g, (∀ B, IsRaise i A B → X.rep g (e B) ∈ U) → ∀ w ∈ U, X.rep g w ∈ U := fun g hg =>
    (Submodule.span_le (p := U.comap (X.rep g))).2 (by
      rintro _ ⟨B, hB, rfl⟩
      exact hg B hB)
  refine h ?_
  have hmem : X.rep s (e A) ∈ U :=
    map_mem_of_root_mem X.rep
      (fun s' => hU _ fun B hB => by
        rw [hS.rep]
        exact U.smul_mem _ (Submodule.subset_span ⟨B, hB, rfl⟩))
      (fun a t => hU _ fun B hB => by
        rw [← e.sum_repr (X.rep _ _)]
        refine U.sum_mem fun C _ => ?_
        by_cases hC : e.coord C (X.rep (rootSubgroup a t) (e B)) = 0
        · rw [← e.coord_apply, hC, zero_smul]
          exact U.zero_mem
        · exact U.smul_mem _ (Submodule.subset_span
            ⟨C, hB.trans (isRaise_of_coord_rootSubgroup_ne_zero hi hS hC), rfl⟩))
      s (Submodule.subset_span ⟨A, IsRaise.refl A, rfl⟩)
  exact Submodule.span_induction (p := fun w _ => e.coord A' w = 0)
    (by
      rintro _ ⟨B, hB, rfl⟩
      exact (by simp [show B ≠ A' from fun h => hne (h ▸ hB)]))
    (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ hw => by rw [map_smul, hw, smul_zero]) hmem

/-- The derivative keeps all degrees and raises the first row of `X̃` at most by one. -/
theorem rootPart_raise {b : Root (n + 1) 2} {A A' : Finset (Root (n + 1) 2)}
    (h : rootPart e b A A' ≠ 0) :
    IsRaise i A A' ∧ (A' ∩ vanX n).card ≤ (A ∩ vanX n).card + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := exponents_of_weight hi hS (k := 1) fun s => by
    rw [pow_one]
    exact hS.rootPart_weight h s
  exact ⟨⟨h₁, h₂, h₃, by omega, by omega⟩, by split_ifs at h₄ <;> omega⟩

/-! ### The differential -/

omit hi in
/-- The differential lowers the number of generators outside the equations involving `X` at most
by one, and only without forms. -/
theorem sdiff_add_card_le_of_diff_ne_zero {T : Finset (Root (n + 1) 2)}
    {z : (configurationSpace (n + 1) 2).Point} {A A' : Finset (Root (n + 1) 2)}
    (h : e.repr (X.diff T z (e A)) A' ≠ 0) :
    (A \ crossingRoots i).card + T.card ≤ (A' \ crossingRoots i).card + 1 := by
  by_contra hc
  refine h (hS.diff_eq_zero T z ?_)
  have := Finset.card_sdiff_add_card_inter A (crossingRoots i)
  have := Finset.card_sdiff_add_card_inter A' (crossingRoots i)
  omega

omit hi in
/-- The part that lowers it is the contraction. -/
theorem diff_eq_koszulCoeff (z : (configurationSpace (n + 1) 2).Point)
    {A A' : Finset (Root (n + 1) 2)}
    (h : (A' \ crossingRoots i).card + 1 = (A \ crossingRoots i).card) :
    e.repr (X.diff ∅ z (e A)) A' = koszulCoeff (crossingRow i) z A A' := by
  by_cases hlt : A'.card < A.card
  · exact hS.contraction z A A' hlt
  rw [hS.diff_eq_zero ∅ z, koszulCoeff, Finset.sum_eq_zero fun a ha => if_neg fun he => hlt ?_]
  · rw [he]
    exact Finset.card_erase_lt_of_mem ha
  · have := Finset.card_sdiff_add_card_inter A (crossingRoots i)
    have := Finset.card_sdiff_add_card_inter A' (crossingRoots i)
    simp only [Finset.card_empty]
    omega

omit hi hS in
/-- Outside the equations involving `X` the first row is that of the first column of `u`. -/
theorem crossingRow_vanU_eq_zero {z : (configurationSpace (n + 1) 2).Point}
    (hu : FirstColumn (transition z)) {a : Root (n + 1) 2} (ha : a ∈ vanU i) :
    crossingRow i a z = 0 := by
  obtain ⟨hP, hr⟩ := mem_vanU.1 ha
  rw [mem_crossingRoots, not_or] at hP
  obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a.row_lt_col)
  rw [crossingRow_of_ne i hP.2, unitRow, if_neg hP.1, hr, ← hc]
  exact hu c

omit hi hS in
/-- The equations of the first column of `X̃` vanish with it. -/
theorem crossingRow_vanX_eq_zero {z : (configurationSpace (n + 1) 2).Point}
    (hX : FirstColumn (framedX z)) {a : Root (n + 1) 2} (ha : a ∈ vanX n) :
    crossingRow i a z = 0 := by
  obtain ⟨hc, hr⟩ := mem_vanX.1 ha
  obtain ⟨c, hcol⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a.row_lt_col)
  rw [crossingRow_of_ne i fun h => by simp [h, crossingRoot] at hc, unitRow, if_pos hc, hr, ← hcol]
  exact hX c

omit hS in
/-- The equations of the block of `u` are its entries. -/
theorem crossingRow_blockU (z : (configurationSpace (n + 1) 2).Point) {a : Root (n + 1) 2}
    (ha : a ∈ blockU n) : crossingRow i a z = transition z a.col a.row := by
  obtain ⟨hc, hr⟩ := mem_blockU.1 ha
  rw [crossingRow_of_ne i fun h => hr ((congrArg Root.row h).trans (crossingRoot_row hi)), unitRow,
    if_neg (by rw [hc]; decide)]

/-- **On the locus the lowering part is the contraction with the block of `u`.** -/
theorem diff_eq_sum_blockU {z : (configurationSpace (n + 1) 2).Point}
    (hu : FirstColumn (transition z)) {A A' : Finset (Root (n + 1) 2)}
    (h : (A' \ crossingRoots i).card + 1 = (A \ crossingRoots i).card) :
    e.repr (X.diff ∅ z (e A)) A' = ∑ b ∈ A ∩ blockU n,
      if A' = A.erase b then Forms.shuffle {b} A' * transition z b.col b.row else 0 := by
  rw [diff_eq_koszulCoeff hS z h, koszulCoeff]
  refine Eq.trans (Finset.sum_subset Finset.inter_subset_left fun b hbA hb => ?_).symm
    (Finset.sum_congr rfl fun b hb => by
      rw [crossingRow_blockU hi z (Finset.mem_inter.1 hb).2])
  split_ifs with he
  · by_cases hP : b ∈ crossingRoots i
    · subst he
      rw [Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem
        (fun hm => (Finset.mem_sdiff.1 hm).2 hP)] at h
      omega
    · rw [crossingRow_vanU_eq_zero hu (((notMem_crossingRoots_iff hi).1 hP).resolve_right
        fun hm => hb (Finset.mem_inter.2 ⟨hbA, hm⟩)), mul_zero]
  · rfl

omit hi in
/-- `G` acts trivially. -/
theorem leftTrivial (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) : X.LeftTrivial := fun g w =>
  LinearMap.congr_fun (f := X.rep ((g, 1, 1) : EquivGroup _ (n + 1) 2)) (g := LinearMap.id)
    (e.ext fun A => by
      rw [← strongIncl_left, hS.rep, Finset.prod_eq_one fun a _ => ?_, mul_one, hχ₀, Units.val_one,
        one_smul, LinearMap.id_apply]
      simp [crossingRowWeight, unitRowWeight]) w

omit hi in
/-- **Where `u` is in the parabolic the part without forms at equal numbers adds one generator,
by the wedge with the dual functions, or removes one.** -/
theorem diff_empty_eq (hX : X.LeftTrivial) {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ parabolicLocus i) {A A' : Finset (Root (n + 1) 2)}
    (hout : (A' \ crossingRoots i).card = (A \ crossingRoots i).card) (h : A.card < A'.card) :
    e.repr (X.diff ∅ z (e A)) A' = ∑ a ∈ crossingRoots i,
      if a ∉ A ∧ A' = insert a A then Forms.shuffle {a} A * stageDual i a z else 0 := by
  have h₁ := Finset.card_sdiff_add_card_inter A (crossingRoots i)
  have h₂ := Finset.card_sdiff_add_card_inter A' (crossingRoots i)
  have hsum : (∑ a ∈ crossingRoots i,
      if a ∉ A ∧ A' = insert a A then Forms.shuffle {a} A * stageDual i a z else 0) ≠ 0 →
      A.card + 1 = A'.card := fun h0 => by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    split_ifs at ha with hh
    · rw [hh.2, Finset.card_insert_of_notMem hh.1]
    · exact absurd rfl ha
  by_cases hc : A.card + 1 = A'.card
  · obtain ⟨a₀, ha₀, hn₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (A ∩ crossingRoots i).card < (A' ∩ crossingRoots i).card by omega)
    obtain ⟨ha₀, hP⟩ := Finset.mem_inter.1 ha₀
    have hn : a₀ ∉ A := fun h' => hn₀ (Finset.mem_inter.2 ⟨h', hP⟩)
    rw [← entry_empty hX, hS.entry_insert hX (hasDualAt_crossing hz) hc hout hP ha₀ hn,
      Finset.sum_eq_single_of_mem a₀ hP fun b _ hb => if_neg fun he => hb ?_]
    · by_cases hA : A' = insert a₀ A
      · rw [if_pos hA, if_pos ⟨hn, hA⟩]
      · rw [if_neg hA, if_neg fun he => hA he.2]
    · rcases Finset.mem_insert.1 (he.2 ▸ ha₀) with h' | h'
      exacts [h'.symm, absurd h' hn]
  · rw [hS.diff_eq_zero ∅ z (by simp only [Finset.card_empty]; omega),
      not_not.1 (fun h0 => hc (hsum h0))]

/-- Without forms and at equal numbers no generator of the block of `u` appears. -/
theorem diff_empty_block_eq_zero (hX : X.LeftTrivial) {z : (configurationSpace (n + 1) 2).Point}
    (hz : z ∈ parabolicLocus i) {A A' : Finset (Root (n + 1) 2)}
    (hA : Disjoint A (blockU n)) (hA' : ¬Disjoint A' (blockU n))
    (hout : (A' \ crossingRoots i).card = (A \ crossingRoots i).card) :
    e.repr (X.diff ∅ z (e A)) A' = 0 := by
  rcases lt_trichotomy A'.card A.card with h | h | h
  · rw [hS.contraction z A A' h, koszulCoeff]
    refine Finset.sum_eq_zero fun a _ => if_neg fun he => hA' ?_
    rw [he]
    exact hA.mono_left (Finset.erase_subset _ _)
  · rw [← entry_empty hX, hS.entry_empty_eq_zero hX z h]
  · rw [diff_empty_eq hS hX hz hout h]
    refine Finset.sum_eq_zero fun a ha => if_neg fun he => hA' ?_
    rw [he.2, Finset.disjoint_insert_left]
    exact ⟨fun hm => (notMem_crossingRoots_iff hi).2 (Or.inr hm) ha, hA⟩

omit hi in
/-- **On the locus the part without forms that removes a generator at equal numbers keeps those of
the first row of `X̃`.** -/
theorem inter_vanX_eq_of_diff_empty_ne_zero {z : (configurationSpace (n + 1) 2).Point}
    (hX : FirstColumn (framedX z)) {A A' : Finset (Root (n + 1) 2)} (hlt : A'.card < A.card)
    (h : e.repr (X.diff ∅ z (e A)) A' ≠ 0) : A' ∩ vanX n = A ∩ vanX n := by
  rw [hS.contraction z A A' hlt, koszulCoeff] at h
  obtain ⟨a, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hne with he
  · rw [he, Finset.erase_inter, Finset.erase_eq_of_notMem fun hm => ?_]
    exact hne (by rw [crossingRow_vanX_eq_zero hX (Finset.mem_inter.1 hm).2, mul_zero])
  · exact absurd rfl hne

omit hi hS in
/-- Where `u` is upper triangular the dual factor of the crossing is zero. -/
theorem crossingDual_eq_zero_of_triangular {z : (configurationSpace (n + 1) 2).Point}
    (hu : ∀ k l, l < k → transition z k l = 0) : crossingDual i z = 0 := by
  refine (crossingDual_eq_zero_iff (fun k l h _ => hu k l h)).2 fun k l hkl => ?_
  have h := framedDifference_apply_of_triangular hu hkl
  rw [framedDifference, Matrix.sub_apply, z.Y_strict 0 k l hkl, zero_sub, neg_eq_zero] at h
  exact h

/-- **Under one root the components into monomials with one more generator of the block of `u`
are a cycle** of the contraction with its entries, above a monomial without any. -/
theorem sum_diff_single_mul_transition_eq_zero (hX : X.LeftTrivial)
    {z : (configurationSpace (n + 1) 2).Point} (hu : FirstColumn (transition z))
    (r : Root (n + 1) 2) {A C : Finset (Root (n + 1) 2)} (hA : Disjoint A (blockU n))
    (hC : (C \ crossingRoots i).card + 1 = (A \ crossingRoots i).card) :
    ∑ b ∈ blockU n \ C,
      Forms.shuffle {b} C * transition z b.col b.row *
        e.repr (X.diff {r} z (e A)) (insert b C) = 0 := by
  classical
  have h := lie_add_sum_entry hX (e := e) r z A C
  have hsd : ∀ {B : Finset (Root (n + 1) 2)}, columnEntry hX e {r} z B C ≠ 0 →
      (B \ crossingRoots i).card ≤ (C \ crossingRoots i).card := fun {B} h0 => by
    by_contra hc
    refine h0 (hS.entry_eq_zero hX {r} z ?_)
    have := Finset.card_sdiff_add_card_inter B (crossingRoots i)
    have := Finset.card_sdiff_add_card_inter C (crossingRoots i)
    simp only [Finset.card_singleton]
    omega
  have hB : ∀ B, columnEntry hX e ∅ z A B * columnEntry hX e {r} z B C = 0 := fun B => by
    by_contra h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h0
    rw [entry_empty hX] at h₁
    have hle := sdiff_add_card_le_of_diff_ne_zero hS h₁
    have := hsd h₂
    simp only [Finset.card_empty] at hle
    refine h₁ ((diff_eq_sum_blockU hi hS hu (by omega)).trans (Finset.sum_eq_zero fun b hb => ?_))
    exact absurd (Finset.mem_inter.1 hb).2
      (Finset.disjoint_left.1 hA (Finset.mem_inter.1 hb).1)
  have hlie : (configurationSpace (n + 1) 2).lie
      (1 : Representation ℂ (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) ℂ) r
        (fun w => columnEntry hX e ∅ w A C) z = 0 := by
    have hreg : (fun w => columnEntry hX e ∅ w A C) ∈ (configurationSpace (n + 1) 2).ring := by
      simp only [entry_empty hX]
      exact regularMaps_complex.1 (linearMap_comp_mem_regularMaps
        ((Finsupp.lapply C).comp e.repr.toLinearMap) (X.homogeneous.regular ∅ (e A)))
    refine (curveDeriv_linearMap (LinearMap.proj z) (curve_mem (ρ := 1)
      (fun v => const_mem_regularMaps v) r (regularMaps_complex.2 hreg))).symm.trans ?_
    refine (congrArg curveDeriv (funext fun t => ?_)).trans (curveDeriv_const (0 : ℂ))
    show columnEntry hX e ∅ ((rootSubgroup r t)⁻¹ • z) A C = 0
    rw [entry_empty hX, diff_eq_sum_blockU hi hS ?_ hC]
    · exact Finset.sum_eq_zero fun b hb => absurd (Finset.mem_inter.1 hb).2
        (Finset.disjoint_left.1 hA (Finset.mem_inter.1 hb).1)
    · rw [transition_smul]
      exact ((firstColumn_borel _).1.mul hu).mul (firstColumn_borel _).2
  rw [hlie, Finset.sum_eq_zero fun B _ => hB B, zero_add, zero_sub, neg_eq_zero] at h
  refine Eq.trans ?_ h
  have hinj : Set.InjOn (fun b => insert b C) ↑(blockU n \ C) := fun b hb b' hb' he => by
    have hm : b ∈ insert b' C :=
      (show insert b C = insert b' C from he) ▸ Finset.mem_insert_self b C
    exact (Finset.mem_insert.1 hm).resolve_right (Finset.mem_sdiff.1 hb).2
  have hexp : ∀ B, (B \ crossingRoots i).card = (C \ crossingRoots i).card + 1 →
      columnEntry hX e ∅ z B C = ∑ b ∈ B ∩ blockU n,
        if C = B.erase b then Forms.shuffle {b} C * transition z b.col b.row else 0 :=
      fun B hB => by
    rw [entry_empty hX, diff_eq_sum_blockU hi hS hu hB.symm]
  rw [← Finset.sum_subset (Finset.subset_univ ((blockU n \ C).image fun b => insert b C))
    fun B _ hB => ?_, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbU, hbC⟩ := Finset.mem_sdiff.1 hb
    have hbP : b ∉ crossingRoots i := (notMem_crossingRoots_iff hi).2 (Or.inr hbU)
    have hc : (insert b C \ crossingRoots i).card = (C \ crossingRoots i).card + 1 := by
      rw [Finset.insert_sdiff_of_notMem _ hbP, Finset.card_insert_of_notMem (by simp [hbC])]
    rw [hexp _ hc, entry_eq hX, Finset.sum_eq_zero (s := (Finset.univ : Finset (Root (n + 1) 2)))
      fun r' _ => ?_, add_zero,
      Finset.sum_eq_single_of_mem b (by simp [hbU]) fun b' hb' hne => if_neg fun he => ?_,
      if_pos (Finset.erase_insert hbC).symm]
    · ring
    · exact hne ((Finset.mem_insert.1 (Finset.mem_inter.1 hb').1).resolve_right
        fun hm => by rw [he, Finset.mem_erase] at hm; exact hm.1 rfl)
    · split_ifs
      · exact by_contra fun h0 => Finset.disjoint_left.1
          ((rootPart_raise hi hS h0).1.disjoint_blockU hi hA) (Finset.mem_insert_self b C) hbU
      · rfl
  · by_contra h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h0
    rw [entry_empty hX] at h₂
    have hle := sdiff_add_card_le_of_diff_ne_zero hS h₂
    simp only [Finset.card_empty] at hle
    have hlow : (A \ crossingRoots i).card ≤ (B \ crossingRoots i).card := by
      by_contra hc
      refine h₁ (hS.entry_eq_zero hX {r} z ?_)
      have := Finset.card_sdiff_add_card_inter A (crossingRoots i)
      have := Finset.card_sdiff_add_card_inter B (crossingRoots i)
      simp only [Finset.card_singleton]
      omega
    rw [← entry_empty hX, hexp B (by omega)] at h₂
    obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
    split_ifs at hne with he
    · obtain ⟨hbB, hbU⟩ := Finset.mem_inter.1 hb
      exact hB (Finset.mem_image.2 ⟨b, Finset.mem_sdiff.2 ⟨hbU, fun hm => by
        rw [he, Finset.mem_erase] at hm
        exact hm.1 rfl⟩, by rw [he, Finset.insert_erase hbB]⟩)
    · exact hne rfl

/-! ### Where the frames are one -/

omit hi hS in
/-- A diagonal element in the group and in both copies. -/
def diagTorus (c : Fin (n + 1) → ℂˣ) : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 :=
  ((borelDiag c : GL (Fin (n + 1)) ℂ), fun _ => c, 1)

omit hi in
/-- **Where the frames are one a root moves the weight of the diagonal by itself.** -/
theorem entry_single_weight (hX : X.LeftTrivial) {z : (configurationSpace (n + 1) 2).Point}
    (hg : z.g = 1) {r : Root (n + 1) 2} {A A' : Finset (Root (n + 1) 2)}
    (hout : (A' \ crossingRoots i).card = (A \ crossingRoots i).card)
    (h : columnEntry hX e {r} z A A' ≠ 0) (c : Fin (n + 1) → ℂˣ) :
    A'.card = A.card ∧ ∏ a ∈ A', crossingRowWeight i a (diagTorus c) =
      rootValue r (diagTorus c) * ∏ a ∈ A, crossingRowWeight i a (diagTorus c) := by
  have h₁ := Finset.card_sdiff_add_card_inter A (crossingRoots i)
  have h₂ := Finset.card_sdiff_add_card_inter A' (crossingRoots i)
  have hδ : A'.card = A.card := by
    by_contra hne
    refine h (hS.entry_eq_zero hX {r} z ?_)
    simp only [Finset.card_singleton]
    omega
  refine ⟨hδ, ?_⟩
  by_cases hr : rootPart e r A A' = 0
  swap
  · exact hS.rootPart_weight hr _
  have hd : e.repr (X.diff {r} z (e A)) A' ≠ 0 := fun h0 => h (by
    rw [entry_eq hX, h0, zero_add]
    exact Finset.sum_eq_zero fun b _ => by
      split_ifs with he
      · rw [← Finset.singleton_injective he, hr]
      · rfl)
  rw [hS.diff_congr (z' := ⟨0, 1, fun _ => 0, fun _ _ _ _ => rfl⟩) (by
    rw [Finset.card_singleton]; omega) (by omega) hg] at hd
  have hw := hS.diff_weight hd (s := diagTorus c) (by
    refine ConfigPoint.ext ((smul_X _ _).trans ?_) (funext fun k => (smul_g _ _ k).trans ?_)
      (funext fun k => (smul_Y _ _ k).trans ?_) <;>
      simp [strongIncl, diagTorus])
  rw [hw, monomialWeight, Finset.prod_singleton]
  simp [rootWeight, rootValue, diagTorus, ← mul_assoc]

omit hi hS in
theorem crossingRowWeight_diagTorus_single (a : Root (n + 1) 2) :
    crossingRowWeight i a (diagTorus (Pi.mulSingle 0 twoUnit)) =
      (if a ∈ vanX n then twoUnit else 1) * if a ∈ vanU i then twoUnit else 1 := by
  by_cases ha : a = crossingRoot i
  · subst ha
    simp [crossingRowWeight, diagTorus, mem_vanX, mem_vanU, mem_crossingRoots, crossingRoot]
  · have hc : (0 : Fin (n + 1)) ≠ a.col :=
      (lt_of_le_of_lt (Fin.zero_le a.row) a.row_lt_col).ne
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;>
      by_cases hr : a.row = 0 <;>
      simp [crossingRowWeight, unitRowWeight, diagTorus, mem_vanX, mem_vanU, mem_crossingRoots,
        ha, h, hr, hc.symm]

/-- **Among monomials without generators of the block of `u` a root lowers the first row of `X̃`
by none and raises it by at most one.** -/
theorem card_vanX_of_entry_single_ne_zero (hX : X.LeftTrivial)
    {z : (configurationSpace (n + 1) 2).Point} (hg : z.g = 1) {r : Root (n + 1) 2}
    {A A' : Finset (Root (n + 1) 2)} (hA : Disjoint A (blockU n)) (hA' : Disjoint A' (blockU n))
    (hout : (A' \ crossingRoots i).card = (A \ crossingRoots i).card)
    (h : columnEntry hX e {r} z A A' ≠ 0) :
    (A' ∩ vanX n).card = (A ∩ vanX n).card + if r.row = 0 then 1 else 0 := by
  have h₁ := card_vanU_add_card_blockU hi A
  have h₂ := card_vanU_add_card_blockU hi A'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hA, Finset.card_empty] at h₁
  rw [Finset.disjoint_iff_inter_eq_empty.1 hA', Finset.card_empty] at h₂
  have hw := (entry_single_weight hS hX hg hout h (Pi.mulSingle 0 twoUnit)).2
  have hr : rootValue r (diagTorus (Pi.mulSingle 0 twoUnit)) =
      twoUnit ^ (if r.row = 0 then 1 else 0 : ℕ) := by
    have hc : (0 : Fin (n + 1)) ≠ r.col :=
      (lt_of_le_of_lt (Fin.zero_le r.row) r.row_lt_col).ne
    by_cases h0 : r.row = 0 <;> simp [rootValue, diagTorus, h0, hc.symm]
  simp only [crossingRowWeight_diagTorus_single, Finset.prod_mul_distrib, prod_ite_mem_pow, hr,
    ← pow_add, twoUnit_pow_inj] at hw
  omega

end Crossing

end OblomkovRozansky.Markov
