/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLattice
import Canon.Lemmas.RootSystem.CartanDet

/-!
# The radical of the commutation exponents for the weight lattice

For a word with roots `γ_r` the difference of the leading exponents of two products of monomials of
the simply connected form is linear in each index.  Modulo an odd `l` prime to the symmetrizers, for
a longest word, its radical is isomorphic to the weight lattice modulo `l`, so it has index
`l ^ (2 N)` in the group of all indices modulo `l`.

## Main definitions

* `CartanDatum.weightPairing`: the pairing of the root lattice with the weight lattice.
* `CartanDatum.rootWeight`: the weight of an element of the root lattice.
* `CartanDatum.weightRadical`: the radical, for integral indices.
* `Uq.weightTwist`: the leading exponent.

## Main results

* `CartanDatum.IsLongestWord.index_weightRadical`: the index is `l ^ (2 N)`.
* `Uq.dckClass_mem_weightRadical_iff`: the classes at which the leading coefficients are symmetric.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The pairing `∑ i, β_i d_i x_i` of an element `∑ β_i α_i` of the root lattice with a weight
`∑ x_i ϖ_i`. -/
def weightPairing : (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℤ :=
  liftAddHom fun i => zmultiplesHom ((I →₀ ℤ) →+ ℤ) ((C.d i : ℤ) • applyAddHom i)

theorem weightPairing_apply (β x : I →₀ ℤ) :
    C.weightPairing β x = β.sum fun i n => n * ((C.d i : ℤ) * x i) := by
  simp [weightPairing, Finsupp.sum, AddMonoidHom.finsetSum_apply]

theorem weightPairing_single_left (i : I) (n : ℤ) (x : I →₀ ℤ) :
    C.weightPairing (single i n) x = n * ((C.d i : ℤ) * x i) := by
  rw [weightPairing_apply, sum_single_index (zero_mul _)]

theorem weightPairing_single_right (β : I →₀ ℤ) (i : I) (n : ℤ) :
    C.weightPairing β (single i n) = β i * ((C.d i : ℤ) * n) := by
  classical
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β β' h h' => rw [map_add, AddMonoidHom.add_apply, h, h', Finsupp.add_apply, add_mul]
  | single j m =>
    rw [weightPairing_single_left]
    by_cases h : i = j
    · subst h
      simp
    · simp [single_eq_of_ne h, single_eq_of_ne' h]

/-- The triangular system solved by the coordinates of a weight:
`d_r x_r + ∑_{s < r} (γ_r, γ_s) x_s = (γ_r, x)`, where `x_s` is the coordinate at the `s`-th
letter. -/
theorem weightPairing_wordRoot (u : List I) (x : I →₀ ℤ) (r : Fin u.length) :
    (C.d (u.get r) : ℤ) * x (u.get r) +
        ∑ s, (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * x (u.get s) else 0) =
      C.weightPairing (C.wordRoot u r) x := by
  induction u with
  | nil => exact r.elim0
  | cons i u ih =>
    have h0 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 := C.wordRoot_zero i u
    change Fin (u.length + 1) at r
    show _ + ∑ s : Fin (u.length + 1), _ = _
    cases r using Fin.cases with
    | zero =>
      rw [h0, weightPairing_single_left, one_mul, Finset.sum_eq_zero, add_zero]
      · rfl
      · exact fun s _ => if_neg (Fin.not_lt_zero s)
    | succ r =>
      have hneg : C.latticeForm (C.rootLatticeReflection i (C.wordRoot u r)) (single i 1) =
          -C.latticeForm (C.wordRoot u r) (single i 1) := by
        have h := C.latticeForm_rootLatticeReflection i (C.wordRoot u r) (single i 1)
        rw [rootLatticeReflection_single_self, single_neg, map_neg] at h
        linarith
      rw [Fin.sum_univ_succ, if_pos (Fin.succ_pos r)]
      simp only [Fin.succ_lt_succ_iff, h0, wordRoot_cons_succ, latticeForm_rootLatticeReflection,
        hneg, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_zero,
        List.getElem_cons_zero]
      have h := ih r
      simp only [List.get_eq_getElem] at h
      rw [rootLatticeReflection_apply C i, map_sub, AddMonoidHom.sub_apply,
        weightPairing_single_left, latticeForm_single_right]
      linear_combination h

/-- The radical of the commutation exponents for the weight lattice: the conditions at the three
families of indices. -/
def weightRadical (l : ℕ) (u : List I) :
    AddSubgroup ((Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ)) where
  carrier := {p | (∀ r, (l : ℤ) ∣ C.wordSkew u r p.1 - C.weightPairing (C.wordRoot u r) p.2.1) ∧
    (∀ r, (l : ℤ) ∣ C.wordSkew u r p.2.2 + C.weightPairing (C.wordRoot u r) p.2.1) ∧
    ∀ ν, (l : ℤ) ∣ C.weightPairing (C.wordCombination u p.1 - C.wordCombination u p.2.2) ν}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm]
      exact dvd_add (hp.1 r) (hq.1 r)
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
      exact dvd_add (hp.2.1 r) (hq.2.1 r)
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm, AddMonoidHom.add_apply]
      exact dvd_add (hp.2.2 ν) (hq.2.2 ν)
  neg_mem' {p} hp := by
    refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
    · simp only [Prod.fst_neg, Prod.snd_neg, map_neg, ← neg_sub']
      exact (hp.1 r).neg_right
    · simp only [Prod.fst_neg, Prod.snd_neg, map_neg, ← neg_add]
      exact (hp.2.1 r).neg_right
    · simp only [Prod.fst_neg, Prod.snd_neg, map_neg, ← neg_sub', AddMonoidHom.neg_apply]
      exact (hp.2.2 ν).neg_right

variable {l : ℕ}

/-- Indices equal modulo `l` lie in the radical together. -/
theorem mem_weightRadical_iff_of_modReduce_eq {u : List I}
    {p q : (Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ)}
    (h : modReduce l u p = modReduce l u q) :
    p ∈ C.weightRadical l u ↔ q ∈ C.weightRadical l u := by
  suffices H : ∀ p, modReduce l u p = 0 → p ∈ C.weightRadical l u by
    have := H (p - q) (by rw [map_sub, h, sub_self])
    exact ⟨fun hp => by simpa using sub_mem hp this, fun hq => by simpa using add_mem this hq⟩
  intro p hp
  obtain ⟨z, rfl⟩ : ∃ z, p = (l : ℤ) • z := by
    have key : ∀ n : ℤ, (n : ZMod l) = 0 → n = (l : ℤ) * (n / (l : ℤ)) := fun n hn =>
      (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd n l).1 hn)).symm
    refine ⟨(fun r => p.1 r / l, p.2.1.mapRange (· / (l : ℤ)) (Int.zero_ediv _),
      fun r => p.2.2 r / l), Prod.ext (funext fun r => ?_) (Prod.ext (Finsupp.ext fun i => ?_)
        (funext fun r => ?_))⟩
    · exact key _ (congrFun (congrArg Prod.fst hp) r)
    · exact key _ (congrFun (congrArg (fun t => t.2.1) hp) i)
    · exact key _ (congrFun (congrArg (fun t => t.2.2) hp) r)
  refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, ← zsmul_sub,
      AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_add] <;>
    exact dvd_mul_right _ _

section Fintype

variable [Fintype I]

/-- The weight of an element of the root lattice. -/
def rootWeight : (I →₀ ℤ) →+ (I →₀ ℤ) where
  toFun β := equivFunOnFinite.symm fun i => C.simpleCoroot i β
  map_zero' := by
    ext
    simp
  map_add' β β' := by
    ext
    simp

theorem rootWeight_apply (β : I →₀ ℤ) (i : I) : C.rootWeight β i = C.simpleCoroot i β :=
  rfl

/-- The pairing with an element of the root lattice is the form. -/
theorem weightPairing_rootWeight (β μ : I →₀ ℤ) :
    C.weightPairing β (C.rootWeight μ) = C.latticeForm β μ := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β β' h h' => rw [map_add, AddMonoidHom.add_apply, h, h', map_add, AddMonoidHom.add_apply]
  | single j m => rw [weightPairing_single_left, latticeForm_single_left, rootWeight_apply]

omit [Fintype I] in
/-- The antisymmetrised form of the coordinates of a weight `x` is `2 (γ_r, x) - (γ_r, x - w x)`. -/
theorem wordSkew_weight (u : List I) (x : I →₀ ℤ) (r : Fin u.length) :
    C.wordSkew u r (fun s => x (u.get s)) = 2 * C.weightPairing (C.wordRoot u r) x -
      C.latticeForm (C.wordRoot u r) (C.wordCombination u fun s => x (u.get s)) := by
  rw [← C.weightPairing_wordRoot]
  exact eq_sub_of_add_eq (C.wordSkew_add_latticeForm u r fun s => x (u.get s))

variable {C}

/-- For a longest word `w` the element `x - w x` of the root lattice goes to its opposite. -/
theorem IsLongestWord.wordProd_wordCombination {u : List I} (hu : C.IsLongestWord u) (x : I →₀ ℤ) :
    C.wordProd u (C.wordCombination u fun s => x (u.get s)) =
      -C.wordCombination u fun s => x (u.get s) := by
  classical
  have hN := (IsLongestWord.isFiniteType C hu).det_cartan_pos.ne'
  set β : I →₀ ℤ := equivFunOnFinite.symm (C.cartan.adjugate.mulVec x)
  have hβ : ∀ i, C.simpleCoroot i β = C.cartan.det * x i := fun i => by
    have h := congrFun (Matrix.mulVec_mulVec (x : I → ℤ) C.cartan C.cartan.adjugate) i
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    rw [simpleCoroot_eq_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    exact mul_comm _ _
  have h₁ := C.sum_simpleCoroot_smul_wordRoot u β
  have h₂ : ∑ r, C.simpleCoroot (u.get r) β • C.wordRoot u r =
      C.cartan.det • C.wordCombination u fun s => x (u.get s) := by
    rw [wordCombination_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [hβ, mul_smul]
  refine smul_right_injective _ hN ?_
  simp only
  rw [← map_zsmul, smul_neg, ← h₂, h₁, map_sub, IsLongestWord.wordProd_wordProd C hu, neg_sub]

variable {l : ℕ} (hl : Odd l) (hd : ∀ i, l.Coprime (C.d i))

include hd in
/-- An element of the radical is known by the weight `x + ∑ a_r γ_r` modulo `l`. -/
theorem modReduce_eq_zero_of_mem (hl : Odd l) {u : List I} {a b : Fin u.length → ℤ} {x : I →₀ ℤ}
    (hp : (a, x, b) ∈ C.weightRadical l u)
    (h : modLattice l (x + C.rootWeight (C.wordCombination u a)) = 0) :
    modReduce l u (a, x, b) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  have h2 : IsCoprime (l : ℤ) 2 := Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hl)
  have hzero : ∀ n : ℤ, (l : ℤ) ∣ n ↔ (n : ZMod l) = 0 := fun n =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd n l).symm
  -- the exponents are known by the weight
  have key : ∀ (c : Fin u.length → ℤ) (y : I →₀ ℤ),
      (∀ r, (l : ℤ) ∣ C.wordSkew u r c - C.weightPairing (C.wordRoot u r) y) →
        modLattice l (y + C.rootWeight (C.wordCombination u c)) = 0 → ∀ r, (l : ℤ) ∣ c r := by
    intro c y hc hy
    refine C.dvd_of_triangular hd u c fun r => h2.dvd_of_dvd_mul_left ?_
    have hy' : (l : ℤ) ∣ C.weightPairing (C.wordRoot u r)
        (y + C.rootWeight (C.wordCombination u c)) := by
      rw [weightPairing_apply]
      exact Finset.dvd_sum fun i _ => (((hzero _).2 (congrFun hy i)).mul_left _).mul_left _
    rw [map_add, weightPairing_rootWeight] at hy'
    rw [← C.wordSkew_add_latticeForm]
    exact (dvd_add (hc r) hy').trans (dvd_of_eq (by ring))
  have ha := key a x h₁ h
  have hA : ∀ c : Fin u.length → ℤ, (∀ r, (l : ℤ) ∣ c r) →
      ∀ i, (l : ℤ) ∣ C.wordCombination u c i := fun c hc i => by
    rw [wordCombination_apply, Finsupp.finsetSum_apply]
    exact Finset.dvd_sum fun r _ => (hc r).mul_right _
  have hw : ∀ β : I →₀ ℤ, (∀ i, (l : ℤ) ∣ β i) → modLattice l (C.rootWeight β) = 0 :=
    fun β hβ => funext fun i => (hzero _).1 (by
      rw [rootWeight_apply, simpleCoroot_eq_sum]
      exact Finset.dvd_sum fun j _ => (hβ j).mul_right _)
  have hx : modLattice l x = 0 := by rwa [map_add, hw _ (hA a ha), add_zero] at h
  have hB : ∀ i, (l : ℤ) ∣ C.wordCombination u b i := fun i => by
    have h := h₃ (single i 1)
    rw [weightPairing_single_right, mul_one] at h
    have h := (Nat.isCoprime_iff_coprime.2 (hd i)).dvd_of_dvd_mul_right h
    rw [Finsupp.sub_apply] at h
    exact (dvd_sub_right (hA a ha i)).1 h
  have hb := key b (-x) (fun r => by rw [map_neg, sub_neg_eq_add]; exact h₂ r) (by
    rw [map_add, map_neg, hx, hw _ hB, neg_zero, add_zero])
  exact Prod.ext (funext fun r => (hzero _).1 (ha r)) (Prod.ext hx
    (funext fun r => (hzero _).1 (hb r)))

/-- For a longest word every weight modulo `l` comes from the radical. -/
theorem IsLongestWord.exists_mem_weightRadical (hl : Odd l) {u : List I} (hu : C.IsLongestWord u)
    (y : I →₀ ℤ) :
    ∃ p ∈ C.weightRadical l u, p.2.1 + C.rootWeight (C.wordCombination u p.1) = y := by
  obtain ⟨h, hh⟩ : ∃ h : ℤ, (l : ℤ) ∣ 2 * h - 1 := by
    obtain ⟨m, hm⟩ := hl
    exact ⟨m + 1, 1, by rw [hm]; push_cast; ring⟩
  set δ : (I →₀ ℤ) → (I →₀ ℤ) := fun z => C.wordCombination u fun s => z (u.get s) with hδ
  have hsmul : ∀ (c : ℤ) (z : I →₀ ℤ), δ (c • z) = c • δ z := fun c z => by
    rw [hδ, ← map_zsmul]
    rfl
  have hsub : ∀ z z' : I →₀ ℤ, δ (z - z') = δ z - δ z' := fun z z' => by
    rw [hδ, ← map_sub]
    rfl
  have hroot : ∀ z, δ (C.rootWeight (δ z)) = 2 • δ z := fun z => by
    have h := C.sum_simpleCoroot_smul_wordRoot u (δ z)
    rw [IsLongestWord.wordProd_wordCombination hu, sub_neg_eq_add, ← two_nsmul] at h
    exact h
  set x : I →₀ ℤ := y - C.rootWeight (δ (h • y))
  set z : I →₀ ℤ := C.rootWeight (δ (h • y)) - x with hz
  have hAB : δ (h • y) - δ (h • z) = ((2 * h - 1) * (-2 * h)) • δ y := by
    rw [hz, hsmul h (_ - _), hsub, hsub, hroot, hsmul]
    module
  refine ⟨(fun s => (h • y) (u.get s), x, fun s => (h • z) (u.get s)),
    ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩, sub_add_cancel _ _⟩
  · rw [wordSkew_weight]
    refine hh.trans ⟨C.weightPairing (C.wordRoot u r) y, ?_⟩
    simp only [x, map_sub, weightPairing_rootWeight, map_zsmul, smul_eq_mul]
    ring
  · have hx : x = C.rootWeight (δ (h • y)) - z := (sub_sub_cancel _ _).symm
    have hAB := congrArg (C.latticeForm (C.wordRoot u r)) hAB
    rw [map_sub, map_zsmul, smul_eq_mul] at hAB
    rw [wordSkew_weight]
    refine hh.trans ⟨C.weightPairing (C.wordRoot u r) z -
      2 * h * C.latticeForm (C.wordRoot u r) (δ y), ?_⟩
    simp only [hx, map_sub, weightPairing_rootWeight, map_zsmul, smul_eq_mul]
    linear_combination hAB
  · show (l : ℤ) ∣ C.weightPairing (δ (h • y) - δ (h • z)) ν
    rw [hAB, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
    exact (hh.mul_right _).mul_right _

include hl hd in
/-- **The index of the radical of a longest word is `l ^ (2 N)`**, for the weight lattice. -/
theorem IsLongestWord.index_weightRadical [NeZero l] {u : List I} (hu : C.IsLongestWord u) :
    ((C.weightRadical l u).map (modReduce l u)).index = l ^ (2 * u.length) := by
  let Ψ : (Fin u.length → ZMod l) × (I → ZMod l) × (Fin u.length → ZMod l) →+ (I → ZMod l) :=
    { toFun := fun t => t.2.1 + ∑ r, t.1 r • modLattice l (C.rootWeight (C.wordRoot u r))
      map_zero' := by simp
      map_add' := fun t t' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _ }
  have hΨ : ∀ p, Ψ (modReduce l u p) =
      modLattice l (p.2.1 + C.rootWeight (C.wordCombination u p.1)) := fun p => by
    have h : modLattice l (C.rootWeight (C.wordCombination u p.1)) =
        ∑ r, (p.1 r : ZMod l) • modLattice l (C.rootWeight (C.wordRoot u r)) := by
      rw [wordCombination_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
    rw [map_add, h]
    rfl
  have hbij : Function.Bijective
      (Ψ.comp ((C.weightRadical l u).map (modReduce l u)).subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun t => ?_⟩
    · rintro ⟨_, ⟨a, x, b⟩, hp, rfl⟩ h
      have h : Ψ (modReduce l u (a, x, b)) = 0 := h
      rw [hΨ] at h
      exact Subtype.ext (modReduce_eq_zero_of_mem hd hl hp h)
    · obtain ⟨p, hp, h⟩ := hu.exists_mem_weightRadical hl
        (equivFunOnFinite.symm fun i => ((t i).val : ℤ))
      refine ⟨⟨_, p, hp, rfl⟩, (hΨ p).trans ?_⟩
      rw [h]
      ext i
      simp [modLattice]
  have h := AddSubgroup.card_mul_index ((C.weightRadical l u).map (modReduce l u))
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card,
    show l ^ u.length * (l ^ Fintype.card I * l ^ u.length) =
      l ^ Fintype.card I * l ^ (2 * u.length) by rw [two_mul, pow_add]; ring] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos l) _) h

end Fintype

end CartanDatum

namespace Uq

universe v

variable {I : Type*} {C : CartanDatum I}

variable (C) in
/-- The exponent of the parameter in the leading coefficient of a product of two monomials of the
simply connected form. -/
def weightTwist (u : List I)
    (p p' : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) : ℤ :=
  C.wordTwist u p.1 p'.1 + C.wordTwist u p.2.2 p'.2.2 +
    C.weightPairing (C.wordWeight u p'.2.2 - C.wordWeight u p'.1) p.2.1

/-- The antisymmetrised leading exponent. -/
theorem weightTwist_sub_weightTwist (u : List I) (a a' b b' : Fin u.length → ℕ) (x x' : I →₀ ℤ) :
    weightTwist C u (a, x, b) (a', x', b') - weightTwist C u (a', x', b') (a, x, b) =
      ∑ r, (a' r : ℤ) * (C.wordSkew u r (fun s => (a s : ℤ)) -
          C.weightPairing (C.wordRoot u r) x) +
      ∑ r, (b' r : ℤ) * (C.wordSkew u r (fun s => (b s : ℤ)) +
          C.weightPairing (C.wordRoot u r) x) +
      C.weightPairing (C.wordCombination u (fun s => (a s : ℤ)) -
          C.wordCombination u fun s => (b s : ℤ)) x' := by
  have hL : ∀ c : Fin u.length → ℕ, C.weightPairing (C.wordWeight u c) x =
      ∑ r, (c r : ℤ) * C.weightPairing (C.wordRoot u r) x := fun c => by
    rw [CartanDatum.wordWeight_apply, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun r _ => by simp [map_nsmul]
  simp only [weightTwist, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← wordTwist_sub_wordTwist, ← hL, CartanDatum.wordCombination_natCast, map_sub,
    AddMonoidHom.sub_apply]
  ring

/-- The radical is where the leading exponents are symmetric modulo `l`. -/
theorem mem_weightRadical_iff {l : ℕ} (u : List I)
    (p : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) :
    intIndex u p ∈ C.weightRadical l u ↔
      ∀ p', (l : ℤ) ∣ weightTwist C u p p' - weightTwist C u p' p := by
  classical
  obtain ⟨a, x, b⟩ := p
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨a', x', b'⟩
    rw [weightTwist_sub_weightTwist]
    exact dvd_add (dvd_add (Finset.dvd_sum fun r _ => (h1 r).mul_left _)
      (Finset.dvd_sum fun r _ => (h2 r).mul_left _)) (h3 x')
  · intro h
    refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
    · have h1 := h (Pi.single r 1, 0, 0)
      rw [weightTwist_sub_weightTwist] at h1
      simpa [intIndex, Pi.single_apply] using h1
    · have h1 := h (0, 0, Pi.single r 1)
      rw [weightTwist_sub_weightTwist] at h1
      simpa [intIndex, Pi.single_apply] using h1
    · have h1 := h (0, ν, 0)
      rw [weightTwist_sub_weightTwist] at h1
      simpa [intIndex] using h1

/-- **The classes at which the leading coefficients are symmetric** are those of the radical. -/
theorem dckClass_mem_weightRadical_iff {k : Type v} [Field k] {ζ : kˣ} {l : ℕ}
    (hζ : IsPrimitiveRoot (ζ : k) l) (w : List I)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    dckClass l w p ∈ (C.weightRadical l w).map (CartanDatum.modReduce l w) ↔
      ∀ p', ((ζ ^ weightTwist C w p p' : kˣ) : k) = ((ζ ^ weightTwist C w p' p : kˣ) : k) := by
  have hmem : dckClass l w p ∈ (C.weightRadical l w).map (CartanDatum.modReduce l w) ↔
      intIndex w p ∈ C.weightRadical l w :=
    ⟨fun ⟨_, hq, e⟩ => (C.mem_weightRadical_iff_of_modReduce_eq e).1 hq, fun h => ⟨_, h, rfl⟩⟩
  rw [hmem, mem_weightRadical_iff]
  refine forall_congr' fun p' => ?_
  rw [← (IsPrimitiveRoot.coe_units_iff.1 hζ).zpow_eq_one_iff_dvd, Units.val_inj, zpow_sub,
    mul_inv_eq_one]

end Uq

end QuantumGroup
