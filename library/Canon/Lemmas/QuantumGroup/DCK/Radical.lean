/-
The radical modulo `l` of the commutation exponents of the PBW monomials.
-/
import Canon.Lemmas.QuantumGroup.DCK.Straightening
import Canon.Lemmas.RootSystem.WordRootOrder
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# The radical of the commutation exponents

For a word with roots `γ_r` the difference of the leading exponents of `M_p M_q` and `M_q M_p` is
linear in each index.  Modulo an odd `l` prime to the symmetrizers, for a longest word, its
radical is isomorphic to the root lattice modulo `l`, so it has `l ^ |I|` elements and index
`l ^ (2 N)` in the group of all indices modulo `l`.

## Main definitions

* `CartanDatum.wordCombination`: `∑ a_r γ_r` for integral exponents.
* `CartanDatum.wordSkew`: the antisymmetrised form of the roots.
* `CartanDatum.dckRadical`: the radical, for integral indices.
* `CartanDatum.modReduce`: reduction of an integral index modulo `l`.

## Main results

* `Uq.mem_dckRadical_iff`: membership of a natural index in the radical.
* `CartanDatum.index_dckRadical`: the index is `l ^ (2 N)`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The combination `∑ r, a r • γ_r` of the roots of a word with integral coefficients. -/
def wordCombination (u : List I) : (Fin u.length → ℤ) →+ (I →₀ ℤ) where
  toFun a := ∑ r, a r • C.wordRoot u r
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

/-- The combination of the roots, unfolded. -/
theorem wordCombination_apply (u : List I) (a : Fin u.length → ℤ) :
    C.wordCombination u a = ∑ r, a r • C.wordRoot u r := rfl

/-- On natural exponents the combination is the degree. -/
theorem wordCombination_natCast (u : List I) (a : Fin u.length → ℕ) :
    C.wordCombination u (fun r => (a r : ℤ)) = C.wordWeight u a := by
  rw [wordCombination_apply, wordWeight_apply]
  exact Finset.sum_congr rfl fun r _ => natCast_zsmul _ _

/-- The antisymmetrised form `∑_{s < r} (γ_r, γ_s) a_s - ∑_{r < s} (γ_r, γ_s) a_s`. -/
def wordSkew (u : List I) (r : Fin u.length) : (Fin u.length → ℤ) →+ ℤ where
  toFun a := ∑ s, if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s
    else if r < s then -(C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s) else 0
  map_zero' := by simp
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply]
    split_ifs <;> ring

/-- The form, unfolded. -/
theorem wordSkew_apply (u : List I) (r : Fin u.length) (a : Fin u.length → ℤ) :
    C.wordSkew u r a = ∑ s, if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s
      else if r < s then -(C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s) else 0 := rfl

/-- The lattice form pairs the roots of a word with their own squares `2 d`. -/
theorem latticeForm_wordRoot_self (u : List I) (r : Fin u.length) :
    C.latticeForm (C.wordRoot u r) (C.wordRoot u r) = 2 * C.d (u.get r) := by
  rw [show C.wordRoot u r = C.wordProd (u.take r) (single (u.get r) 1) from rfl,
    latticeForm_wordProd, latticeForm_single_single, C.cartan_diag]
  ring

/-- The roots weighted by the coroot values of `ν` sum to `ν - w ν`. -/
theorem sum_simpleCoroot_smul_wordRoot (u : List I) (ν : I →₀ ℤ) :
    ∑ r, C.simpleCoroot (u.get r) ν • C.wordRoot u r = ν - C.wordProd u ν := by
  induction u generalizing ν with
  | nil => simp
  | cons i u ih =>
    show ∑ r : Fin (u.length + 1), C.simpleCoroot ((i :: u).get r) ν • C.wordRoot (i :: u) r = _
    rw [Fin.sum_univ_succ, wordProd_cons, AddMonoidHom.comp_apply]
    have h0 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 := C.wordRoot_zero i u
    simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_zero,
      List.getElem_cons_zero, h0, wordRoot_cons_succ, ← map_zsmul, ← map_sum]
    have h := ih ν
    simp only [List.get_eq_getElem] at h
    rw [h, map_sub, rootLatticeReflection_apply C i ν, smul_single', mul_one]
    abel

/-- The triangular system solved by the coroot values:
`d_r g_r + ∑_{s < r} (γ_r, γ_s) g_s = (γ_r, ν)` for `g_s = ⟨ν, α_{i_s}^∨⟩`. -/
theorem simpleCoroot_triangular (u : List I) (ν : I →₀ ℤ) (r : Fin u.length) :
    (C.d (u.get r) : ℤ) * C.simpleCoroot (u.get r) ν +
        ∑ s, (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) *
          C.simpleCoroot (u.get s) ν else 0) =
      C.latticeForm (C.wordRoot u r) ν := by
  induction u generalizing ν with
  | nil => exact r.elim0
  | cons i u ih =>
    have h0 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 := C.wordRoot_zero i u
    change Fin (u.length + 1) at r
    show _ + ∑ s : Fin (u.length + 1), _ = _
    cases r using Fin.cases with
    | zero =>
      rw [h0, latticeForm_single_left, one_mul, Finset.sum_eq_zero, add_zero]
      · rfl
      · exact fun s _ => if_neg (Fin.not_lt_zero s)
    | succ r =>
      have hneg : C.latticeForm (C.rootLatticeReflection i (C.wordRoot u r)) (single i 1) =
          -C.latticeForm (C.wordRoot u r) (single i 1) := by
        have h := C.latticeForm_rootLatticeReflection i (C.wordRoot u r) (single i 1)
        rw [rootLatticeReflection_single_self, single_neg, map_neg] at h
        linarith
      have hinv : C.latticeForm (C.rootLatticeReflection i (C.wordRoot u r)) ν =
          C.latticeForm (C.wordRoot u r) (C.rootLatticeReflection i ν) := by
        rw [← C.latticeForm_rootLatticeReflection i (C.wordRoot u r),
          ← AddMonoidHom.comp_apply (C.rootLatticeReflection i) (C.rootLatticeReflection i),
          rootLatticeReflection_comp_self, AddMonoidHom.id_apply]
      rw [Fin.sum_univ_succ, if_pos (Fin.succ_pos r)]
      simp only [Fin.succ_lt_succ_iff, h0, wordRoot_cons_succ, latticeForm_rootLatticeReflection,
        hneg, hinv, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_zero,
        List.getElem_cons_zero]
      have h := ih ν r
      simp only [List.get_eq_getElem] at h
      rw [rootLatticeReflection_apply C i ν, map_sub, latticeForm_single_right]
      rw [latticeForm_single_right] at *
      linear_combination h

/-- The skew form completed by the symmetric one is twice the triangular system. -/
theorem wordSkew_add_latticeForm (u : List I) (r : Fin u.length) (a : Fin u.length → ℤ) :
    C.wordSkew u r a + C.latticeForm (C.wordRoot u r) (C.wordCombination u a) =
      2 * ((C.d (u.get r) : ℤ) * a r +
        ∑ s, if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s else 0) := by
  classical
  rw [wordSkew_apply, wordCombination_apply, map_sum, mul_add, Finset.mul_sum]
  have e : ∀ s, (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s
      else if r < s then -(C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s) else 0) +
      C.latticeForm (C.wordRoot u r) (a s • C.wordRoot u s) =
      (if s = r then 2 * ((C.d (u.get r) : ℤ) * a r) else 0) +
      2 * if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s else 0 := by
    intro s
    rw [map_zsmul, smul_eq_mul]
    rcases lt_trichotomy s r with h | rfl | h
    · rw [if_pos h, if_neg h.ne, if_pos h]
      ring
    · rw [if_neg (lt_irrefl s), if_neg (lt_irrefl s), if_pos rfl, if_neg (lt_irrefl s),
        latticeForm_wordRoot_self]
      ring
    · rw [if_neg h.not_gt, if_pos h, if_neg h.ne', if_neg h.not_gt]
      ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]

variable (l : ℕ)

/-- The reduction of a lattice element modulo `l`. -/
def modLattice : (I →₀ ℤ) →+ (I → ZMod l) where
  toFun x i := (x i : ZMod l)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Reduction of an integral index modulo `l`. -/
def modReduce (u : List I) : (Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ) →+
    (Fin u.length → ZMod l) × (I → ZMod l) × (Fin u.length → ZMod l) where
  toFun p := (fun r => (p.1 r : ZMod l), modLattice l p.2.1, fun r => (p.2.2 r : ZMod l))
  map_zero' := by simp; rfl
  map_add' p p' := by
    ext <;> simp

/-- The radical of the commutation exponents: the conditions at the three families of indices. -/
def dckRadical (u : List I) :
    AddSubgroup ((Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ)) where
  carrier := {p | (∀ r, (l : ℤ) ∣ C.wordSkew u r p.1 - C.latticeForm (C.wordRoot u r) p.2.1) ∧
    (∀ r, (l : ℤ) ∣ C.wordSkew u r p.2.2 + C.latticeForm (C.wordRoot u r) p.2.1) ∧
    ∀ ν, (l : ℤ) ∣ C.latticeForm (C.wordCombination u p.1 - C.wordCombination u p.2.2) ν}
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

variable {l}

/-- Lattice elements equal modulo `l` differ by a multiple of `l`. -/
theorem exists_eq_add_smul_of_modLattice_eq {x y : I →₀ ℤ}
    (h : modLattice l x = modLattice l y) : ∃ z, x = y + (l : ℤ) • z := by
  refine ⟨(x - y).mapRange (fun n => n / (l : ℤ)) (Int.zero_ediv _), ?_⟩
  ext i
  have h1 : ((x i : ℤ) : ZMod l) = (y i : ZMod l) := congrFun h i
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  simp [Int.mul_ediv_cancel' h1]

/-- An additive map keeps equality modulo `l`. -/
theorem modLattice_map_eq (f : (I →₀ ℤ) →+ (I →₀ ℤ)) {x y : I →₀ ℤ}
    (h : modLattice l x = modLattice l y) : modLattice l (f x) = modLattice l (f y) := by
  obtain ⟨z, rfl⟩ := exists_eq_add_smul_of_modLattice_eq h
  ext i
  simp [modLattice]

/-- The coroot values only depend on the class modulo `l`. -/
theorem intCast_simpleCoroot_eq (i : I) {x y : I →₀ ℤ} (h : modLattice l x = modLattice l y) :
    ((C.simpleCoroot i x : ℤ) : ZMod l) = (C.simpleCoroot i y : ZMod l) := by
  obtain ⟨z, rfl⟩ := exists_eq_add_smul_of_modLattice_eq h
  simp

/-- Indices equal modulo `l` lie in the radical together. -/
theorem mem_dckRadical_iff_of_modReduce_eq {u : List I}
    {p q : (Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ)}
    (h : modReduce l u p = modReduce l u q) : p ∈ C.dckRadical l u ↔ q ∈ C.dckRadical l u := by
  suffices H : ∀ p q, modReduce l u p = modReduce l u q → q ∈ C.dckRadical l u →
      p ∈ C.dckRadical l u from ⟨H q p h.symm, H p q h⟩
  intro p q h hq
  obtain ⟨z, hz⟩ : ∃ z, p = q + (l : ℤ) • z := by
    obtain ⟨z₂, hz₂⟩ := exists_eq_add_smul_of_modLattice_eq (congrArg (fun t => t.2.1) h)
    refine ⟨(fun r => (p.1 r - q.1 r) / l, z₂, fun r => (p.2.2 r - q.2.2 r) / l), ?_⟩
    have h1 : ∀ {n : ℕ} {a b : Fin n → ℤ},
        (fun r => (a r : ZMod l)) = (fun r => (b r : ZMod l)) →
        a = b + (l : ℤ) • fun r => (a r - b r) / (l : ℤ) := by
      intro n a b hab
      funext r
      have := congrFun hab r
      rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      simp [Int.mul_ediv_cancel' this]
    exact Prod.ext (h1 (congrArg Prod.fst h))
      (Prod.ext hz₂ (h1 (congrArg (fun t => t.2.2) h)))
  rw [hz]
  refine add_mem hq ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, ← zsmul_sub,
      AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_add] <;>
    exact dvd_mul_right _ _

variable [Fintype I] (hl : Odd l) (hd : ∀ i, l.Coprime (C.d i))

include hd in
omit [Fintype I] in
/-- The triangular system has only the zero solution modulo `l`. -/
theorem dvd_of_triangular (u : List I) (x : Fin u.length → ℤ)
    (hx : ∀ r, (l : ℤ) ∣ (C.d (u.get r) : ℤ) * x r +
      ∑ s, if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * x s else 0) :
    ∀ r, (l : ℤ) ∣ x r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    have h1 : (l : ℤ) ∣ ∑ s,
        if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * x s else 0 :=
      Finset.dvd_sum fun s _ => by
        split_ifs with hs
        · exact (ih s hs).mul_left _
        · exact dvd_zero _
    have h2 := (dvd_add_left h1).mp (hx r)
    exact (Nat.isCoprime_iff_coprime.mpr (hd (u.get r))).dvd_of_dvd_mul_left h2

omit [Fintype I] in
include hd in
/-- The solutions of one half of the radical conditions: `2 a ≡ g (ν + wt a)`, and
`wt a + w (wt a) ≡ ν - w ν`. -/
theorem two_mul_eq_simpleCoroot {u : List I} {a : Fin u.length → ℤ} {ν : I →₀ ℤ}
    (h : ∀ r, (l : ℤ) ∣ C.wordSkew u r a - C.latticeForm (C.wordRoot u r) ν) :
    (∀ r, (l : ℤ) ∣ 2 * a r - C.simpleCoroot (u.get r) (ν + C.wordCombination u a)) ∧
      modLattice l (C.wordCombination u a + C.wordProd u (C.wordCombination u a)) =
        modLattice l (ν - C.wordProd u ν) := by
  set A := C.wordCombination u a with hA
  set g : Fin u.length → ℤ := fun r => C.simpleCoroot (u.get r) (ν + A) with hg
  have h1 : ∀ r, (l : ℤ) ∣ 2 * a r - g r := by
    refine C.dvd_of_triangular hd u (fun r => 2 * a r - g r) fun r => ?_
    have e : (C.d (u.get r) : ℤ) * (2 * a r - g r) + ∑ s,
        (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * (2 * a s - g s) else 0) =
        C.wordSkew u r a - C.latticeForm (C.wordRoot u r) ν := by
      have e1 := C.wordSkew_add_latticeForm u r a
      have e2 := C.simpleCoroot_triangular u (ν + A) r
      rw [map_add (C.latticeForm (C.wordRoot u r)), ← hA] at *
      have e3 : ∀ s, (if s < r then
            C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * (2 * a s - g s) else 0) =
          2 * (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * a s else 0) -
            if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) * g s else 0 := fun s => by
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun s _ => e3 s, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [hg]
      linear_combination -e1 - e2
    rw [e]
    exact h r
  refine ⟨h1, ?_⟩
  have h2 : modLattice l (2 • A) = modLattice l (ν + A - C.wordProd u (ν + A)) := by
    rw [← C.sum_simpleCoroot_smul_wordRoot, hA, wordCombination_apply, Finset.smul_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext i
    have hr : ((C.simpleCoroot (u.get r) (ν + A) : ℤ) : ZMod l) = ((2 * a r : ℤ) : ZMod l) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h1 r)
    rw [hA, wordCombination_apply] at hr
    simp only [modLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hr]
    push_cast
    ring
  ext i
  have h3 := congrFun h2 i
  simp only [modLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, Finsupp.sub_apply,
    Finsupp.add_apply, Pi.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at h3 ⊢
  push_cast at h3 ⊢
  linear_combination h3

omit [Fintype I] in
include hl in
/-- Doubling is injective modulo an odd `l`. -/
theorem modLattice_eq_of_two_nsmul {x y : I →₀ ℤ}
    (h : modLattice l (2 • x) = modLattice l (2 • y)) : modLattice l x = modLattice l y := by
  have hu : IsUnit ((2 : ℕ) : ZMod l) :=
    (ZMod.isUnit_iff_coprime 2 l).mpr (Nat.coprime_two_left.mpr hl)
  ext i
  have h1 := congrFun h i
  simp only [modLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.smul_apply, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast] at h1 ⊢
  exact hu.mul_left_cancel h1

include hd in
omit [Fintype I] in
/-- A lattice element orthogonal to the lattice modulo `l` is fixed by every word. -/
theorem modLattice_wordProd_of_dvd {x : I →₀ ℤ} (hx : ∀ ν, (l : ℤ) ∣ C.latticeForm x ν)
    (u : List I) : modLattice l (C.wordProd u x) = modLattice l x := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, modLattice_map_eq _ ih]
    have h1 : (l : ℤ) ∣ C.simpleCoroot i x := by
      have := hx (single i 1)
      rw [latticeForm_single_right, one_mul] at this
      exact (Nat.isCoprime_iff_coprime.mpr (hd i)).dvd_of_dvd_mul_left this
    rw [rootLatticeReflection_apply, map_sub, sub_eq_self]
    ext j
    obtain ⟨z, hz⟩ := h1
    classical
    simp [modLattice, hz, Finsupp.single_apply]

variable {C}

omit [Fintype I] in
include hl hd in
/-- The structure of the radical of a longest word. -/
theorem IsLongestWord.dckRadical_facts {u : List I} (hu : C.IsLongestWord u)
    {a b : Fin u.length → ℤ} {μ : I →₀ ℤ} (hp : (a, μ, b) ∈ C.dckRadical l u) :
    modLattice l (C.wordProd u μ) = modLattice l μ ∧
      modLattice l (C.wordProd u (C.wordCombination u a)) =
        -modLattice l (C.wordCombination u a) ∧
      modLattice l (C.wordCombination u a) = modLattice l (C.wordCombination u b) ∧
      (∀ r, (l : ℤ) ∣ 2 * a r - C.simpleCoroot (u.get r) (μ + C.wordCombination u a)) ∧
      ∀ r, (l : ℤ) ∣ 2 * b r - C.simpleCoroot (u.get r) (-μ + C.wordCombination u b) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨ha, eA⟩ := C.two_mul_eq_simpleCoroot hd h1
  obtain ⟨hb, eB⟩ := C.two_mul_eq_simpleCoroot hd (a := b) (ν := -μ)
    fun r => by rw [map_neg, sub_neg_eq_add]; exact h2 r
  set w := C.wordProd u
  have hw2 : ∀ x, w (w x) = x := fun x => IsLongestWord.wordProd_wordProd C hu x
  have key : ∀ {A ν : I →₀ ℤ}, modLattice l (A + w A) = modLattice l (ν - w ν) →
      modLattice l (w ν) = modLattice l ν ∧ modLattice l (w A) = -modLattice l A := by
    intro A ν e
    have e' := modLattice_map_eq w e
    rw [map_add w, map_sub w, hw2, hw2, add_comm, e] at e'
    have hν : modLattice l (w ν) = modLattice l ν := by
      refine modLattice_eq_of_two_nsmul hl ?_
      rw [map_sub, map_sub] at e'
      rw [two_nsmul, two_nsmul, map_add, map_add]
      exact (sub_eq_sub_iff_add_eq_add.mp e').symm
    refine ⟨hν, ?_⟩
    rw [map_add, map_sub, hν, sub_self] at e
    exact eq_neg_of_add_eq_zero_right e
  obtain ⟨hμ, hA⟩ := key eA
  obtain ⟨-, hB⟩ := key eB
  refine ⟨hμ, hA, ?_, ha, hb⟩
  have h4 := C.modLattice_wordProd_of_dvd hd h3 u
  rw [map_sub w, map_sub, map_sub, hA, hB] at h4
  refine modLattice_eq_of_two_nsmul hl ?_
  dsimp only at h4 ⊢
  rw [two_nsmul, two_nsmul, map_add, map_add, ← sub_eq_zero]
  rw [← sub_eq_zero] at h4
  rw [← neg_eq_zero, ← h4]
  abel

include hl hd in
/-- **The radical of a longest word has `l ^ |I|` classes modulo `l`.** -/
theorem IsLongestWord.card_map_dckRadical [NeZero l] {u : List I} (hu : C.IsLongestWord u) :
    Nat.card ((C.dckRadical l u).map (modReduce l u)) = l ^ Fintype.card I := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : ℤ, ((2 * h : ℤ) : ZMod l) = 1 := by
    obtain ⟨m, hm⟩ := hl
    refine ⟨m + 1, ?_⟩
    rw [show (2 * ((m : ℤ) + 1) : ℤ) = (l : ℤ) + 1 by rw [hm]; push_cast; ring]
    simp
  set w := C.wordProd u
  have hw2 : ∀ x, w (w x) = x := fun x => IsLongestWord.wordProd_wordProd C hu x
  let Ψ : (Fin u.length → ZMod l) × (I → ZMod l) × (Fin u.length → ZMod l) → (I → ZMod l) :=
    fun t => t.2.1 + ∑ r, t.1 r • modLattice l (C.wordRoot u r)
  have hΨ : ∀ p, Ψ (modReduce l u p) = modLattice l (p.2.1 + C.wordCombination u p.1) := by
    intro p
    rw [map_add, wordCombination_apply, map_sum]
    refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
    rw [map_zsmul]
    exact (Int.cast_smul_eq_zsmul (ZMod l) _ _)
  have hbij : Function.Bijective
      fun t : (C.dckRadical l u).map (modReduce l u) => Ψ (t : _ × _ × _) := by
    constructor
    · rintro ⟨_, ⟨a, μ, b⟩, hp, rfl⟩ ⟨_, ⟨a', μ', b'⟩, hp', rfl⟩ e
      simp only [hΨ] at e
      obtain ⟨hμ, hA, hAB, ha, hb⟩ := IsLongestWord.dckRadical_facts hl hd hu hp
      obtain ⟨hμ', hA', hAB', ha', hb'⟩ := IsLongestWord.dckRadical_facts hl hd hu hp'
      have hμμ : modLattice l μ = modLattice l μ' := by
        refine modLattice_eq_of_two_nsmul hl ?_
        have e' := modLattice_map_eq w e
        rw [map_add w, map_add w, map_add, map_add, hμ, hA, hμ', hA'] at e'
        rw [map_add, map_add] at e
        rw [two_nsmul, two_nsmul, map_add, map_add]
        funext i
        have e1 := congrFun e i
        have e2 := congrFun e' i
        simp only [Pi.add_apply, Pi.neg_apply] at e1 e2 ⊢
        linear_combination e1 + e2
      have hAA : modLattice l (C.wordCombination u a) = modLattice l (C.wordCombination u a') := by
        rw [map_add, map_add, hμμ] at e
        exact add_left_cancel e
      have hneg : modLattice l (-μ + C.wordCombination u b) =
          modLattice l (-μ' + C.wordCombination u b') := by
        rw [map_add, map_add, map_neg, map_neg, hμμ, ← hAB, ← hAB', hAA]
      have hcomp : ∀ (v v' : Fin u.length → ℤ) (x x' : I →₀ ℤ), modLattice l x = modLattice l x' →
          (∀ r, (l : ℤ) ∣ 2 * v r - C.simpleCoroot (u.get r) x) →
          (∀ r, (l : ℤ) ∣ 2 * v' r - C.simpleCoroot (u.get r) x') →
          ∀ r, (v r : ZMod l) = v' r := by
        intro v v' x x' hx hv hv' r
        have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hv r)
        have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hv' r)
        rw [C.intCast_simpleCoroot_eq (u.get r) hx, h2] at h1
        have h3 : ((2 * h : ℤ) : ZMod l) * (v r : ZMod l) =
            ((2 * h : ℤ) : ZMod l) * (v' r : ZMod l) := by
          push_cast at h1 ⊢
          linear_combination (-(h : ZMod l)) * h1
        rwa [hh, one_mul, one_mul] at h3
      exact Subtype.ext (Prod.ext (funext (hcomp a a' _ _ e ha ha'))
        (Prod.ext hμμ (funext (hcomp b b' _ _ hneg hb hb'))))
    · intro t
      set x : I →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => ((t i).val : ℤ) with hx
      have hxt : modLattice l x = t := by
        ext i
        simp [modLattice, hx]
      set a : Fin u.length → ℤ := fun r => h * C.simpleCoroot (u.get r) x
      set b : Fin u.length → ℤ := fun r => -(h * C.simpleCoroot (u.get r) (w x))
      have hwt : ∀ (c : ℤ) (y : I →₀ ℤ),
          C.wordCombination u (fun r => c * C.simpleCoroot (u.get r) y) = c • (y - w y) := by
        intro c y
        rw [wordCombination_apply, ← C.sum_simpleCoroot_smul_wordRoot u y, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ => (mul_smul _ _ _)
      have hskew : ∀ (c : ℤ) (y : I →₀ ℤ) (r : Fin u.length),
          C.wordSkew u r (fun s => c * C.simpleCoroot (u.get s) y) =
            c * C.latticeForm (C.wordRoot u r) (y + w y) := by
        intro c y r
        have e1 := C.wordSkew_add_latticeForm u r fun s => c * C.simpleCoroot (u.get s) y
        rw [hwt, map_zsmul, smul_eq_mul, map_sub] at e1
        have e2 := C.simpleCoroot_triangular u y r
        have e3 : ∑ s, (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) *
              (c * C.simpleCoroot (u.get s) y) else 0) =
            c * ∑ s, (if s < r then C.latticeForm (C.wordRoot u r) (C.wordRoot u s) *
              C.simpleCoroot (u.get s) y else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        rw [e3] at e1
        rw [map_add]
        linear_combination e1 + 2 * c * e2
      have hp : (a, h • (x + w x), b) ∈ C.dckRadical l u := by
        refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
        · show (l : ℤ) ∣ C.wordSkew u r a - C.latticeForm (C.wordRoot u r) (h • (x + w x))
          rw [hskew, map_zsmul, smul_eq_mul, sub_self]
          exact dvd_zero _
        · show (l : ℤ) ∣ C.wordSkew u r b + C.latticeForm (C.wordRoot u r) (h • (x + w x))
          rw [show b = -(fun s => h * C.simpleCoroot (u.get s) (w x)) from rfl, map_neg, hskew,
            hw2, map_zsmul, smul_eq_mul, add_comm (w x), neg_add_cancel]
          exact dvd_zero _
        · show (l : ℤ) ∣ C.latticeForm (C.wordCombination u a - C.wordCombination u b) ν
          rw [show b = -(fun s => h * C.simpleCoroot (u.get s) (w x)) from rfl, map_neg, hwt, hwt,
            hw2, sub_neg_eq_add, ← zsmul_add, sub_add_sub_cancel, sub_self, zsmul_zero, map_zero]
          exact dvd_zero _
      refine ⟨⟨_, _, hp, rfl⟩, ?_⟩
      show Ψ (modReduce l u (a, h • (x + w x), b)) = t
      rw [hΨ, hwt, ← zsmul_add, add_add_sub_cancel, ← hxt]
      ext i
      simp only [modLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.smul_apply,
        Finsupp.add_apply, smul_eq_mul]
      rw [show h * (x i + x i) = 2 * h * x i by ring, Int.cast_mul, hh, one_mul]
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

include hl hd in
/-- **The index of the radical of a longest word is `l ^ (2 N)`.** -/
theorem IsLongestWord.index_dckRadical [NeZero l] {u : List I} (hu : C.IsLongestWord u) :
    ((C.dckRadical l u).map (modReduce l u)).index = l ^ (2 * u.length) := by
  have h := AddSubgroup.card_mul_index ((C.dckRadical l u).map (modReduce l u))
  rw [IsLongestWord.card_map_dckRadical hl hd hu, Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card,
    show l ^ u.length * (l ^ Fintype.card I * l ^ u.length) =
      l ^ Fintype.card I * l ^ (2 * u.length) by rw [two_mul, pow_add]; ring] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos l) _) h

end CartanDatum

namespace Uq

variable {I : Type*} {C : CartanDatum I}

/-- The index of a monomial as an integral index. -/
def intIndex (u : List I) : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ) →+
    (Fin u.length → ℤ) × (I →₀ ℤ) × (Fin u.length → ℤ) where
  toFun p := (fun r => (p.1 r : ℤ), p.2.1, fun r => (p.2.2 r : ℤ))
  map_zero' := by simp; rfl
  map_add' p q := by
    ext <;> simp

/-- The difference of the two twists of a pair of exponents. -/
theorem wordTwist_sub_wordTwist (u : List I) (a a' : Fin u.length → ℕ) :
    C.wordTwist u a a' - C.wordTwist u a' a =
      ∑ r, (a' r : ℤ) * C.wordSkew u r (fun s => (a s : ℤ)) := by
  simp only [CartanDatum.wordTwist, CartanDatum.wordSkew_apply, Finset.mul_sum]
  rw [neg_sub_neg]
  conv_lhs => rw [Finset.sum_comm (f := fun r s => if r < s then
    ((a' s : ℤ) * a r * C.latticeForm (C.wordRoot u r) (C.wordRoot u s)) else 0)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases lt_trichotomy r s with h | rfl | h
  · rw [if_pos h, if_neg h.not_gt, if_neg h.not_gt, if_pos h]
    ring
  · simp
  · rw [if_neg h.not_gt, if_pos h, if_pos h, C.latticeForm_comm (C.wordRoot u s)]
    ring

/-- The antisymmetrised leading exponent. -/
theorem dckTwist_sub_dckTwist (u : List I) (a a' b b' : Fin u.length → ℕ) (μ μ' : I →₀ ℤ) :
    dckTwist C u (a, μ, b) (a', μ', b') - dckTwist C u (a', μ', b') (a, μ, b) =
      ∑ r, (a' r : ℤ) * (C.wordSkew u r (fun s => (a s : ℤ)) -
          C.latticeForm (C.wordRoot u r) μ) +
      ∑ r, (b' r : ℤ) * (C.wordSkew u r (fun s => (b s : ℤ)) +
          C.latticeForm (C.wordRoot u r) μ) +
      C.latticeForm (C.wordCombination u (fun s => (a s : ℤ)) -
          C.wordCombination u fun s => (b s : ℤ)) μ' := by
  have hL : ∀ c : Fin u.length → ℕ, C.latticeForm (C.wordWeight u c) μ =
      ∑ r, (c r : ℤ) * C.latticeForm (C.wordRoot u r) μ := fun c => by
    rw [CartanDatum.wordWeight_apply, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun r _ => by simp [map_nsmul]
  simp only [dckTwist, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← wordTwist_sub_wordTwist, ← hL, CartanDatum.wordCombination_natCast, map_sub,
    AddMonoidHom.sub_apply]
  ring

/-- The radical is where the leading exponents are symmetric modulo `l`. -/
theorem mem_dckRadical_iff {l : ℕ} (u : List I)
    (p : (Fin u.length → ℕ) × (I →₀ ℤ) × (Fin u.length → ℕ)) :
    intIndex u p ∈ C.dckRadical l u ↔
      ∀ p', (l : ℤ) ∣ dckTwist C u p p' - dckTwist C u p' p := by
  classical
  obtain ⟨a, μ, b⟩ := p
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨a', μ', b'⟩
    rw [dckTwist_sub_dckTwist]
    exact dvd_add (dvd_add (Finset.dvd_sum fun r _ => (h1 r).mul_left _)
      (Finset.dvd_sum fun r _ => (h2 r).mul_left _)) (h3 μ')
  · intro h
    refine ⟨fun r => ?_, fun r => ?_, fun ν => ?_⟩
    · have h1 := h (Pi.single r 1, 0, 0)
      rw [dckTwist_sub_dckTwist] at h1
      simpa [intIndex, Pi.single_apply] using h1
    · have h1 := h (0, 0, Pi.single r 1)
      rw [dckTwist_sub_dckTwist] at h1
      simpa [intIndex, Pi.single_apply] using h1
    · have h1 := h (0, ν, 0)
      rw [dckTwist_sub_dckTwist] at h1
      simpa [intIndex] using h1

end Uq

end QuantumGroup
