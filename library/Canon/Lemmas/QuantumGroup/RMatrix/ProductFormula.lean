/-
The product formula for the canonical element of a quantum group of finite type.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.Tests
import Canon.Lemmas.QuantumGroup.RMatrix.OrthogonalExpansion
import Canon.Lemmas.QuantumGroup.RMatrix.Transport

/-!
# The product formula for the quasi-R-matrix of `U_q(𝔤) ⊗ U_q(𝔤)`

Let `U` be the quantized enveloping algebra of the root lattice datum of a Cartan datum of finite
type over a field, `q` not a root of unity, and `w` a longest word, with roots `γ_r` and letters
`i_r`.  The canonical element `Θ = ∑ ν, Θ_ν` of `U ⊗ U` (`Words.quasiR`, with the parts
`Words.quasiLevel` of a given number of letters) is the ordered product of `q`-exponentials

`Θ = ∏_r exp_(p_r⁻²) ((p_r - p_r⁻¹) E_r ⊗ F_r)`,  `p = q⁻¹`, `p_r = p ^ d (i_r)`,

in the root vectors `E_r`, `F_r` formed with the braid operators at `q⁻¹` and with `K_i⁻¹` in
the place of `K_i`; here the formula is stated term by term.

## Main definitions

* `Uq.quasiTermField k q C w m`: the term of exponents `m` of the product,
  `∏_r (p_r - p_r⁻¹) ^ (m_r) / ∏_(j < m_r) ∑_(l ≤ j) p_r ^ (-2l)` times
  `E_1 ^ (m_1) ⋯ E_t ^ (m_t) ⊗ F_1 ^ (m_1) ⋯ F_t ^ (m_t)`.

## Main results

* `Uq.quasiR_eq_sum_quasiTermField`: the component `Θ_ν` is the sum of the terms whose
  exponents have the degree `∑ r, m r • γ_r = ∑_(i ∈ ν) α_i`.
* `Uq.quasiLevel_eq_sum_quasiTermField`: the part of `Θ` with `n` letters is the sum of the
  terms of height `UhB.pbwDeg C w m = n`.

The proof takes the expansion of `Θ_ν` in the decreasing ordered monomials `D_m` of the root
vectors at `q` (`Uq.quasiR_eq_sum_pbwFiber`), transports the monomials by the anti-automorphisms
`σ` and `σ ω` (`Uq.sigma_prod_reverse_rootVectorE`,
`Uq.sigma_chevalleyHom_prod_reverse_rootVectorE`) and compares the scalars.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

section scalar

variable {k : Type*} [Field k]

/-- The scalar of one position of a word in the product formula: the inverse of the norm of a
power of a root vector, times the scalar of the anti-involution `σ` on that power, is the
coefficient of the `q`-exponential at `q⁻¹`, up to the sign `(-1) ^ (h m)`. -/
theorem zpow_mul_inv_norm_eq (q : kˣ) (d m : ℕ) (h e c : ℤ) (hc : c = (d : ℤ) * 2) :
    ((((-1) ^ (h - 1) * q ^ e) ^ m : kˣ) : k) *
        (((((q ^ d : kˣ) : k) - ((q ^ d)⁻¹ : kˣ))⁻¹ * ((q ^ e : kˣ) : k)) ^ m *
          ∏ t ∈ Finset.range m, ∑ s ∈ Finset.range (t + 1),
            ((q ^ (c * (s : ℤ)) : kˣ) : k))⁻¹ =
      (((-1 : kˣ) ^ h : kˣ) : k) ^ m *
        ((((q⁻¹ ^ d : kˣ) : k) - ((q⁻¹ ^ d)⁻¹ : kˣ)) ^ m *
          (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
            ((((q⁻¹ ^ d) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹) := by
  have hG : ∀ s : ℕ, ((q ^ (c * (s : ℤ)) : kˣ) : k) =
      ((((q⁻¹ ^ d) ^ (-2 : ℤ) : kˣ) : k)) ^ s := fun s => by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    rw [hc, inv_pow, inv_zpow', neg_neg, ← zpow_natCast q d, ← zpow_mul, ← zpow_natCast,
      ← zpow_mul]
  simp only [hG]
  have h1 : ((q⁻¹ ^ d : kˣ) : k) - ((q⁻¹ ^ d)⁻¹ : kˣ) =
      -(((q ^ d : kˣ) : k) - ((q ^ d)⁻¹ : kˣ)) := by
    rw [inv_pow, inv_inv]
    ring
  have h2 : (((-1) ^ (h - 1) * q ^ e : kˣ) : k) =
      -((((-1 : kˣ) ^ h : kˣ) : k) * ((q ^ e : kˣ) : k)) := by
    rw [zpow_sub_one, Units.val_mul, Units.val_mul, inv_neg_one, Units.val_neg, Units.val_one]
    ring
  have h3 : ((q ^ e : kˣ) : k) ≠ 0 := Units.ne_zero _
  rw [Units.val_pow_eq_pow_val, h1, h2, mul_inv, mul_pow, inv_pow, mul_inv, inv_inv, neg_pow,
    neg_pow (((q ^ d : kˣ) : k) - ((q ^ d)⁻¹ : kˣ)), mul_pow]
  have h4 : ((q ^ e : kˣ) : k) ^ m * (((q ^ e : kˣ) : k) ^ m)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero m h3)
  linear_combination ((-1) ^ m * (((-1 : kˣ) ^ h : kˣ) : k) ^ m *
    (((q ^ d : kˣ) : k) - ((q ^ d)⁻¹ : kˣ)) ^ m *
    (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
            ((((q⁻¹ ^ d) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹) * h4

end scalar

section combinatorics

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The height of the sum of the simple roots of a multiset of letters is its cardinality. -/
theorem height_sum_map_root (ν : Multiset I) :
    height (ν.map (RootDatum.rootLattice C).root).sum = ν.card := by
  induction ν using Multiset.induction with
  | empty => simp
  | cons j ν ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, height_root, Multiset.card_cons]
    push_cast
    ring

variable {C}

omit [DecidableEq I] in
/-- The exponents `m` whose degree `∑ r, m r • γ_r` along a word is the sum of the simple roots
of a multiset `ν` of letters have the total height `∑ r, ht (γ_r) m r = |ν|`. -/
theorem sum_height_wordRoot_mul_eq_card {w : List I} {m : Fin w.length → ℕ} {ν : Multiset I}
    (h : ∑ r, m r • C.wordRoot w r = (ν.map (RootDatum.rootLattice C).root).sum) :
    ∑ r, height (C.wordRoot w r) * (m r : ℤ) = ν.card := by
  rw [← height_sum_map_root C ν, ← h, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_nsmul, nsmul_eq_mul, mul_comm]

variable [Fintype I]

/-- For a reduced word, the exponents `m` whose degree `∑ r, m r • γ_r` is the sum of the simple
roots of a multiset `ν` of letters have `UhB.pbwDeg C w m = |ν|`. -/
theorem pbwDeg_eq_card {w : List I} (hw : C.IsReducedWord w) {m : Fin w.length → ℕ}
    {ν : Multiset I}
    (h : ∑ r, m r • C.wordRoot w r = (ν.map (RootDatum.rootLattice C).root).sum) :
    UhB.pbwDeg C w m = ν.card := by
  have h1 := UhB.natCast_pbwDeg C hw m
  rw [h] at h1
  simp only [sum_map_root_apply] at h1
  have h2 : ∑ i, ν.count i = ν.card := Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a
  rw [← h2]
  exact_mod_cast h1

/-- **Regrouping by the weight.**  For a reduced word `w`, a sum over the multisets `ν` of `n`
letters of sums over the exponents `m` of degree `∑ r, m r • γ_r = ∑_(i ∈ ν) α_i` is the sum over
the exponents `m` with `UhB.pbwDeg C w m = n`. -/
theorem sum_level_sum_pbwFiber {M : Type*} [AddCommMonoid M] {w : List I}
    (hw : C.IsReducedWord w) (n : ℕ) (S : Finset (Fin w.length → ℕ))
    (hS : ∀ m, m ∈ S ↔ UhB.pbwDeg C w m = n) (f : (Fin w.length → ℕ) → M) :
    ∑ ν ∈ Words.level I n,
        ∑ m ∈ pbwFiber C w (ν.map (RootDatum.rootLattice C).root).sum, f m =
      ∑ m ∈ S, f m := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
    rw [Finset.mem_biUnion, hS]
    constructor
    · rintro ⟨ν, hν, hm⟩
      rw [pbwDeg_eq_card hw ((mem_pbwFiber hw).mp hm), Words.mem_level.mp hν]
    · intro hm
      have h0 : (0 : I →₀ ℤ) ≤ ∑ r, m r • C.wordRoot w r :=
        Finset.sum_nonneg fun r _ =>
          nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) _
      obtain ⟨ν, hν⟩ := UhB.exists_multiset_count_eq h0
      have h1 : ∑ r, m r • C.wordRoot w r = (ν.map (RootDatum.rootLattice C).root).sum :=
        Finsupp.ext fun i => by rw [sum_map_root_apply, hν]
      exact ⟨ν, Words.mem_level.mpr (by rw [← pbwDeg_eq_card hw h1, hm]),
        (mem_pbwFiber hw).mpr h1⟩
  · intro ν _ ν' _ hne
    refine Finset.disjoint_left.mpr fun m h1 h2 => hne (sum_map_root_injective C ?_)
    exact ((mem_pbwFiber hw).mp h1).symm.trans ((mem_pbwFiber hw).mp h2)

end combinatorics

section product

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-- **The scalars of the product formula.**  For exponents `m` of degree the sum of the simple
roots of a multiset `ν` of letters, the sign `(-1) ^ |ν|`, the inverse of the norm of the ordered
monomial and the scalar of the anti-involution `σ` on it multiply to the coefficient of the
term of exponents `m` of the product of `q`-exponentials at `q⁻¹`. -/
theorem neg_one_pow_mul_inv_pbwNorm_mul {w : List I} {m : Fin w.length → ℕ} {ν : Multiset I}
    (h : ∑ r, m r • C.wordRoot w r = (ν.map (RootDatum.rootLattice C).root).sum) :
    (-1 : k) ^ ν.card * (pbwNorm q C w m)⁻¹ *
        ((∏ r : Fin w.length, ((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) =
      ∏ r, ((((q⁻¹ ^ C.d (w.get r) : kˣ) : k) - ((q⁻¹ ^ C.d (w.get r))⁻¹ : kˣ)) ^ m r *
        (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
          ((((q⁻¹ ^ C.d (w.get r)) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹) := by
  have h1 : (pbwNorm q C w m)⁻¹ *
      ((∏ r : Fin w.length, ((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) =
      ∏ r, ((((-1 : kˣ) ^ height (C.wordRoot w r) : kˣ) : k) ^ m r *
        ((((q⁻¹ ^ C.d (w.get r) : kˣ) : k) - ((q⁻¹ ^ C.d (w.get r))⁻¹ : kˣ)) ^ m r *
        (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
          ((((q⁻¹ ^ C.d (w.get r)) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹)) := by
    rw [pbwNorm, ← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_comm]
    exact zpow_mul_inv_norm_eq q (C.d (w.get r)) (m r) _ _ _
      (by rw [CartanDatum.pairing, C.cartan_diag])
  have h2 : ∀ s : Finset (Fin w.length),
      ∏ r ∈ s, ((-1 : kˣ) ^ height (C.wordRoot w r)) ^ m r =
        (-1 : kˣ) ^ ∑ r ∈ s, height (C.wordRoot w r) * (m r : ℤ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.sum_insert hr, zpow_add, ih, zpow_mul, zpow_natCast]
  have h3 : (-1 : k) ^ ν.card *
      ∏ r, (((-1 : kˣ) ^ height (C.wordRoot w r) : kˣ) : k) ^ m r = 1 := by
    have h4 : ∏ r, (((-1 : kˣ) ^ height (C.wordRoot w r) : kˣ) : k) ^ m r =
        ((∏ r, ((-1 : kˣ) ^ height (C.wordRoot w r)) ^ m r : kˣ) : k) := by
      rw [Units.coe_prod]
      exact Finset.prod_congr rfl fun r _ => (Units.val_pow_eq_pow_val _ _).symm
    rw [h4, h2, sum_height_wordRoot_mul_eq_card h, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, ← mul_pow]
    simp
  rw [mul_assoc, h1, Finset.prod_mul_distrib, ← mul_assoc, h3, one_mul]

end product

section main

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- The term of exponents `m` of the product of `q`-exponentials along a word, at the field
level: root vectors at `q⁻¹` with `K⁻¹` in the place of `K`. -/
noncomputable def quasiTermField (k : Type v) [Field k] (q : kˣ) (C : CartanDatum I)
    (w : List I) (m : Fin w.length → ℕ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  (∏ r, ((((q⁻¹ ^ C.d (w.get r) : kˣ) : k) - ((q⁻¹ ^ C.d (w.get r))⁻¹ : kˣ)) ^ m r *
      (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
        ((((q⁻¹ ^ C.d (w.get r)) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹)) •
    ((List.ofFn fun r : Fin w.length =>
        rootVectorE q⁻¹ C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^ m r).prod ⊗ₜ[k]
      (List.ofFn fun r : Fin w.length =>
        rootVectorF q⁻¹ C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^ m r).prod)

/-- **The product formula, weight by weight.**  In finite type and for `q` not a root of unity,
the component of weight `ν` of the canonical element of `U ⊗ U` is the sum of the terms of the
product of `q`-exponentials along a longest word whose exponents `m` have the degree
`∑ r, m r • γ_r = ∑_(i ∈ ν) α_i`. -/
theorem quasiR_eq_sum_quasiTermField (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I}
    (hw : C.IsLongestWord w) (ν : Multiset I) :
    Words.quasiR q C
        (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
        (fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i)
        ν =
      ∑ m ∈ pbwFiber C w (ν.map (RootDatum.rootLattice C).root).sum,
        quasiTermField k q C w m := by
  have hC := hw.isFiniteType
  rw [quasiR_eq_sum_pbwFiber hC hq hw ν, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [sigma_prod_reverse_rootVectorE hC hq w m,
    sigma_chevalleyHom_prod_reverse_rootVectorE (q := q) (R := RootDatum.rootLattice C)
      (fun j => Finsupp.single j 1) (fun j => Finsupp.single j (-1)) w m,
    ← TensorProduct.smul_tmul', smul_smul, smul_smul, quasiTermField,
    neg_one_pow_mul_inv_pbwNorm_mul q ((mem_pbwFiber hw.1).mp hm)]

/-- **(PF)** The part of degree `n` of the canonical element is the part of height `n` of the
product of `q`-exponentials along a longest word: the sum of the terms of the exponent families
`m` with `UhB.pbwDeg C w m = n` (the index of `UhB.rMatrix.hasSum_quasiTerm_pbwDeg`). -/
theorem quasiLevel_eq_sum_quasiTermField (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I}
    (hw : C.IsLongestWord w) (n : ℕ) (S : Finset (Fin w.length → ℕ))
    (hS : ∀ m, m ∈ S ↔ UhB.pbwDeg C w m = n) :
    Words.quasiLevel q C
        (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
        (fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i)
        n =
      ∑ m ∈ S, quasiTermField k q C w m := by
  unfold Words.quasiLevel
  rw [Finset.sum_congr rfl fun ν _ => quasiR_eq_sum_quasiTermField hq hw ν]
  exact sum_level_sum_pbwFiber hw.1 n S hS _

end main

end Uq

end QuantumGroup
