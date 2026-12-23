/-
The braid automorphism of a reduced word depends only on its product; the case of `w_X`.
-/
import Canon.Lemmas.QuantumGroup.BraidSum
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord

/-!
# The braid automorphism of `w_X`

At a parameter transcendental over `ℚ` the braid automorphism `T_w` of a reduced word `w`
depends only on the product of the word (Lusztig, Introduction to Quantum Groups, 39.4.3).
If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, the operators `T_b T_l` and `T_m T_b`
agree on every finite-dimensional module and these separate the quantum group, so the
automorphisms agree; the general case follows by induction with the exchange condition.

In particular `T_(w_X)` is defined for an admissible pair `(X, τ)`, and sends `E_j`, `F_j`, for
`j ∈ X`, to `-F_(τ j) K_(τ j)`, `-K_(τ j)⁻¹ E_(τ j)`.

## Main results

* `Uq.braidWord_append_singleton_eq_cons`: `T_b T_l = T_m T_b`.
* `Uq.braidWord_eq_of_wordProd_eq`: independence of the reduced word.
* `Uq.braidImageE_eq_braidWord`, `Uq.braidImageE_eq_of_isLongestWordIn`.
* `Uq.braidWord_E_of_mem`, `Uq.braidWord_F_of_mem`: the values of `T_(w_X)` on `X`.
-/

namespace QuantumGroup

namespace CartanDatum

/-- A word that makes `α_a` negative has a letter `l` such that the letters after it send `α_a`
to `α_l`. -/
theorem exists_split_of_wordProd_nonpos {I : Type*} (C : CartanDatum I) (v : List I) {a : I}
    (h : C.wordProd v (Finsupp.single a 1) ≤ 0) :
    ∃ p l r, v = p ++ l :: r ∧
      C.wordProd r (Finsupp.single a 1) = Finsupp.single l 1 := by
  induction v with
  | nil =>
    exact absurd (le_antisymm h (Finsupp.single_nonneg.mpr zero_le_one))
      (C.wordProd_single_ne_zero [] a)
  | cons c v ih =>
    rcases C.wordProd_single_nonneg_or_nonpos v a with h' | h'
    · exact ⟨[], c, v, rfl, C.wordProd_single_eq_single_of_nonneg_of_nonpos v a c h' h⟩
    · obtain ⟨p, l, r, rfl, hr⟩ := ih h'
      exact ⟨c :: p, l, r, rfl, hr⟩

end CartanDatum

namespace Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {σ : RatFunc ℚ →+* k}

/-- If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b T_l = T_m T_b` on the
quantum group, at a parameter transcendental over `ℚ`. -/
theorem braidWord_append_singleton_eq_cons (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {b : List I} {l m : I} (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (single l 1) = single m 1) :
    braidWord k q hC hq (b ++ [l]) = braidWord k q hC hq (m :: b) := by
  have : CharZero k := charZero_of_injective_ringHom σ.injective
  refine AlgEquiv.ext fun x => sub_eq_zero.mp
    (eq_zero_of_forall_smul_simpleModule_eq_zero hC hq two_ne_zero fun n v => ?_)
  have hn : C.IsDominant fun i => (n i : ℤ) := fun i => Int.natCast_nonneg _
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hn
  choose P hP using exists_isSl2WeightModule (C := C)
    (M := SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) hq
    (iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule _))
  set ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) :=
    Algebra.lsmul k k _
  set T : I → Module.End k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) := fun i =>
    braidElt (q ^ C.d i) (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
      (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) (P i)
  have hT' : ∀ i y, T i * ρ y = ρ (braid k q hC hq i y) * T i := fun i y =>
    braidElt_mul_map_eq_map_braid hC hq i (hP i) y
  have hu : IsUnit ((b ++ [l]).map T).prod := List.prod_isUnit fun t ht => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact isUnit_braidElt hP (fun _ => rfl) i
  have h1 := prod_map_mul_map_eq hC hq hT' (b ++ [l]) x
  have h2 := prod_map_mul_map_eq hC hq hT' (m :: b) x
  rw [← prod_map_braidElt_append_singleton hP (fun _ => rfl) hC hσ hb h, h1] at h2
  have h3 := LinearMap.congr_fun (hu.mul_right_cancel h2) v
  rw [sub_smul, sub_eq_zero]
  exact h3

/-- **Independence of the reduced word.**  At a parameter transcendental over `ℚ` two reduced
words with the same product have the same braid automorphism. -/
theorem braidWord_eq_of_wordProd_eq (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {u v : List I} (hu : C.IsReducedWord u)
    (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    braidWord k q hC hq u = braidWord k q hC hq v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero (l := v) (Nat.le_zero.mp (hv [] h))]
  | append_singleton u a ih =>
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_left C hu
    have hneg : C.wordProd v (single a 1) ≤ 0 := by
      rw [← h, CartanDatum.wordProd_append_singleton, AddMonoidHom.comp_apply,
        CartanDatum.rootLatticeReflection_single_self, single_neg, map_neg, neg_nonpos]
      exact CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C hu
    obtain ⟨p, l, r, rfl, hr⟩ := C.exists_split_of_wordProd_nonpos v hneg
    have hrred : C.IsReducedWord r :=
      CartanDatum.IsReducedWord.of_append_right C (u := p ++ [l]) (by simpa using hv)
    have hra : C.IsReducedWord (r ++ [a]) := CartanDatum.IsReducedWord.append_singleton C hrred a
      (hr ▸ single_nonneg.mpr zero_le_one)
    have hprod : C.wordProd (p ++ r) = C.wordProd u := by
      refine CartanDatum.wordProd_comp_right_cancel (C := C) (x := [a]) ?_
      rw [← CartanDatum.wordProd_append, ← CartanDatum.wordProd_append, h, List.append_assoc,
        CartanDatum.wordProd_append, C.wordProd_append_singleton_eq_cons r a l hr,
        ← CartanDatum.wordProd_append]
    have hlen : (p ++ r).length = u.length := by
      have h1 := hu _ h.symm
      have h2 := hv _ h
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢
      omega
    refine AlgEquiv.ext fun x => ?_
    rw [braidWord_append, ih hu' (hu'.of_wordProd_eq hprod hlen) hprod.symm,
      braidWord_append, ← braidWord_append _ _ r,
      braidWord_append_singleton_eq_cons hσ hC hq hra hr, ← braidWord_append]

/-- The element `T_w (E_j)` is the value of the braid automorphism of `w`. -/
theorem braidImageE_eq_braidWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (j : I) :
    braidImageE k q C w j = braidWord k q hC hq w (E k q (RootDatum.rootLattice C) j) := by
  rw [braidImageE, posRootVector, rootVectorE_eq_braidWord hC hq]
  simp

/-- The element `T_(w_X) (E_j)` does not depend on the longest word in `X`. -/
theorem braidImageE_eq_of_isLongestWordIn (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    {X : Set I} {w w' : List I} (hw : C.IsLongestWordIn X w) (hw' : C.IsLongestWordIn X w')
    (j : I) : braidImageE k q C w j = braidImageE k q C w' j := by
  have hq := pow_ne_one_of_map_X hσ
  rw [braidImageE_eq_braidWord hC hq, braidImageE_eq_braidWord hC hq,
    braidWord_eq_of_wordProd_eq hσ hC hq hw.2.1 hw'.2.1 (hw.wordProd_eq hw')]

section AdmissiblePair

variable {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- The values of `T_(w_X)` on `E_j` and `F_j` for `j ∈ X`. -/
theorem braidWord_E_F_of_mem (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    braidWord k q hC hq w (E k q (RootDatum.rootLattice C) j) =
        -(F k q (RootDatum.rootLattice C) (τ j) *
          K k q (RootDatum.rootLattice C) (single (τ j) 1)) ∧
      braidWord k q hC hq w (F k q (RootDatum.rootLattice C) j) =
        -(K k q (RootDatum.rootLattice C) (single (τ j) (-1)) *
          E k q (RootDatum.rootLattice C) (τ j)) := by
  obtain ⟨u, hu⟩ := hw.exists_append_singleton hj
  have h1 : C.wordProd u (single j 1) = single (τ j) 1 := by
    have h2 := hadm.wordProd_single _ hu j hj
    rwa [CartanDatum.wordProd_append_singleton, AddMonoidHom.comp_apply,
      CartanDatum.rootLatticeReflection_single_self, single_neg, map_neg, neg_inj] at h2
  obtain ⟨hE, hF⟩ := braidWord_E_F_eq_of_map_X hσ hC hq hu.2.1 h1
  rw [braidWord_eq_of_wordProd_eq hσ hC hq hw.2.1 hu.2.1 (hw.wordProd_eq hu), braidWord_append,
    braidWord_append, braidWord_cons, braidWord_cons, braidWord_nil, braidWord_nil, braid_E,
    braid_F]
  simp only [braidE, braidF, if_pos, map_neg, map_mul, hE, hF, braidWord_K, single_neg, h1,
    and_self]

/-- `T_(w_X) E_j = -F_(τ j) K_(τ j)` for `j ∈ X`. -/
theorem braidWord_E_of_mem (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    braidWord k q hC hq w (E k q (RootDatum.rootLattice C) j) =
      -(F k q (RootDatum.rootLattice C) (τ j) *
        K k q (RootDatum.rootLattice C) (single (τ j) 1)) :=
  (braidWord_E_F_of_mem hσ hC hq hadm hw hj).1

/-- `T_(w_X) F_j = -K_(τ j)⁻¹ E_(τ j)` for `j ∈ X`. -/
theorem braidWord_F_of_mem (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    braidWord k q hC hq w (F k q (RootDatum.rootLattice C) j) =
      -(K k q (RootDatum.rootLattice C) (single (τ j) (-1)) *
        E k q (RootDatum.rootLattice C) (τ j)) :=
  (braidWord_E_F_of_mem hσ hC hq hadm hw hj).2

end AdmissiblePair

end Uq

end QuantumGroup
