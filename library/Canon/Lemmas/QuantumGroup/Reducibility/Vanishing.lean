/-
Vanishing results for finite-dimensional representations of a quantised enveloping algebra of
finite type: long words act by zero, and so does the radical of the form on words; existence of
primitive weight vectors.  The quantum Serre relations lie in the radical of the form.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Canon.Lemmas.QuantumGroup.Reducibility.RankOne
import Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.QuantumGroup.HighestWeight.Verma
import Canon.RootSystem.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Set.Finite.Lattice

/-!
# Vanishing and primitive vectors in finite-dimensional representations

Let `e f : I → End V` and `g : Λ → End V` be operators on a finite-dimensional vector space that
satisfy the relations of `U_q(𝔤)` other than the Serre relations (`Triangular.IsPreRep` for the
datum `Words.preDatum q R`), for a Cartan datum of finite type and `q` not a root of unity.

* `Words.isQuantumSl2Triple`: for each `i`, the operators `e i`, `f i`, `g (root i)`,
  `g (-root i)` form a quantum `sl₂`-triple with parameter `q_i = q ^ (d i)`.
* `Words.exists_length_bound`: all sufficiently long words in the `e i`, in the `f i` and in the
  `f i * g (root i)` act by zero.  The proof counts joint eigenvalues of the conjugations by the
  `g (root i)` on `End V`: the suffixes of a word that does not act by zero give pairwise
  different ones, because in finite type a non-zero element `ν` of the positive cone has
  `(α_i | ν) > 0` for some `i` (`Words.exists_pairM_pos`).
* `Words.eval_e_eq_zero_of_mem_radical`, `Words.evalRev_fg_eq_zero_of_mem_radical`: the radical
  of the form on words (`Words.radical`) acts by zero, through the `e i` and through the
  `f i * g (root i)`.  By induction on the weight `ν`, the commutation formulas of
  `Canon.Lemmas.QuantumGroup.Reducibility.Commutation` show that the operator of an element of
  the radical is a highest or lowest weight vector, of the wrong weight, for the adjoint action
  of the rank-one triple at an `i` with `(α_i | ν) > 0`; the rank-one lemmas
  `IsQuantumSl2Triple.eq_zero_of_mul_F` and `IsQuantumSl2Triple.eq_zero_of_mul_E_smul` conclude.
  In particular the quantum Serre relations, which lie in the radical, hold automatically in
  such representations.
* `Words.exists_primitive`: every non-zero subspace stable under the `e i` and the `g (root i)`
  contains a non-zero primitive vector (a vector killed by all the `e i`) that is an eigenvector
  of every `g (root i)`; the eigenvalue `c i` satisfies `c i ^ 2 = q_i ^ (2 m_i)` for a natural
  number `m_i`, that is `c i = ± q_i ^ m_i`: the weight of a primitive vector is dominant, up to
  signs.

The last section is independent of representations and of the type of the Cartan datum:

* `Words.serreSub_le_radical`: the span of the quantum Serre elements and of their left
  multiples (`Triangular.serreSub` for the Serre datum of the root datum) lies in the radical of
  the form, when `q` is not a root of unity and every simple root is separated from zero by an
  integral weight.  No binomial identity is used: on the space of words the raising operator of
  the induced module of a character `χ₀` is a combination of the skew derivations `derR` for
  `q⁻¹` and for `q` (`Uq.eOp_charBorel`), and it preserves the span of the Serre elements for
  every `χ₀`; comparing two characters shows that `derR` preserves this span
  (`Words.derR_mem_serreSub`), whose elements have no constant term.
-/

namespace QuantumGroup

namespace IsQuantumSl2Triple

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {p : kˣ} {E F K K' : Module.End k V} [FiniteDimensional k V]

/-- In a finite-dimensional representation of a quantum `sl₂`-triple whose parameter is not a
root of unity, an endomorphism `φ` with `φ E = p ^ n E φ` and `φ K = p ^ n K φ` for some `n ≠ 0`
vanishes: for the adjoint action it would be a highest weight vector of negative weight. -/
theorem eq_zero_of_mul_E_smul (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) {φ : Module.End k V} {n : ℕ} (hn : n ≠ 0)
    (hE : φ * E = ((p ^ n : kˣ) : k) • (E * φ)) (hK : φ * K = ((p ^ n : kˣ) : k) • (K * φ)) :
    φ = 0 := by
  by_contra hφ
  have h3 : K * φ * K' = (((p ^ n)⁻¹ : kˣ) : k) • φ := by
    have h4 : K * φ = (((p ^ n)⁻¹ : kˣ) : k) • (φ * K) := by
      rw [hK, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h4, smul_mul_assoc, mul_assoc, h.K_mul_K', mul_one]
  have h1 : (LinearMap.mulLeft k E - LinearMap.mulLeft k K * LinearMap.mulRight k (K' * E)) φ =
      0 := by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.sub_apply]
    rw [← mul_assoc, ← mul_assoc, h3, smul_mul_assoc, hE, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, sub_self]
  have h2 : (LinearMap.mulLeft k K * LinearMap.mulRight k K') φ =
      (((p ^ n)⁻¹ : kˣ) : k) • φ := by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, h3]
  obtain ⟨m, hm | hm⟩ := h.adjoint.eigenvalue_of_primitive hp hφ h1 h2
  · refine hp (n + m) (by omega) ?_
    have h4 : (p ^ n)⁻¹ = p ^ m := Units.ext hm
    rw [pow_add, ← h4, mul_inv_cancel]
  · refine hp (2 * (n + m)) (by omega) ?_
    have h4 : ((p ^ n)⁻¹) ^ 2 = (p ^ m) ^ 2 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val (p ^ m), hm, neg_sq]
    rw [pow_mul', pow_add, mul_pow, ← h4, ← mul_pow, mul_inv_cancel, one_pow]

end IsQuantumSl2Triple

namespace Words

open Triangular

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V] {e f : I → Module.End k V}
  {g : Λ → Module.End k V}

/-- For every index `i`, the operators `e i`, `f i`, `g (root i)`, `g (-root i)` of a family
satisfying the relations of `U_q(𝔤)` other than the Serre relations form a quantum `sl₂`-triple
with parameter `q_i = q ^ (d i)`. -/
theorem isQuantumSl2Triple (h : IsPreRep (preDatum q R) e f g) (i : I) :
    IsQuantumSl2Triple (q ^ C.d i) (e i) (f i) (g (R.root i)) (g (-R.root i)) where
  K_mul_K' := g_mul_g_neg h _
  K'_mul_K := g_neg_mul_g h _
  K_mul_E := by
    rw [g_mul_e h, R.pairing_root, C.cartan_diag, zpow_mul, zpow_natCast]
    rfl
  K_mul_F := by
    rw [g_mul_f h, R.pairing_root, C.cartan_diag, zpow_neg, zpow_mul, zpow_natCast]
    rfl
  E_mul_F := by
    rw [h.e_f i, add_sub_cancel_left]
    rfl

/-- The pairing of a simple root with a word is additive under concatenation. -/
theorem pair_append (i : I) (u w : List I) : pair C i (u ++ w) = pair C i u + pair C i w := by
  simp [pair]

/-- The pairing `(α_i | ν)` as a sum over all letters, weighted by their multiplicities. -/
theorem pairM_eq_sum_count [Fintype I] [DecidableEq I] (i : I) (ν : Multiset I) :
    pairM C i ν = ∑ j, (ν.count j : ℤ) * C.pairing i j := by
  unfold pairM
  rw [Finset.sum_multiset_map_count]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · simp
  · intro j _ hj
    rw [Multiset.mem_toFinset] at hj
    simp [Multiset.count_eq_zero_of_notMem hj]

/-- The square length of the vector of multiplicities of a multiset `ν` of simple roots is the
sum of the pairings `(α_i | ν)`, weighted by the multiplicities. -/
theorem rootNorm_count [Fintype I] [DecidableEq I] (ν : Multiset I) :
    C.rootNorm (fun i => (ν.count i : ℤ)) = ∑ i, (ν.count i : ℤ) * pairM C i ν := by
  unfold CartanDatum.rootNorm CartanDatum.form CartanDatum.toWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairM_eq_sum_count, Finset.sum_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul, CartanDatum.pairing]
  ring

/-- In finite type, every non-empty multiset `ν` of simple roots contains a letter `i` with
`(α_i | ν) > 0`. -/
theorem exists_pairM_pos [Fintype I] (hC : C.IsFiniteType) {ν : Multiset I} (hν : ν ≠ 0) :
    ∃ i ∈ ν, 0 < pairM C i ν := by
  classical
  set β : I → ℤ := fun i => (ν.count i : ℤ) with hβ
  have hβ0 : β ≠ 0 := by
    obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hν
    intro h0
    have := congrFun h0 j
    simp only [hβ, Pi.zero_apply, Nat.cast_eq_zero, Multiset.count_eq_zero] at this
    exact this hj
  have hnorm : C.rootNorm β = ∑ i, β i * pairM C i ν := rootNorm_count ν
  have hpos := hC β hβ0
  rw [hnorm] at hpos
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < β i * pairM C i ν := by
    by_contra hne
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun i hi =>
      not_lt.mp fun hlt => hne ⟨i, hi, hlt⟩))
  have hβi : 0 ≤ β i := Nat.cast_nonneg _
  have hβi' : 0 < β i := by
    rcases hβi.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hi
      exact absurd hi (lt_irrefl _)
  refine ⟨i, ?_, (pos_iff_pos_of_mul_pos hi).mp hβi'⟩
  rw [← Multiset.count_pos]
  have h1 : (0 : ℤ) < (ν.count i : ℤ) := hβi'
  exact_mod_cast h1

/-- In finite type, the sum over the letters `j` of a word `w` of the pairings `(α_j | w)`, which
is the square length of the weight of `w`, is non-negative. -/
theorem sum_pair_nonneg [Fintype I] (hC : C.IsFiniteType) (w : List I) :
    0 ≤ (w.map fun j => pair C j w).sum := by
  classical
  have h1 : (w.map fun j => pair C j w).sum =
      C.rootNorm (fun i => ((w : Multiset I).count i : ℤ)) := by
    rw [rootNorm_count, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sum_multiset_map_count,
      Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pair_eq_pairM, nsmul_eq_mul]
    · intro j _ hj
      rw [Multiset.mem_toFinset] at hj
      simp [Multiset.count_eq_zero_of_notMem hj]
  rw [h1]
  by_cases h0 : (fun i => ((w : Multiset I).count i : ℤ)) = 0
  · rw [h0]
    simp [CartanDatum.rootNorm, CartanDatum.form]
  · exact (hC _ h0).le

/-- In finite type, the families `i ↦ (α_i | w')` attached to the suffixes `w'` of a word are
pairwise different. -/
theorem nodup_map_pair_tails [Fintype I] (hC : C.IsFiniteType) (w : List I) :
    (w.tails.map fun w' => fun i => pair C i w').Nodup := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.tails_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih⟩
    obtain ⟨w', hw', hc⟩ := List.mem_map.mp hmem
    rw [List.mem_tails] at hw'
    obtain ⟨u, rfl⟩ := hw'
    obtain ⟨i, -, hi⟩ := exists_pairM_pos hC (ν := ((j :: u : List I) : Multiset I)) (by simp)
    have h1 := congrFun hc i
    rw [← List.cons_append, pair_append] at h1
    rw [← pair_eq_pairM] at hi
    omega

/-- If `q` is not a root of unity, integer powers of `q` determine their exponent. -/
theorem zpow_injective_of_not_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Function.Injective fun z : ℤ => q ^ z := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hn'⟩
  exact hq n hn.ne' hn'

/-- Long words act by zero.  Let `a j` be operators on a finite-dimensional space that are
rescaled by conjugation with the `g (root i)`: `g_i a_j = q ^ (s (i · j)) a_j g_i` with a fixed
integer `s ≠ 0`.  In finite type, and for `q` not a root of unity, all sufficiently long products
of the `a j` vanish. -/
theorem exists_length_bound_of_semiconj [Fintype I] [FiniteDimensional k V]
    (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h : IsPreRep (preDatum q R) e f g) (a : I → Module.End k V) {s : ℤ} (hs : s ≠ 0)
    (ha : ∀ i j, g (R.root i) * a j =
      ((q ^ (s * C.pairing i j) : kˣ) : k) • (a j * g (R.root i))) :
    ∃ N : ℕ, ∀ w : List I, N ≤ w.length → (w.map a).prod = 0 := by
  classical
  -- conjugation by `g (root i)` rescales the product along a word
  have hprod : ∀ (i : I) (w : List I), g (R.root i) * (w.map a).prod =
      ((q ^ (s * pair C i w) : kˣ) : k) • ((w.map a).prod * g (R.root i)) := by
    intro i w
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ha, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, pair_cons, mul_add, zpow_add, Units.val_mul, mul_assoc]
  let Ad : I → Module.End k (Module.End k V) := fun i =>
    LinearMap.mulLeft k (g (R.root i)) ∘ₗ LinearMap.mulRight k (g (-R.root i))
  have hAd : ∀ (i : I) (w : List I), Ad i (w.map a).prod =
      ((q ^ (s * pair C i w) : kˣ) : k) • (w.map a).prod := by
    intro i w
    show g (R.root i) * ((w.map a).prod * g (-R.root i)) = _
    rw [← mul_assoc, hprod, smul_mul_assoc, mul_assoc, g_mul_g_neg h, mul_one]
  -- the finite set of families of exponents that occur as joint eigenvalues
  let T : Set (I → ℤ) := Set.pi Set.univ fun i =>
    {z : ℤ | (Ad i).HasEigenvalue ((q ^ (s * z) : kˣ) : k)}
  have hT : T.Finite := by
    refine Set.Finite.pi fun i => ?_
    refine (Module.End.finite_hasEigenvalue (Ad i)).preimage fun z _ z' _ hzz' => ?_
    exact mul_left_cancel₀ hs (zpow_injective_of_not_root hq (Units.ext hzz'))
  refine ⟨hT.toFinset.card, fun w hw => ?_⟩
  by_contra hP
  have hsub : (w.tails.map fun w' => fun i => pair C i w').toFinset ⊆ hT.toFinset := by
    intro c hc
    rw [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨w', hw', rfl⟩ := hc
    rw [List.mem_tails] at hw'
    obtain ⟨u, rfl⟩ := hw'
    have hP' : (w'.map a).prod ≠ 0 := by
      intro h0
      rw [List.map_append, List.prod_append, h0, mul_zero] at hP
      exact hP rfl
    rw [Set.Finite.mem_toFinset]
    intro i _
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hAd i w'), hP'⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_map_pair_tails hC w), List.length_map,
    List.length_tails] at hcard
  omega

/-- In a finite-dimensional representation of a datum of finite type, with `q` not a root of
unity, all sufficiently long words in the `e i`, in the `f i` and in the `f i * g (root i)` act
by zero. -/
theorem exists_length_bound [Fintype I] [FiniteDimensional k V] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : IsPreRep (preDatum q R) e f g) :
    ∃ N : ℕ, ∀ w : List I, N ≤ w.length →
      (w.map e).prod = 0 ∧ (w.map f).prod = 0 ∧ (w.map fun j => f j * g (R.root j)).prod = 0 := by
  obtain ⟨N₁, h₁⟩ := exists_length_bound_of_semiconj hC hq h e (s := 1) one_ne_zero
    (fun i j => by
      rw [g_mul_e h, R.pairing_root, one_mul]
      rfl)
  obtain ⟨N₂, h₂⟩ := exists_length_bound_of_semiconj hC hq h f (s := -1) (by norm_num)
    (fun i j => by
      rw [g_mul_f h, R.pairing_root, neg_one_mul]
      rfl)
  obtain ⟨N₃, h₃⟩ := exists_length_bound_of_semiconj hC hq h (fun j => f j * g (R.root j))
    (s := -1) (by norm_num)
    (fun i j => by
      rw [← mul_assoc, g_mul_f h, smul_mul_assoc, mul_assoc, g_mul_g_comm h (R.root i),
        mul_assoc, R.pairing_root, neg_one_mul]
      rfl)
  exact ⟨max N₁ (max N₂ N₃), fun w hw =>
    ⟨h₁ w (le_trans (le_max_left _ _) hw),
      h₂ w (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw),
      h₃ w (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw)⟩⟩

/-- The evaluation of an element of weight zero is its constant term. -/
theorem eval_of_mem_wt_zero {A : Type*} [Ring A] [Algebra k A] (a : I → A) {x : List I →₀ k}
    (hx : x ∈ wt k (0 : Multiset I)) : eval a x = x [] • (1 : A) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : w = [] := by simpa using hw
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.add_apply, add_smul]
  | smul c x _ hx => rw [map_smul, hx, Finsupp.smul_apply, smul_eq_mul, mul_smul]

/-- The reverse evaluation of an element of weight zero is its constant term. -/
theorem evalRev_of_mem_wt_zero {A : Type*} [Ring A] [Algebra k A] (a : I → A)
    {x : List I →₀ k} (hx : x ∈ wt k (0 : Multiset I)) : evalRev a x = x [] • (1 : A) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : w = [] := by simpa using hw
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.add_apply, add_smul]
  | smul c x _ hx => rw [map_smul, hx, Finsupp.smul_apply, smul_eq_mul, mul_smul]

/-- The pairing `(α_i | ν)` is `d i` times the sum of the Cartan integers `a i j`, `j ∈ ν`. -/
theorem pairM_eq_d_mul (i : I) (ν : Multiset I) :
    pairM C i ν = (C.d i : ℤ) * (ν.map (C.cartan i)).sum := by
  unfold pairM CartanDatum.pairing
  rw [Multiset.sum_map_mul_left]

/-- If `q` is not a root of unity then neither is `q_i = q ^ (d i)`. -/
theorem pow_d_not_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := by
  intro n hn
  rw [← pow_mul]
  exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)

/-- If `q` is not a root of unity then the constants `c_i = (q_i - q_i⁻¹)⁻¹` do not vanish. -/
theorem cst_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) : cst q C i ≠ 0 := by
  unfold cst
  refine inv_ne_zero fun h0 => ?_
  have h1 : q ^ C.d i = (q ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.mp h0)
  refine pow_d_not_root (C := C) hq i 2 two_ne_zero ?_
  rw [pow_two]
  nth_rewrite 2 [h1]
  exact mul_inv_cancel _

/-- A positive pairing `(α_i | ν)` is a positive multiple `n` of `d i`, so that
`q ^ (α_i | ν) = q_i ^ n`. -/
theorem exists_pow_d_eq (i : I) {ν : Multiset I} (hpos : 0 < pairM C i ν) :
    ∃ n : ℕ, n ≠ 0 ∧ q ^ pairM C i ν = (q ^ C.d i) ^ n := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hm : 0 < (ν.map (C.cartan i)).sum := by
    rw [pairM_eq_d_mul] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).mp hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm.le
  refine ⟨n, fun h0 => ?_, ?_⟩
  · rw [hn, h0] at hm
    exact absurd hm (lt_irrefl _)
  · rw [pairM_eq_d_mul, hn, zpow_mul, zpow_natCast, zpow_natCast]

section radical

variable [Fintype I] [DecidableEq I] [FiniteDimensional k V]

/-- In a finite-dimensional representation of a datum of finite type, with `q` not a root of
unity, the radical of the form acts by zero through the raising operators: `x⁺ = 0` for every
`x` in the radical. -/
theorem eval_e_eq_zero_of_mem_radical (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h : IsPreRep (preDatum q R) e f g) {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν)
    (hr : x ∈ radical q C) : eval e x = 0 := by
  suffices H : ∀ (n : ℕ) (ν : Multiset I) (x : List I →₀ k), ν.card = n → x ∈ wt k ν →
      x ∈ radical q C → eval e x = 0 from H _ ν x rfl hx hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν x hn hx hr
    by_cases hν : ν = 0
    · subst hν
      have h0 : x [] = 0 := by
        have := (mem_radical q C).mp hr (Finsupp.single [] 1)
        rwa [form_apply_nil, one_mul] at this
      rw [eval_of_mem_wt_zero e hx, h0, zero_smul]
    · obtain ⟨i, hi, hpos⟩ := exists_pairM_pos hC hν
      obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hi
      have hcst := cst_ne_zero (C := C) hq i
      have hcard : ν'.card < n := by
        rw [← hn, Multiset.card_cons]
        exact Nat.lt_succ_self _
      have hR := ih _ hcard ν' (derR q C i x) rfl (derR_mem_wt q C hx)
        (derR_mem_radical q C hcst hr)
      have hL := ih _ hcard ν' (derL q C i x) rfl (derL_mem_wt q C hx)
        (derL_mem_radical q C hcst hr)
      have hcomm : eval e x * f i = f i * eval e x := by
        have := eval_e_mul_f h i x
        rw [hR, hL, zero_mul, mul_zero, sub_zero, smul_zero] at this
        exact sub_eq_zero.mp this
      obtain ⟨m, hm, hqm⟩ := exists_pow_d_eq (q := q) i hpos
      have hg := g_root_mul_eval_e_of_mem_wt h i hx
      rw [hqm] at hg
      exact (isQuantumSl2Triple h i).eq_zero_of_mul_F (pow_d_not_root hq i) hcomm hm hg

/-- In a finite-dimensional representation of a datum of finite type, with `q` not a root of
unity, the radical of the form acts by zero through the lowering operators `f j * g (root j)`:
`x° = 0` for every `x` in the radical. -/
theorem evalRev_fg_eq_zero_of_mem_radical (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : IsPreRep (preDatum q R) e f g) {ν : Multiset I}
    {x : List I →₀ k} (hx : x ∈ wt k ν) (hr : x ∈ radical q C) :
    evalRev (fun j => f j * g (R.root j)) x = 0 := by
  suffices H : ∀ (n : ℕ) (ν : Multiset I) (x : List I →₀ k), ν.card = n → x ∈ wt k ν →
      x ∈ radical q C → evalRev (fun j => f j * g (R.root j)) x = 0 from H _ ν x rfl hx hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν x hn hx hr
    by_cases hν : ν = 0
    · subst hν
      have h0 : x [] = 0 := by
        have := (mem_radical q C).mp hr (Finsupp.single [] 1)
        rwa [form_apply_nil, one_mul] at this
      rw [evalRev_of_mem_wt_zero _ hx, h0, zero_smul]
    · obtain ⟨i, hi, hpos⟩ := exists_pairM_pos hC hν
      obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hi
      have hcst := cst_ne_zero (C := C) hq i
      have hcard : ν'.card < n := by
        rw [← hn, Multiset.card_cons]
        exact Nat.lt_succ_self _
      have hR := ih _ hcard ν' (derR q C i x) rfl (derR_mem_wt q C hx)
        (derR_mem_radical q C hcst hr)
      have hL := ih _ hcard ν' (derL q C i x) rfl (derL_mem_wt q C hx)
        (derL_mem_radical q C hcst hr)
      obtain ⟨m, hm, hqm⟩ := exists_pow_d_eq (q := q) i hpos
      have hinv : ((q ^ pairM C i (i ::ₘ ν') : kˣ) : k) *
          ((q ^ (-pairM C i (i ::ₘ ν')) : kˣ) : k) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      have hE := e_mul_evalRev_fg_of_mem_wt h i hx
      rw [hR, hL, mul_zero, smul_zero, sub_zero, smul_zero, add_zero] at hE
      have hE' : evalRev (fun j => f j * g (R.root j)) x * e i =
          (((q ^ C.d i) ^ m : kˣ) : k) • (e i * evalRev (fun j => f j * g (R.root j)) x) := by
        rw [hE, smul_smul, ← hqm, hinv, one_smul]
      have hg := g_root_mul_evalRev_fg_of_mem_wt h i hx
      have hg' : evalRev (fun j => f j * g (R.root j)) x * g (R.root i) =
          (((q ^ C.d i) ^ m : kˣ) : k) •
            (g (R.root i) * evalRev (fun j => f j * g (R.root j)) x) := by
        rw [hg, smul_smul, ← hqm, hinv, one_smul]
      exact (isQuantumSl2Triple h i).eq_zero_of_mul_E_smul (pow_d_not_root hq i) hm hE' hg'

end radical

/-! ### Primitive vectors -/

/-- Semiconjugation moves generalised eigenspaces: if `T e = a e T` then `e` maps the generalised
eigenspace of `T` for the eigenvalue `c` into the one for `a c`. -/
theorem apply_mem_maxGenEigenspace_of_semiconj {T e : Module.End k V} {a c : k}
    (hTe : T * e = a • (e * T)) {v : V} (hv : v ∈ T.maxGenEigenspace c) :
    e v ∈ T.maxGenEigenspace (a * c) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, ?_⟩
  have h1 : (T - (a * c) • 1) * e = a • (e * (T - c • 1)) := by
    rw [sub_mul, mul_sub, hTe, smul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_smul]
  have h2 : ∀ m : ℕ, (T - (a * c) • 1) ^ m * e = a ^ m • (e * (T - c • 1) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ', ← pow_succ]
  have h3 := LinearMap.congr_fun (h2 n) v
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h3
  rw [h3, hn, map_zero, smul_zero]

/-- The operators `g μ` preserve the kernel of each `e j`. -/
theorem e_apply_g_apply (h : IsPreRep (preDatum q R) e f g) (μ : Λ) (j : I) {v : V}
    (hv : e j v = 0) : e j (g μ v) = 0 := by
  have h1 := LinearMap.congr_fun (g_mul_e h μ j) v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hv, map_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left (Units.ne_zero _)

section primitive

variable [Fintype I] [FiniteDimensional k V]

/-- Every non-zero subspace stable under the `e i` contains a non-zero primitive vector, that is
a vector killed by all the `e i`. -/
theorem exists_ne_zero_forall_e_apply_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : IsPreRep (preDatum q R) e f g) {W : Submodule k V}
    (hW : W ≠ ⊥) (hWe : ∀ i, ∀ w ∈ W, e i w ∈ W) : ∃ v ∈ W, v ≠ 0 ∧ ∀ i, e i v = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_length_bound hC hq h
  have hex : ∃ n : ℕ, ∀ w : List I, w.length = n → ∀ x ∈ W, (w.map e).prod x = 0 :=
    ⟨N, fun w hw x _ => by rw [(hN w hw.ge).1, LinearMap.zero_apply]⟩
  obtain ⟨x₀, hx₀W, hx₀⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hx₀ ?_
    have := Nat.find_spec hex [] (by rw [h0, List.length_nil]) x₀ hx₀W
    simpa using this
  obtain ⟨w, hw, x, hxW, hx⟩ : ∃ w : List I, w.length = r ∧ ∃ x ∈ W, (w.map e).prod x ≠ 0 := by
    by_contra hne
    refine Nat.find_min hex (m := r) (by omega) fun w hw x hx => ?_
    by_contra hx0
    exact hne ⟨w, hw, x, hx, hx0⟩
  have hmem : ∀ (u : List I) (y : V), y ∈ W → (u.map e).prod y ∈ W := by
    intro u
    induction u with
    | nil => intro y hy; simpa using hy
    | cons j u ih =>
      intro y hy
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact hWe j _ (ih y hy)
  refine ⟨(w.map e).prod x, hmem w x hxW, hx, fun i => ?_⟩
  have := Nat.find_spec hex (i :: w) (by rw [List.length_cons, hw, hr]) x hxW
  rwa [List.map_cons, List.prod_cons, Module.End.mul_apply] at this

/-- Existence of primitive weight vectors.  In a finite-dimensional representation of a datum of
finite type, with `q` not a root of unity, every non-zero subspace stable under the `e i` and the
`g (root i)` contains a non-zero vector killed by all the `e i` that is an eigenvector of every
`g (root i)`, with an eigenvalue `c i` such that `c i ^ 2 = q_i ^ (2 m_i)` for a natural number
`m_i`. -/
theorem exists_primitive (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h : IsPreRep (preDatum q R) e f g) {W : Submodule k V} (hW : W ≠ ⊥)
    (hWe : ∀ i, ∀ w ∈ W, e i w ∈ W) (hWg : ∀ i, ∀ w ∈ W, g (R.root i) w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ (∀ i, e i v = 0) ∧ ∃ (c : I → k) (m : I → ℕ),
      (∀ i, g (R.root i) v = c i • v) ∧
        ∀ i, c i ^ 2 = ((q ^ (2 * ((C.d i : ℤ) * (m i : ℤ))) : kˣ) : k) := by
  classical
  -- the primitive vectors of `W`
  set P : Submodule k V := W ⊓ ⨅ i, LinearMap.ker (e i) with hP
  have hPne : P ≠ ⊥ := by
    obtain ⟨v, hvW, hv0, hv⟩ := exists_ne_zero_forall_e_apply_eq_zero hC hq h hW hWe
    refine (Submodule.ne_bot_iff P).2 ⟨v, ⟨hvW, ?_⟩, hv0⟩
    exact (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 (hv i)
  have hPe : ∀ v ∈ P, ∀ i, e i v = 0 := by
    intro v hv i
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hv.2 i)
  have hPg : ∀ i, ∀ v ∈ P, g (R.root i) v ∈ P := by
    intro i v hv
    exact ⟨hWg i v hv.1, (Submodule.mem_iInf _).2 fun j =>
      LinearMap.mem_ker.2 (e_apply_g_apply h _ j (hPe v hv j))⟩
  -- joint eigenvectors, one index at a time
  have key : ∀ s : Finset I, ∃ c : I → k,
      P ⊓ ⨅ i ∈ s, (g (R.root i)).eigenspace (c i) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simpa using hPne⟩
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := ih
      set X : Submodule k V := P ⊓ ⨅ i ∈ s, (g (R.root i)).eigenspace (c i) with hX
      have hXmem : ∀ v, v ∈ X ↔ v ∈ P ∧ ∀ i ∈ s, g (R.root i) v = c i • v := by
        intro v
        simp only [hX, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
      have hXj : X ≤ LinearMap.ker (e j) := fun v hv =>
        LinearMap.mem_ker.2 (hPe v ((hXmem v).1 hv).1 j)
      have hXg : ∀ v ∈ X, g (R.root j) v ∈ X := by
        intro v hv
        obtain ⟨hvP, hvs⟩ := (hXmem v).1 hv
        refine (hXmem _).2 ⟨hPg j v hvP, fun i hi => ?_⟩
        have h1 := LinearMap.congr_fun (g_mul_g_comm h (R.root i) (R.root j)) v
        simp only [Module.End.mul_apply] at h1
        rw [h1, hvs i hi, map_smul]
      obtain ⟨v, hvX, hv0, c', hc'⟩ := (isQuantumSl2Triple h j).exists_eigenvector_of_le_ker
        (pow_d_not_root hq j) hc hXj hXg
      refine ⟨Function.update c j c', (Submodule.ne_bot_iff _).2 ⟨v, ?_, hv0⟩⟩
      obtain ⟨hvP, hvs⟩ := (hXmem v).1 hvX
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
      refine ⟨hvP, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [Function.update_self, hc']
      · have hij : i ≠ j := fun hij => hj (hij ▸ hi')
        rw [Function.update_of_ne hij, hvs i hi']
  obtain ⟨c, hc⟩ := key Finset.univ
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hc
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Finset.mem_univ, forall_true_left] at hv
  obtain ⟨hvP, hvc⟩ := hv
  have hm : ∀ i, ∃ m : ℕ, c i ^ 2 = ((q ^ (2 * ((C.d i : ℤ) * (m : ℤ))) : kˣ) : k) := by
    intro i
    obtain ⟨m, hm⟩ := (isQuantumSl2Triple h i).eigenvalue_of_primitive (pow_d_not_root hq i)
      hv0 (hPe v hvP i) (hvc i)
    refine ⟨m, ?_⟩
    have h1 : c i ^ 2 = (((q ^ C.d i) ^ m : kˣ) : k) ^ 2 := by
      rcases hm with hm | hm <;> rw [hm]
      rw [neg_sq]
    rw [h1, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [← pow_mul, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring
  choose m hm using hm
  exact ⟨v, hvP.1, hv0, hPe v hvP, c, m, hvc, hm⟩

end primitive

end Words

section serre

open Triangular

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ)

/-- The character of a word at a simple root `α_i` is the power of `q` whose exponent is the
pairing of `α_i` with the word. -/
theorem Uq.serreDatum_wt_root (i : I) (w : List I) :
    (Uq.serreDatum k q R).wt w (R.root i) = ((q ^ Words.pair C i w : kˣ) : k) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [Datum.wt_cons, ih, Words.pair_cons, zpow_add, Units.val_mul]
    congr 1
    show ((q ^ R.pairing j (R.root i) : kˣ) : k) = _
    rw [R.pairing_root, CartanDatum.pairing]

/-- The character of a word at `-α_i` is the power of `q⁻¹` whose exponent is the pairing of
`α_i` with the word. -/
theorem Uq.serreDatum_wt_neg_root (i : I) (w : List I) :
    (Uq.serreDatum k q R).wt w (-R.root i) = ((q⁻¹ ^ Words.pair C i w : kˣ) : k) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [Datum.wt_cons, ih, Words.pair_cons, zpow_add, Units.val_mul]
    congr 2
    show ((q ^ R.pairing j (-R.root i) : kˣ) : k) = _
    rw [map_neg, R.pairing_root, inv_zpow', CartanDatum.pairing]

/-- On the induced module of a character `χ₀`, the group-like operator of the simple root `α_i`
is `χ₀ (α_i)` times the twist `τ_i` for the parameter `q⁻¹`. -/
theorem Uq.gOp_charBorel_root (χ₀ : Multiplicative Λ →* k) (i : I) (x : List I →₀ k) :
    gOp (Uq.serreDatum k q R).toDatum ((Uq.serreDatum k q R).toDatum.charBorel χ₀) (R.root i) x =
      χ₀ (Multiplicative.ofAdd (R.root i)) • Words.twist q⁻¹ C i x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | single w c =>
    rw [gOp_single, Words.twist_single, Uq.serreDatum_wt_neg_root, Finsupp.smul_single,
      Finsupp.smul_single]
    congr 1
    simp only [Datum.charBorel, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

/-- On the induced module of a character `χ₀`, the group-like operator of `-α_i` is
`χ₀ (-α_i)` times the twist `τ_i` for the parameter `q`. -/
theorem Uq.gOp_charBorel_neg_root (χ₀ : Multiplicative Λ →* k) (i : I) (x : List I →₀ k) :
    gOp (Uq.serreDatum k q R).toDatum ((Uq.serreDatum k q R).toDatum.charBorel χ₀) (-R.root i) x =
      χ₀ (Multiplicative.ofAdd (-R.root i)) • Words.twist q C i x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | single w c =>
    rw [gOp_single, Words.twist_single, neg_neg, Uq.serreDatum_wt_root, Finsupp.smul_single,
      Finsupp.smul_single]
    congr 1
    simp only [Datum.charBorel, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

variable [DecidableEq I]

/-- The raising operator of the induced module of a character `χ₀`, on the space of words, in
terms of the skew derivations `derR` for the parameters `q⁻¹` and `q`:
`E_i = c_i (χ₀ (α_i) derR_{q⁻¹} i - χ₀ (-α_i) derR_q i)`. -/
theorem Uq.eOp_charBorel (χ₀ : Multiplicative Λ →* k) (i : I) (x : List I →₀ k) :
    eOp (Uq.serreDatum k q R).toDatum ((Uq.serreDatum k q R).toDatum.charBorel χ₀) i x =
      Words.cst q C i • (χ₀ (Multiplicative.ofAdd (R.root i)) • Words.derR q⁻¹ C i x -
        χ₀ (Multiplicative.ofAdd (-R.root i)) • Words.derR q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, map_add]
    module
  | single w c =>
    induction w generalizing c with
    | nil => simp [Words.derRWord, Datum.charBorel]
    | cons j w ih =>
      have hf : ∀ y : List I →₀ k, fOp k k j y = Words.consL j y := fun y => rfl
      have hc : (Uq.serreDatum k q R).toDatum.c i = Words.cst q C i := rfl
      have hg : ∀ y : List I →₀ k, gOp (Uq.serreDatum k q R).toDatum
          ((Uq.serreDatum k q R).toDatum.charBorel χ₀) ((Uq.serreDatum k q R).toDatum.α i) y =
            χ₀ (Multiplicative.ofAdd (R.root i)) • Words.twist q⁻¹ C i y :=
        Uq.gOp_charBorel_root q R χ₀ i
      have hg' : ∀ y : List I →₀ k, gOp (Uq.serreDatum k q R).toDatum
          ((Uq.serreDatum k q R).toDatum.charBorel χ₀) (-(Uq.serreDatum k q R).toDatum.α i) y =
            χ₀ (Multiplicative.ofAdd (-R.root i)) • Words.twist q C i y :=
        Uq.gOp_charBorel_neg_root q R χ₀ i
      rw [eOp_single_cons, ih, hg, hg', hf, hc, ← Words.consL_single, Words.derR_consL,
        Words.derR_consL]
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_smul, map_sub]
        module
      · have hji : ¬ j = i := fun h => hij h.symm
        simp only [if_neg hij, if_neg hji, map_smul, map_sub, zero_add, add_zero]

/-- The span of the Serre elements and of their left multiples is stable under the skew
derivation `derR i`, when `q` is not a root of unity and some integral weight does not vanish
on the simple root `α_i`: the raising operators of the induced modules of the trivial character
and of the character of that weight both preserve this span, and `derR i` is a combination of
the two. -/
theorem Words.derR_mem_serreSub (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hR : ∃ wt : Λ →+ ℤ, wt (R.root i) ≠ 0) {x : List I →₀ k}
    (hx : x ∈ serreSub (Uq.serreDatum k q R) k) :
    Words.derR q C i x ∈ serreSub (Uq.serreDatum k q R) k := by
  obtain ⟨wt, hwt⟩ := hR
  have h1 := eOp_mem_serreSub (Uq.serreDatum k q R)
    ((Uq.serreDatum k q R).toDatum.charBorel 1) i hx
  have h2 := eOp_mem_serreSub (Uq.serreDatum k q R)
    ((Uq.serreDatum k q R).toDatum.charBorel (weightChar q wt)) i hx
  rw [Uq.eOp_charBorel] at h1 h2
  rw [MonoidHom.one_apply, MonoidHom.one_apply, one_smul, one_smul] at h1
  rw [weightChar_apply, weightChar_apply, map_neg] at h2
  have h3 := Submodule.sub_mem _ (Submodule.smul_mem _ ((q ^ wt (R.root i) : kˣ) : k) h1) h2
  have h4 : ((q ^ wt (R.root i) : kˣ) : k) • Words.cst q C i •
        (Words.derR q⁻¹ C i x - Words.derR q C i x) -
      Words.cst q C i • (((q ^ wt (R.root i) : kˣ) : k) • Words.derR q⁻¹ C i x -
        ((q ^ (-wt (R.root i)) : kˣ) : k) • Words.derR q C i x) =
      (Words.cst q C i * (((q ^ (-wt (R.root i)) : kˣ) : k) - ((q ^ wt (R.root i) : kˣ) : k))) •
        Words.derR q C i x := by
    module
  rw [h4] at h3
  refine (Submodule.smul_mem_iff _ (mul_ne_zero (Words.cst_ne_zero hq i) ?_)).1 h3
  intro h0
  have h5 : q ^ (-wt (R.root i)) = q ^ wt (R.root i) := Units.ext (sub_eq_zero.1 h0)
  have h6 := Words.zpow_injective_of_not_root hq h5
  omega

omit [DecidableEq I] in
/-- The elements of the span of the Serre elements and of their left multiples have no
component at the empty word. -/
theorem Words.apply_nil_of_mem_serreSub {x : List I →₀ k}
    (hx : x ∈ serreSub (Uq.serreDatum k q R) k) : x [] = 0 := by
  have h := vacCoeff_mk (Uq.serreDatum k q R) k x
  rw [← h, (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]

/-- The quantum Serre elements and their left multiples lie in the radical of the form on words,
when `q` is not a root of unity and every simple root is separated from zero by an integral
weight. -/
theorem Words.serreSub_le_radical (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hR : ∀ i, ∃ wt : Λ →+ ℤ, wt (R.root i) ≠ 0) :
    serreSub (Uq.serreDatum k q R) k ≤ Words.radical q C := by
  have key : ∀ (w : List I) (x : List I →₀ k), x ∈ serreSub (Uq.serreDatum k q R) k →
      Words.form q C (Finsupp.single w 1) x = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro x hx
      rw [Words.form_nil, one_mul, Words.apply_nil_of_mem_serreSub q R hx]
    | append_singleton w j ih =>
      intro x hx
      rw [← Words.snocR_single, Words.form_snocR,
        ih _ (Words.derR_mem_serreSub q R hq j (hR j) hx), mul_zero]
  intro x hx
  rw [Words.mem_radical]
  intro y
  rw [Words.form_symm]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
  | single w c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
      key w x hx, smul_zero]

end serre

end QuantumGroup
