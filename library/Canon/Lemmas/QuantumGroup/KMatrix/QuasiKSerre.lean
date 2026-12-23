/-
The Serre condition for the recursion of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKStep
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The Serre condition for the recursion of the quasi-K-matrix

In a degree `n α_i + α_j`, `n = 1 - a_ij`, the prescribed derivatives either all vanish, or `n`
is odd and `σ` exchanges those for `derR` and for `derL`.  In the second case the functional
defined by them is invariant under the reversal of words, which changes the sign of the Serre
element, so it vanishes there (Balagović and Kolb, Lemma 6.4 and the proof of Theorem 6.10).

## Main results

* `Words.rev_serreWords`: the Serre element changes sign under reversal for an odd exponent.
* `Uq.IsQuasiKUpTo.sigma_apply_eq_self`: components on vertices fixed by `τ` and orthogonal to
  `X` are fixed by `σ`.
* `Uq.IsQuasiKUpTo.skewFunctional_serreWords`: the Serre condition.
-/

namespace QuantumGroup

open Finsupp

namespace Words

variable {I : Type*} {k : Type*} [Field k]

/-- Reversal changes the sign of a Serre element with odd exponent. -/
theorem rev_serreWords (q : kˣ) (C : CartanDatum I) {i j : I} (hn : Odd (C.serreExp i j)) :
    rev (serreWords q C i j) = -serreWords q C i j := by
  rw [serreWords, map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ C.serreExp i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [show C.serreExp i j + 1 - 1 - l = C.serreExp i j - l by omega, rev_single,
    Nat.sub_sub_self hl', qBinomial_symm _ hl', List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.reverse_replicate, List.append_assoc, List.singleton_append,
    ← single_neg, ← neg_mul]
  congr 2
  rw [show (-1 : k) ^ (C.serreExp i j - l) = -(-1) ^ l from ?_]
  have h := hn.neg_one_pow (α := k)
  rw [← Nat.sub_add_cancel hl', pow_add] at h
  rcases Nat.even_or_odd l with he | ho
  · rw [he.neg_one_pow, mul_one] at h
    rw [he.neg_one_pow, h]
  · rw [ho.neg_one_pow, mul_neg, mul_one, neg_inj] at h
    rw [ho.neg_one_pow, h, neg_neg]

end Words

namespace Uq

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

omit [DecidableEq I] in
/-- `σ` is the reversal of words on the positive part. -/
theorem sigma_eval {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} (x : List I →₀ k) :
    sigma k q R (Words.eval (k := k) (E k q R) x) =
      Words.eval (k := k) (E k q R) (Words.rev x) := by
  rw [← evalRev_E, Words.evalRev_eq_eval_rev]

/-- The form on the positive part is invariant under `σ`. -/
theorem posForm_sigma
    (hker : ∀ x : List I →₀ k,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C)
    {u v : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (hv : v ∈ posSub q (RootDatum.rootLattice C)) :
    posForm q (RootDatum.rootLattice C) (sigma k q _ u) (sigma k q _ v) =
      posForm q (RootDatum.rootLattice C) u v := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  rw [sigma_eval, sigma_eval, posForm_eval hker, posForm_eval hker, Words.form_rev]

/-- The functional of a vanishing family vanishes. -/
theorem skewFunctional_eq_zero {A : I → Uq k q (RootDatum.rootLattice C)} (hA : ∀ i, A i = 0) :
    skewFunctional A = 0 := by
  refine Finsupp.lhom_ext fun z c => ?_
  rcases z.eq_nil_or_concat' with rfl | ⟨z, l, rfl⟩
  · simp [skewFunctional]
  · rw [← Words.snocR_single, skewFunctional_snocR, hA]
    simp

/-- If `σ` exchanges the two families, the functional kills the Serre elements with odd
exponent. -/
theorem skewFunctional_serreWords_eq_zero_of_sigma
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
    {A A' : I → Uq k q (RootDatum.rootLattice C)} {μ : I →₀ ℤ}
    (hA : ∀ i, A i ∈ posSub q (RootDatum.rootLattice C) ∧
      A i ∈ gradedPart k q (RootDatum.rootLattice C) (μ - single i 1))
    (hA' : ∀ i, A' i ∈ posSub q (RootDatum.rootLattice C) ∧
      A' i ∈ gradedPart k q (RootDatum.rootLattice C) (μ - single i 1))
    (hdiag : ∀ i, μ = single i 1 → A i = A' i)
    (hcompat : ∀ i j, derRU q (RootDatum.rootLattice C) i (A' j) =
      derLU q (RootDatum.rootLattice C) j (A i))
    (hsigma : ∀ i, A' i = sigma k q _ (A i)) (h2 : (2 : k) ≠ 0) {i j : I}
    (hn : Odd (C.serreExp i j)) : skewFunctional A (Words.serreWords q C i j) = 0 := by
  have hrev : ∀ x, skewFunctional A (Words.rev x) = skewFunctional A x := by
    refine LinearMap.congr_fun (f := skewFunctional A ∘ₗ Words.rev) (Finsupp.lhom_ext fun z c => ?_)
    rcases z.eq_nil_or_concat' with rfl | ⟨z, l, rfl⟩
    · simp
    · rw [LinearMap.comp_apply, ← Words.snocR_single, Words.rev_snocR,
        skewFunctional_consL hq hrad hA hA' hdiag hcompat, skewFunctional_snocR, hsigma,
        ← sigma_eval,
        posForm_sigma (eval_E_eq_zero_iff hq hrad) (LinearMap.mem_range_self _ _) (hA l).1]
  have h := hrev (Words.serreWords q C i j)
  rw [Words.rev_serreWords q C hn, map_neg] at h
  have h' : (2 : k) * skewFunctional A (Words.serreWords q C i j) = 0 := by
    rw [two_mul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h').resolve_left h2

variable [Fintype I] {X : Set I} {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}
  {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)} {N : ℕ} {μ : I →₀ ℤ}

section

variable {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType)
  (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)

include hσ hC hw in
/-- `σ` exchanges the two right hand sides when the coefficients agree and the components of
lower degree are fixed by `σ`. -/
theorem quasiKLeft_eq_sigma_quasiKRight {i : I} (hi : i ∉ X)
    (hc : coidealBarCoeff k q C X τ w c i = ((q ^ (-(RootDatum.rootLattice C).pairing i
      (C.thetaWord τ w (single i 1))) : kˣ) : k) * c ⟨i, hi⟩)
    (h₁ : sigma k q _ (Υ (μ - (single i 1 - C.thetaWord τ w (single i 1)))) =
      Υ (μ - (single i 1 - C.thetaWord τ w (single i 1))))
    (h₂ : t ⟨i, hi⟩ = 0 ∨ sigma k q _ (Υ (μ - single i 1)) = Υ (μ - single i 1)) :
    quasiKLeft k q C X τ w c t Υ μ i = sigma k q _ (quasiKRight k q C X τ w c t Υ μ i) := by
  rw [quasiKLeft_of_notMem hi, quasiKRight_of_notMem hi, map_smul, map_add, map_smul, map_smul,
    sigma_mul, h₁, coidealBarRoot_eq_sigma hσ hC hw, sigma_sigma, hc]
  rcases h₂ with h₂ | h₂ <;> simp [h₂]

omit [DecidableEq I] [Fintype I] in
/-- A weight whose coefficient at `i` is below that of `β_i` gives no term at `i`. -/
theorem not_nonneg_sub {ν β : I →₀ ℤ} {i : I} (h : ν i < β i) : ¬ 0 ≤ ν - β := fun h' => by
  have h'' := Finsupp.le_def.mp h' i
  simp only [Finsupp.zero_apply, Finsupp.sub_apply] at h''
  omega

omit [Fintype I] in
/-- The right hand sides vanish at a vertex where the degree is too small. -/
theorem quasiK_eq_zero_of_apply_lt (hΥ : ∀ ν, ¬ 0 ≤ ν → Υ ν = 0) {i : I} (hi : i ∉ X)
    (hβ : μ i < (single i 1 - C.thetaWord τ w (single i 1) : I →₀ ℤ) i)
    (ht : t ⟨i, hi⟩ = 0 ∨ μ i < 1) :
    quasiKRight k q C X τ w c t Υ μ i = 0 ∧ quasiKLeft k q C X τ w c t Υ μ i = 0 := by
  have h₁ := hΥ _ (not_nonneg_sub hβ)
  have h₂ : t ⟨i, hi⟩ • Υ (μ - single i 1) = 0 := by
    rcases ht with ht | ht
    · rw [ht, zero_smul]
    · rw [hΥ _ (not_nonneg_sub (by rwa [single_eq_same])), smul_zero]
  rw [quasiKRight_of_notMem hi, quasiKLeft_of_notMem hi, h₁, h₂]
  simp

include hadm hw in
/-- The two right hand sides agree in the degree of a simple root. -/
theorem quasiKRight_single_eq_quasiKLeft (hΥ : ∀ ν, ¬ 0 ≤ ν → Υ ν = 0) (i : I) :
    quasiKRight k q C X τ w c t Υ (single i 1) i = quasiKLeft k q C X τ w c t Υ (single i 1) i := by
  by_cases hi : i ∈ X
  · rw [quasiKRight_of_mem hi, quasiKLeft_of_mem hi]
  have h₁ : Υ (single i 1 - (single i 1 - C.thetaWord τ w (single i 1))) = 0 :=
    hΥ _ fun h => by
      have h' := height_nonneg h
      rw [map_sub, height_single] at h'
      have := hadm.two_le_height_satakeShift hw hi
      omega
  rw [quasiKRight_of_notMem hi, quasiKLeft_of_notMem hi, h₁]
  simp

variable (h : IsQuasiKUpTo k q C X τ w c t N Υ)
include hσ hC hadm hw h

/-- A component supported on vertices fixed by `τ` and orthogonal to `X` is fixed by `σ`. -/
theorem IsQuasiKUpTo.sigma_apply_eq_self {ν : I →₀ ℤ} (hν : height ν ≤ (N : ℤ))
    (hsupp : ∀ l, ν l ≠ 0 → l ∉ X ∧ τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0) :
    sigma k q _ (Υ ν) = Υ ν := by
  classical
  have hq := pow_ne_one_of_map_X hσ
  have hker := eval_E_eq_zero_iff_mem_radical (k := k) (q := q) hC hq
  suffices key : ∀ (m : ℕ) (ν : I →₀ ℤ), height ν ≤ (m : ℤ) → m ≤ N →
      (∀ l, ν l ≠ 0 → l ∉ X ∧ τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0) →
      sigma k q _ (Υ ν) = Υ ν from key N ν hν le_rfl hsupp
  intro m
  induction m with
  | zero =>
    intro ν hm _ _
    by_cases hnn : 0 ≤ ν
    · rw [eq_zero_of_height_eq_zero hnn (le_antisymm (by exact_mod_cast hm) (height_nonneg hnn)),
        h.apply_zero, sigma_one]
    · rw [h.apply_of_not_nonneg ν hnn, map_zero]
  | succ m ih =>
    intro ν hm hmN hsupp
    push_cast at hm
    rcases eq_or_ne ν 0 with rfl | hν0
    · rw [h.apply_zero, sigma_one]
    have hνN : height ν ≤ (N : ℤ) := by omega
    have hpos := h.mem_posSub ν hνN
    have hdeg := h.mem_gradedPart ν hνN
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_gradedPart_of_derRU_eq_zero hq (fun y hy => (hker y).mpr hy)
      (Submodule.sub_mem _ (sigma_mem_posSub hpos) hpos)
      (Submodule.sub_mem _ (sigma_mem_gradedPart hdeg) hdeg) hν0 fun l => ?_
    have hswap : derRU q (RootDatum.rootLattice C) l (sigma k q _ (Υ ν)) =
        sigma k q _ (derLU q (RootDatum.rootLattice C) l (Υ ν)) := by
      have h' := congrArg (sigma k q (RootDatum.rootLattice C))
        (sigma_derRU hq hker l (sigma_mem_posSub hpos))
      rwa [sigma_sigma, sigma_sigma] at h'
    rw [map_sub, hswap, h.derRU_apply ν hνN, h.derLU_apply ν hνN, sub_eq_zero]
    by_cases hlX : l ∈ X
    · rw [quasiKRight_of_mem hlX, quasiKLeft_of_mem hlX, map_zero]
    by_cases hl : τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0
    · have hθ := C.thetaWord_single_eq_neg hw.1 hl.1 hl.2
      have hsub : ∀ n : ℤ, ∀ a, (ν - single l n : I →₀ ℤ) a ≠ 0 →
          a ∉ X ∧ τ a = a ∧ ∀ b ∈ X, C.cartan a b = 0 := fun n a ha => by
        by_cases hal : a = l
        · exact hal ▸ ⟨hlX, hl⟩
        · exact hsupp a (by simpa [single_eq_of_ne hal] using ha)
      have h₁ : sigma k q _ (Υ (ν - (single l 1 - C.thetaWord τ w (single l 1)))) =
          Υ (ν - (single l 1 - C.thetaWord τ w (single l 1))) := by
        have h2 : (single l 1 - C.thetaWord τ w (single l 1) : I →₀ ℤ) = single l 2 := by
          rw [hθ, sub_neg_eq_add, ← single_add, one_add_one_eq_two]
        rw [h2]
        exact ih _ (by rw [map_sub, height_single]; omega) (by omega) (hsub 2)
      have h₂ := ih (ν - single l 1) (height_sub_single_le hm l) (by omega) (hsub 1)
      have hτl : τ l ∉ X := hl.1.symm ▸ hlX
      rw [quasiKLeft_eq_sigma_quasiKRight hσ hC hw hlX (by
        rw [coidealBarCoeff_of_notMem hτl, show (⟨τ l, hτl⟩ : {i // i ∉ X}) = ⟨l, hlX⟩ from
          Subtype.ext hl.1]) h₁ (Or.inr h₂), sigma_sigma]
    · have hνl : ν l = 0 := by
        by_contra hne
        exact hl (hsupp l hne).2
      obtain ⟨hR, hL⟩ := quasiK_eq_zero_of_apply_lt (c := c) h.apply_of_not_nonneg hlX
        (by rw [hνl]; exact one_pos.trans_le (hadm.one_le_satakeShift_apply hw hlX))
        (Or.inr (by rw [hνl]; exact one_pos))
      rw [hR, hL, map_zero]

omit hσ in
/-- A component of degree `m α_i + α_j` vanishes for `i` and `j` fixed by `τ`, `i` orthogonal to
`X` and `t_j = 0`. -/
theorem IsQuasiKUpTo.apply_eq_zero_of_param_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) (hi : i ∉ X) (hj : j ∉ X) (hτi : τ i = i) (hτj : τ j = j)
    (hperp : ∀ a ∈ X, C.cartan i a = 0) (htj : t ⟨j, hj⟩ = 0) (m : ℕ)
    (hm : (m : ℤ) + 1 ≤ N) : Υ (single i (m : ℤ) + single j 1) = 0 := by
  classical
  have hθ := C.thetaWord_single_eq_neg hw.1 hτi hperp
  have hev : ∀ (m : ℤ) (l : I), (single i m + single j 1 : I →₀ ℤ) l =
      (if l = i then m else 0) + (if l = j then 1 else 0) := fun m l => by
    simp [single_apply, eq_comm]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  set ν : I →₀ ℤ := single i (m : ℤ) + single j 1 with hνdef
  have hνN : height ν ≤ (N : ℤ) := by
    rw [map_add, height_single, height_single]
    omega
  have hν0 : ν ≠ 0 := fun h0 => by
    have h1 := DFunLike.congr_fun h0 j
    rw [hνdef, hev, if_neg hij.symm, if_pos rfl] at h1
    simp at h1
  refine eq_zero_of_mem_gradedPart_of_derRU_eq_zero hq
    (fun y hy => (eval_E_eq_zero_iff_mem_radical hC hq y).mpr hy) (h.mem_posSub ν hνN)
    (h.mem_gradedPart ν hνN) hν0 fun l => ?_
  rw [h.derRU_apply ν hνN]
  by_cases hlX : l ∈ X
  · exact quasiKRight_of_mem hlX
  by_cases hlj : l = j
  · subst hlj
    exact (quasiK_eq_zero_of_apply_lt h.apply_of_not_nonneg hlX
      (by rw [hadm.satakeShift_apply_self hw hlX hτj, hνdef, hev, if_neg hij.symm, if_pos rfl]
          norm_num) (Or.inl htj)).1
  by_cases hli : l = i
  · subst hli
    have hlow : ∀ d : ℕ, 0 < d → Υ (ν - single l (d : ℤ)) = 0 := fun d hd => by
      by_cases hdm : d ≤ m
      · have heq : ν - single l (d : ℤ) = single l ((m - d : ℕ) : ℤ) + single j 1 := by
          rw [hνdef, Nat.cast_sub hdm, single_sub]
          abel
        rw [heq]
        exact ih (m - d) (by omega) (by omega)
      · exact h.apply_of_not_nonneg _ (not_nonneg_sub
          (by rw [hνdef, hev, if_pos rfl, if_neg hij, single_eq_same]; omega))
    have h1 := hlow 1 one_pos
    have h2 := hlow 2 two_pos
    rw [Nat.cast_one] at h1
    rw [quasiKRight_of_notMem hlX, hθ, sub_neg_eq_add, ← single_add, one_add_one_eq_two, h1,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, h2]
    simp
  have hνl : ν l = 0 := by rw [hνdef, hev, if_neg hli, if_neg hlj, add_zero]
  exact (quasiK_eq_zero_of_apply_lt h.apply_of_not_nonneg hlX
    (by rw [hνl]; exact one_pos.trans_le (hadm.one_le_satakeShift_apply hw hlX))
    (Or.inr (by rw [hνl]; exact one_pos))).1

/-- The Serre condition for the right hand sides of the recursion. -/
theorem IsQuasiKUpTo.skewFunctional_serreWords
    (hcs : C.IsWordAdmissibleParameters X τ w c t) (hμ : height μ ≤ (N : ℤ) + 1) {i j : I}
    (hij : i ≠ j) (hdeg : C.serreExp i j • single i 1 + single j 1 = μ) :
    skewFunctional (fun l => quasiKRight k q C X τ w c t Υ μ l) (Words.serreWords q C i j) = 0 := by
  classical
  have hq := pow_ne_one_of_map_X hσ
  have : CharZero k := charZero_of_injective_ringHom σ.injective
  have hct : ∀ l, t l ≠ 0 → τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0 := fun l hl => (hcs.2.2 l hl).1
  set n := C.serreExp i j with hn
  have haij : C.cartan i j ≤ 0 := C.cartan_nonpos i j hij
  have hnz : (n : ℤ) = 1 - C.cartan i j := by
    rw [hn, CartanDatum.serreExp, Int.toNat_of_nonneg (by omega)]
  have hμe : μ = single i (n : ℤ) + single j 1 := by
    rw [← hdeg, ← natCast_zsmul, smul_single, smul_eq_mul, mul_one]
  have hev : ∀ l, μ l = (if l = i then (n : ℤ) else 0) + (if l = j then 1 else 0) := fun l => by
    rw [hμe]; simp [single_apply, eq_comm]
  suffices hclaim : (∀ l, quasiKRight k q C X τ w c t Υ μ l = 0) ∨ (Odd n ∧ ∀ l,
      quasiKLeft k q C X τ w c t Υ μ l = sigma k q _ (quasiKRight k q C X τ w c t Υ μ l)) by
    rcases hclaim with hzero | ⟨hodd, hsig⟩
    · rw [skewFunctional_eq_zero hzero]; rfl
    · exact skewFunctional_serreWords_eq_zero_of_sigma hq
        (fun y hy => (eval_E_eq_zero_iff_mem_radical hC hq y).mpr hy)
        (fun l => (h.quasiK_mem hσ hC hadm hw hμ l).1)
        (fun l => (h.quasiK_mem hσ hC hadm hw hμ l).2)
        (fun l hl => by
          rw [hl]
          exact quasiKRight_single_eq_quasiKLeft hadm hw h.apply_of_not_nonneg l)
        (fun a b => h.derRU_quasiKLeft hσ hC hadm hw hμ a b) hsig two_ne_zero hodd
  -- vertices other than `i` and `j` give no term
  have hother : ∀ l, l ∉ X → l ≠ i → l ≠ j →
      quasiKRight k q C X τ w c t Υ μ l = 0 ∧ quasiKLeft k q C X τ w c t Υ μ l = 0 :=
    fun l hl hli hlj => by
      have h0 : μ l = 0 := by rw [hev, if_neg hli, if_neg hlj, add_zero]
      exact quasiK_eq_zero_of_apply_lt h.apply_of_not_nonneg hl
        (by rw [h0]; exact one_pos.trans_le (hadm.one_le_satakeShift_apply hw hl))
        (Or.inr (by rw [h0]; exact one_pos))
  have hsingle : ∀ l (hl : l ∉ X), μ l = 1 → τ l = l → t ⟨l, hl⟩ = 0 →
      quasiKRight k q C X τ w c t Υ μ l = 0 := fun l hl h1 hτl htl =>
    (quasiK_eq_zero_of_apply_lt h.apply_of_not_nonneg hl
      (by rw [h1, hadm.satakeShift_apply_self hw hl hτl]; norm_num) (Or.inl htl)).1
  have hμi : μ i = n := by rw [hev, if_pos rfl, if_neg hij, add_zero]
  have hμj : μ j = 1 := by rw [hev, if_neg hij.symm, if_pos rfl, zero_add]
  by_cases hθ : C.thetaWord τ w μ = -μ
  swap
  · refine Or.inl fun l => by_contra fun hl => hθ ?_
    exact thetaWord_eq_neg_of_quasiKRight_ne_zero hadm hw hct hl
      (h.thetaWord_eq_neg _ (height_sub_single_le hμ l))
      (h.thetaWord_eq_neg _ (height_sub_satakeShift_le hadm hw hμ
        fun hmem => hl (quasiKRight_of_mem hmem)))
  rw [hμe] at hθ
  rcases hadm.serre_cases hw hij (by omega) hθ with ⟨hiX, hjX, hτj, hne⟩ |
      ⟨hjX, hiX, hτi, hn1, hne⟩ | ⟨hiX, hjX, hpi, hpj, hτ⟩
  · refine Or.inl fun l => ?_
    by_cases hlX : l ∈ X
    · exact quasiKRight_of_mem hlX
    by_cases hlj : l = j
    · subst hlj
      exact hsingle l hlX hμj hτj (by_contra fun h0 => hne
        (C.thetaWord_single_eq_neg hw.1 hτj (hct ⟨l, hlX⟩ h0).2))
    · exact (hother l hlX (fun e => hlX (e ▸ hiX)) hlj).1
  · refine Or.inl fun l => ?_
    by_cases hlX : l ∈ X
    · exact quasiKRight_of_mem hlX
    by_cases hli : l = i
    · subst hli
      exact hsingle l hlX (hμi.trans hn1) hτi (by_contra fun h0 => hne
        (C.thetaWord_single_eq_neg hw.1 hτi (hct ⟨l, hlX⟩ h0).2))
    · exact (hother l hlX hli (fun e => hlX (e ▸ hjX))).1
  rcases hτ with ⟨hτi, hτj⟩ | ⟨hτij, hn1⟩
  · rcases Nat.even_or_odd n with heven | hodd
    · have htj : t ⟨j, hjX⟩ = 0 := by_contra fun h0 => by
        have he := (hcs.2.2 ⟨j, hjX⟩ h0).2 ⟨i, hiX⟩ hτi hpi fun e => hij (congrArg Subtype.val e)
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := heven
        simp only at ha
        omega
      refine Or.inl fun l => ?_
      by_cases hlX : l ∈ X
      · exact quasiKRight_of_mem hlX
      by_cases hlj : l = j
      · subst hlj; exact hsingle l hlX hμj hτj htj
      by_cases hli : l = i
      · subst hli
        obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by rcases heven with ⟨b, hb⟩; omega⟩
        have hN : (m : ℤ) + 2 ≤ N := by
          rw [hμe, map_add, height_single, height_single] at hμ
          omega
        have h1 : μ - single l 1 = single l ((m + 1 : ℕ) : ℤ) + single j 1 := by
          rw [hμe, hm, add_sub_right_comm, ← single_sub]
          push_cast
          ring_nf
        have h2 : μ - (single l 1 - C.thetaWord τ w (single l 1)) =
            single l (m : ℤ) + single j 1 := by
          rw [hμe, hm, C.thetaWord_single_eq_neg hw.1 hτi hpi, sub_neg_eq_add, ← single_add,
            add_sub_right_comm, ← single_sub]
          push_cast
          ring_nf
        rw [quasiKRight_of_notMem hlX, h1, h2,
          h.apply_eq_zero_of_param_eq_zero hC hadm hw hq hij hlX hjX hτi hτj hpi htj m (by omega),
          h.apply_eq_zero_of_param_eq_zero hC hadm hw hq hij hlX hjX hτi hτj hpi htj (m + 1)
            (by push_cast; omega)]
        simp
      exact (hother l hlX hli hlj).1
    · refine Or.inr ⟨hodd, fun l => ?_⟩
      by_cases hlX : l ∈ X
      · rw [quasiKRight_of_mem hlX, quasiKLeft_of_mem hlX, map_zero]
      by_cases hlij : l = i ∨ l = j
      · have hl : τ l = l ∧ ∀ a ∈ X, C.cartan l a = 0 := by
          rcases hlij with e | e <;> subst e
          exacts [⟨hτi, hpi⟩, ⟨hτj, hpj⟩]
        have hsupp : ∀ m : ℤ, ∀ a, (μ - single l m : I →₀ ℤ) a ≠ 0 →
            a ∉ X ∧ τ a = a ∧ ∀ b ∈ X, C.cartan a b = 0 := fun m a ha => by
          by_cases hai : a = i
          · exact hai ▸ ⟨hiX, hτi, hpi⟩
          by_cases haj : a = j
          · exact haj ▸ ⟨hjX, hτj, hpj⟩
          have hal : a ≠ l := by rcases hlij with e | e <;> subst e <;> assumption
          exact absurd (by rw [Finsupp.sub_apply, hev, if_neg hai, if_neg haj,
            single_eq_of_ne hal, add_zero, sub_zero]) ha
        have hβ : (single l 1 - C.thetaWord τ w (single l 1) : I →₀ ℤ) = single l 2 := by
          rw [C.thetaWord_single_eq_neg hw.1 hl.1 hl.2, sub_neg_eq_add, ← single_add,
            one_add_one_eq_two]
        have hτl : τ l ∉ X := hl.1.symm ▸ hlX
        refine quasiKLeft_eq_sigma_quasiKRight hσ hC hw hlX ?_ ?_ (Or.inr ?_)
        · rw [coidealBarCoeff_of_notMem hτl, show (⟨τ l, hτl⟩ : {i // i ∉ X}) = ⟨l, hlX⟩ from
            Subtype.ext hl.1]
        · have hh := height_sub_satakeShift_le hadm hw hμ hlX
          rw [hβ] at hh ⊢
          exact h.sigma_apply_eq_self hσ hC hadm hw hh (hsupp 2)
        · exact h.sigma_apply_eq_self hσ hC hadm hw (height_sub_single_le hμ l) (hsupp 1)
      · obtain ⟨hR, hL⟩ := hother l hlX (fun e => hlij (Or.inl e)) (fun e => hlij (Or.inr e))
        rw [hR, hL, map_zero]
  · refine Or.inr ⟨by rw [show n = 1 by omega]; exact odd_one, fun l => ?_⟩
    have hθi : C.thetaWord τ w (single i 1) = -single j 1 := by
      rw [C.thetaWord_single, hτij, C.wordProd_single_of_orthogonal fun a ha =>
        C.cartan_eq_zero_symm (hpj a (hw.1 a ha))]
    have ha0 : C.cartan i j = 0 := by omega
    have hji : τ j = i := by rw [← hτij, hadm.involutive i]
    have hpair : (RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1)) = 0 := by
      rw [hθi, map_neg, rootLattice_pairing_single, C.cartan_eq_zero_symm ha0]
      simp
    have hceq : c ⟨i, hiX⟩ = c ⟨j, hjX⟩ := hcs.2.1 ⟨i, hiX⟩ ⟨j, hjX⟩ hτij hij.symm hpair
    have htz : ∀ (l : I) (hl : l ∉ X), τ l ≠ l → t ⟨l, hl⟩ = 0 := fun l hl hne =>
      by_contra fun h0 => hne (hct _ h0).1
    have hνi : μ - (single i 1 - C.thetaWord τ w (single i 1)) = 0 := by
      rw [hμe, hθi, hn1]
      abel
    by_cases hlX : l ∈ X
    · rw [quasiKRight_of_mem hlX, quasiKLeft_of_mem hlX, map_zero]
    by_cases hli : l = i
    · subst hli
      refine quasiKLeft_eq_sigma_quasiKRight hσ hC hw hlX ?_ (by rw [hνi, h.apply_zero, sigma_one])
        (Or.inl (htz l hlX (by rw [hτij]; exact hij.symm)))
      have hτl : τ l ∉ X := hτij.symm ▸ hjX
      rw [coidealBarCoeff_of_notMem hτl, show (⟨τ l, hτl⟩ : {i // i ∉ X}) = ⟨j, hjX⟩ from
        Subtype.ext hτij, hceq]
    by_cases hlj : l = j
    · subst hlj
      have hβ : (single l 1 - C.thetaWord τ w (single l 1) : I →₀ ℤ) =
          single i 1 - C.thetaWord τ w (single i 1) := by
        have hh := hadm.satakeShift_apply hw i
        rwa [hτij] at hh
      refine quasiKLeft_eq_sigma_quasiKRight hσ hC hw hlX ?_
        (by rw [hβ, hνi, h.apply_zero, sigma_one]) (Or.inl (htz l hlX (by rw [hji]; exact hij)))
      have hτl : τ l ∉ X := hji.symm ▸ hiX
      rw [coidealBarCoeff_of_notMem hτl, show (⟨τ l, hτl⟩ : {i // i ∉ X}) = ⟨i, hiX⟩ from
        Subtype.ext hji, hceq]
    obtain ⟨hR, hL⟩ := hother l hlX hli hlj
    rw [hR, hL, map_zero]

end

end Uq

end QuantumGroup
