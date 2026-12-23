import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Domains of subexponential growth are Ore domains

If two elements of a domain have no common left multiple, their words of each length `n` are
linearly independent, so they cannot lie in the span of fewer than `2 ^ n` elements. In particular
an algebra filtered by the spans of polynomially many spanning elements is an Ore domain.

## Main results

* `Algebra.nonempty_oreSet_of_words_mem_span`
* `Algebra.nonempty_oreSet_of_polynomial_growth`
* `RingEquiv.nonempty_oreSet`
-/

open scoped nonZeroDivisors Pointwise

namespace Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Two elements without common left multiples have linearly independent words of each length. -/
theorem linearIndependent_words_of_no_common_multiple [NoZeroDivisors A]
    (hinj : Function.Injective (algebraMap R A)) {a c : A} (hc : c ≠ 0)
    (hno : ∀ x y : A, x * a = y * c → x = 0) (n : ℕ) :
    LinearIndependent R
      fun f : Fin n → Bool => (List.ofFn fun i => bif f i then a else c).prod := by
  induction n with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fintype.sum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj, List.ofFn_zero,
      List.prod_nil, ← algebraMap_eq_smul_one] at hg
    exact hinj (hg.trans (map_zero _).symm)
  | succ n ih =>
    set g := fun f : Fin n → Bool => (List.ofFn fun i => bif f i then a else c).prod
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro r hr f
    set X := ∑ f : Fin n → Bool, r (Fin.snoc f true) • g f
    set Y := ∑ f : Fin n → Bool, r (Fin.snoc f false) • g f
    have hsnoc : ∀ (f : Fin n → Bool) (e : Bool),
        (List.ofFn fun i => bif (Fin.snoc f e : Fin (n + 1) → Bool) i then a else c).prod =
          g f * bif e then a else c := fun f e => by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp [g]
    have hXY : X * a + Y * c = 0 := by
      rw [← hr, ← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, Finset.sum_mul, Finset.sum_mul]
      simp only [Fin.snocEquiv_apply, hsnoc, smul_mul_assoc, cond_true, cond_false]
      rfl
    have hX : X = 0 := hno X (-Y) (by rw [neg_mul, eq_neg_iff_add_eq_zero, hXY])
    have hY : Y = 0 := by simpa [hX, hc] using hXY
    rw [← Fin.snoc_init_self f]
    cases f (Fin.last n)
    · exact ih _ hY _
    · exact ih _ hX _

/-- A domain over `R` in which, for every two elements, the words of some length `n` in them lie in
the span of fewer than `2 ^ n` elements satisfies the left Ore condition. -/
theorem nonempty_oreSet_of_words_mem_span [Nontrivial R] [IsDomain A]
    (hinj : Function.Injective (algebraMap R A))
    (h : ∀ a c : A, ∃ (n : ℕ) (T : Finset A), T.card < 2 ^ n ∧
      (Submodule.span R ({a, c} : Set A)) ^ n ≤ Submodule.span R (T : Set A)) :
    Nonempty (OreLocalization.OreSet A⁰) := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  rintro r ⟨s, hs⟩
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, 1, by simp⟩
  by_contra hcon
  push Not at hcon
  have hno : ∀ x y : A, x * r = y * s → x = 0 := fun x y hxy => by
    by_contra hx
    exact hcon y ⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩ hxy
  obtain ⟨n, T, hT, hle⟩ := h r s
  have hli := linearIndependent_words_of_no_common_multiple hinj
    (nonZeroDivisors.ne_zero hs) hno n
  have hmem : Set.range (fun f : Fin n → Bool => (List.ofFn fun i => bif f i then r else s).prod) ⊆
      Submodule.span R (T : Set A) := by
    rintro _ ⟨f, rfl⟩
    refine hle ?_
    rw [Submodule.pow_eq_span_pow_set]
    exact Submodule.subset_span (Set.mem_pow.2 ⟨fun i => ⟨bif f i then r else s,
      Submodule.subset_span (by cases f i <;> simp)⟩, rfl⟩)
  have hcard := linearIndependent_le_span' _ hli (T : Set A) hmem
  simp only [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] at hcard
  omega

/-- A domain over `R` spanned by elements with a weight, multiplicatively filtered by it, with
polynomially many of each bounded weight, satisfies both Ore conditions. -/
theorem nonempty_oreSet_of_polynomial_growth [Nontrivial R] [IsDomain A] {ι : Type*}
    (hinj : Function.Injective (algebraMap R A)) (b : ι → A) (w : ι → ℕ)
    (hspan : Submodule.span R (Set.range b) = ⊤)
    (hmul : ∀ i j, b i * b j ∈ Submodule.span R (b '' {k | w k ≤ w i + w j}))
    (C k : ℕ) (hfin : ∀ n, ∃ s : Finset ι, s.card ≤ C * (n + 1) ^ k ∧ ∀ i, w i ≤ n → i ∈ s) :
    Nonempty (OreLocalization.OreSet A⁰) ∧ Nonempty (OreLocalization.OreSet Aᵐᵒᵖ⁰) := by
  classical
  let F : ℕ → Submodule R A := fun n => Submodule.span R (b '' {i | w i ≤ n})
  have hFmul : ∀ m n, F m * F n ≤ F (m + n) := by
    intro m n
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact Submodule.span_mono (Set.image_mono fun l hl => le_trans hl (Nat.add_le_add hi hj))
      (hmul i j)
  have hmem : ∀ a : A, ∃ d, a ∈ F d := by
    intro a
    have ha : a ∈ Submodule.span R (Set.range b) := hspan ▸ Submodule.mem_top
    obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ha
    exact ⟨f.support.sup w, Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, show w i ≤ _ from Finset.le_sup hi, rfl⟩)⟩
  have hgrow : ∀ a c : A, ∃ (n : ℕ) (T : Finset A), T.card < 2 ^ n ∧
      (Submodule.span R ({a, c} : Set A)) ^ n ≤ Submodule.span R (T : Set A) := by
    intro a c
    obtain ⟨da, hda⟩ := hmem a
    obtain ⟨dc, hdc⟩ := hmem c
    set d := max da dc
    have hV : Submodule.span R ({a, c} : Set A) ≤ F d := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Submodule.span_mono (Set.image_mono fun l (hl : w l ≤ da) =>
          show w l ≤ d from hl.trans (le_max_left _ _)) hda,
        Submodule.span_mono (Set.image_mono fun l (hl : w l ≤ dc) =>
          show w l ≤ d from hl.trans (le_max_right _ _)) hdc⟩
    have hpow : ∀ n, (Submodule.span R ({a, c} : Set A)) ^ (n + 1) ≤ F ((n + 1) * d) := by
      intro n
      induction n with
      | zero => simpa using hV
      | succ n ih =>
        rw [pow_succ, Nat.succ_mul]
        exact (mul_le_mul' ih hV).trans (hFmul _ _)
    obtain ⟨n, hn⟩ : ∃ n, C * (d + 1) ^ k * (n + 1 + 1) ^ k < 2 ^ (n + 1) := by
      have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two).comp
        (Filter.tendsto_add_atTop_nat 2)
      obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 ht (1 / (2 * C * (d + 1) ^ k + 1))
        (by positivity)).imp fun N hN => hN N le_rfl
      refine ⟨n, ?_⟩
      rw [Function.comp_apply, dist_zero_right, Real.norm_of_nonneg (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
      have hC : ((C * (d + 1) ^ k * (n + 1 + 1) ^ k : ℕ) : ℝ) < 2 ^ (n + 1) := by
        have h2 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
        have h3 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ k := by positivity
        push_cast at hn h3 ⊢
        rw [h2] at hn
        have h4 : (n : ℝ) + 1 + 1 = n + 2 := by ring
        rw [h4]
        nlinarith
      exact_mod_cast hC
    obtain ⟨s, hs, hall⟩ := hfin ((n + 1) * d)
    refine ⟨n + 1, s.image b, ?_, (hpow n).trans (Submodule.span_mono ?_)⟩
    · refine lt_of_le_of_lt (Finset.card_image_le.trans (hs.trans ?_)) hn
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    · rw [Finset.coe_image]
      exact Set.image_mono fun i hi => Finset.mem_coe.2 (hall i hi)
  refine ⟨nonempty_oreSet_of_words_mem_span hinj hgrow,
    nonempty_oreSet_of_words_mem_span (R := R) ?_ fun a c => ?_⟩
  · exact fun x y hxy => hinj (MulOpposite.op_injective hxy)
  · obtain ⟨n, T, hT, hle⟩ := hgrow a.unop c.unop
    refine ⟨n, T.map ⟨MulOpposite.op, MulOpposite.op_injective⟩, by rwa [Finset.card_map], ?_⟩
    have := Submodule.map_mono (f := (MulOpposite.opLinearEquiv R).toLinearMap) hle
    rw [Submodule.map_op_pow, Submodule.map_span, Submodule.map_span] at this
    simpa [Set.image_insert_eq] using this

end Algebra

/-- The Ore condition for a domain passes along isomorphisms. -/
theorem RingEquiv.nonempty_oreSet {A B : Type*} [Ring A] [Ring B] [IsDomain A] (e : A ≃+* B)
    (h : Nonempty (OreLocalization.OreSet A⁰)) : Nonempty (OreLocalization.OreSet B⁰) := by
  have := e.symm.toMulEquiv.isDomain A
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors] at h ⊢
  rintro r ⟨s, hs⟩
  have hs' : e.symm s ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero
    (e.symm.map_ne_zero_iff.2 (nonZeroDivisors.ne_zero hs))
  obtain ⟨r', ⟨s', hs''⟩, he⟩ := h (e.symm r) ⟨_, hs'⟩
  refine ⟨e r', ⟨e s', mem_nonZeroDivisors_of_ne_zero
    (e.map_ne_zero_iff.2 (nonZeroDivisors.ne_zero hs''))⟩, ?_⟩
  simpa using congrArg e he
