/-
Powers of a lowering operator on the highest vector of the simple module.
-/
import Canon.Lemmas.YangianWord.Chain
import Canon.Lemmas.YangianWord.Relations

/-!
# Nilpotency of lowering operators on the highest vector

If the series of colour `i` of the highest weight is the expansion of `P (u + d) / P u`, then a
power of `lower (i, 0)` beyond the degree of `P` sends the highest vector into the radical.

## Main declarations

* `YangianWord.sum_word_mem_radical_of_chain`: a block of one colour lies in the radical when all
  residue chains of its symmetrised pair product vanish.
* `YangianWord.single_replicate_mem_radical`: the statement for the power of a lowering operator.
-/

noncomputable section

open PowerSeries (coeff)
open MvPolynomial

namespace YangianWord

variable {ι : Type*} [DecidableEq ι]

/-- A block of one colour lies in the radical when all residue chains of the sum of its
coefficients times pair products vanish. -/
theorem sum_word_mem_radical_of_chain {K : Type*} [CommRing K] (B : ι → ι → K) (δ : ι → ℕ → K)
    (hB : ∀ i j, B i j = B j i) (i : ι) {α : Type*} (s : Finset α) (β : List (ι × ℕ))
    (hcol : ∀ x ∈ β, x.1 = i) (hnd : (β.map Prod.snd).Nodup) (π : α → List (ι × ℕ))
    (c : α → MvPolynomial ℕ K) (hπ : ∀ a ∈ s, (π a).Perm β)
    (h : ∀ l : List ℕ, l.Perm (β.map Prod.snd) → ∀ g,
      chain (series δ i) (B i i) l (g * ∑ a ∈ s, c a * pairProd B (π a)) = 0) :
    ∑ a ∈ s, word (π a) (c a) ∈ radical B δ := by
  rw [mem_radical]
  intro rs
  induction rs generalizing β π c with
  | nil =>
    rw [value_nil, Finsupp.finsetSum_apply]
    by_cases hemp : β = []
    · subst hemp
      have hnil : ∀ a ∈ s, π a = [] := fun a ha => List.perm_nil.1 (hπ a ha)
      have h1 := h [] (List.Perm.refl _) 1
      rw [chain_nil, one_mul, Finset.sum_congr rfl fun a ha => by
        rw [hnil a ha, pairProd, mul_one]] at h1
      rw [Finset.sum_congr rfl fun a ha => by rw [hnil a ha], ← Finsupp.finsetSum_apply, ← map_sum,
        h1, map_zero, Finsupp.zero_apply]
    · exact Finset.sum_eq_zero fun a ha =>
        word_apply_nil (fun he => hemp (List.nil_perm.1 (he ▸ hπ a ha))) _
  | cons rm rs ih =>
    obtain ⟨i', r⟩ := rm
    have hnd' : ∀ a ∈ s, ((π a).map Prod.snd).Nodup := fun a ha =>
      ((hπ a ha).map Prod.snd).nodup_iff.2 hnd
    rw [value_cons, map_sum, Finset.sum_congr rfl fun a ha => by
      rw [raise_word B δ i' r (hnd' a ha), List.toFinset_eq_of_perm _ _ (hπ a ha)],
      Finset.sum_comm, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨hx, rfl⟩ := hx
    obtain rfl := hcol x hx
    refine ih (β.erase x) (fun y hy => hcol y (List.mem_of_mem_erase hy))
      (hnd.sublist (List.erase_sublist.map _)) (fun a => (π a).erase x) _
      (fun a ha => (hπ a ha).erase x) fun l hl g => ?_
    set sgn := ((β.erase x).map (pairSign (K := K) x)).prod
    have hunit : sgn * sgn = 1 := by
      rw [← List.prod_map_mul]
      exact List.prod_eq_one (by simp)
    set S := PowerSeries.map C (series δ x.1) * ((β.erase x).map (blockSeries B x)).prod
    have hkey : (∑ a ∈ s, res x.2 (cartanSeries B δ x.1 (after x (π a))) (X x.2 ^ r * c a)
          * pairProd B ((π a).erase x)) * sgn
        = res x.2 S (X x.2 ^ r * ∑ a ∈ s, c a * pairProd B (π a)) := by
      rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [cartanSeries, show sgn = (((π a).erase x).map (pairSign x)).prod from
          ((((hπ a ha).erase x).map _).prod_eq).symm,
        res_block B hB (hnd' a ha) ((hπ a ha).symm.subset hx),
        (((hπ a ha).erase x).map (blockSeries B x)).prod_eq, mul_assoc (X x.2 ^ r)]
    have hperm : (x.2 :: l).Perm (β.map Prod.snd) :=
      (hl.cons _).trans ((List.perm_cons_erase hx).map Prod.snd).symm
    have hxl : x.2 ∉ l := (List.nodup_cons.1 (hperm.nodup_iff.2 hnd)).1
    have hS : S = chainSeries (series δ x.1) (B x.1 x.1) l := by
      rw [chainSeries, (hl.map _).prod_eq, List.map_map]
      refine congrArg (_ * List.prod ·) (List.map_congr_left fun y hy => ?_)
      simp [blockSeries, hcol y (List.mem_of_mem_erase hy)]
    rw [show g * (∑ a ∈ s, res x.2 (cartanSeries B δ x.1 (after x (π a))) (X x.2 ^ r * c a)
          * pairProd B ((π a).erase x)) = (g * sgn) * res x.2 S (X x.2 ^ r *
            ∑ a ∈ s, c a * pairProd B (π a)) by
      rw [← hkey, mul_assoc g, mul_comm sgn, mul_assoc _ sgn, hunit, mul_one]]
    generalize g * sgn = q
    induction q using induction_on_var x.2 with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | pow k m hm =>
      rw [mul_assoc, chain_mul_of_free _ _ fun y hy =>
          pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _
            (Set.mem_compl_singleton_iff.2 fun he : x.2 = y => hxl (he ▸ hy)))) k,
        ← res_mul_of_free hm, hS, ← chain_cons, ← mul_assoc m, h _ hperm, mul_zero]

variable {K : Type*} [Field K] [CharZero K] (B : ι → ι → K) (δ : ι → ℕ → K)

/-- All orders of a block of one colour: their pair products add up to a factorial times the
product of differences. -/
theorem exists_first_family (i : ι) (hd : B i i ≠ 0) : ∀ (n : ℕ) (s : Finset ℕ), s.card = n →
    ∃ F : List (ι × ℕ) →₀ K, (∀ l ∈ F.support, l.Perm (s.toList.map (Prod.mk i))) ∧
      Finsupp.linearCombination K (pairProd B) F = (n.factorial : MvPolynomial ℕ K) * vdm K i s ∧
      Finsupp.linearCombination K (fun _ => (1 : K)) F = n.factorial := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [Finset.card_eq_zero.1 hs]
    refine ⟨Finsupp.single [] 1, fun l hl => ?_, by simp [pairProd], by simp⟩
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hl)]; simp
  | succ n ih =>
    intro s hs
    choose! F hperm hsum hone using fun a (ha : a ∈ s) =>
      ih (s.erase a) (by rw [Finset.card_erase_of_mem ha, hs]; omega)
    refine ⟨∑ a ∈ s, (F a).mapDomain (List.cons (i, a)), fun l hl => ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hl⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hl)
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
      refine ((hperm a ha l' hl').cons _).trans ?_
      rw [← List.map_cons]
      refine List.Perm.map _ ((List.perm_ext_iff_of_nodup
        (List.nodup_cons.2 ⟨by simp, (s.erase a).nodup_toList⟩) s.nodup_toList).2 fun b => ?_)
      by_cases h : b = a <;> simp [h, ha]
    · rw [map_sum, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : MvPolynomial ℕ K),
        mul_assoc, ← hs, ← sum_first_eq B i hd s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mul_left_comm, ← hsum a ha, Finsupp.linearCombination_mapDomain]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
      rw [pairProd, ((hperm a ha l hl).map _).prod_eq, List.map_map, Finset.prod_map_toList]
      rfl
    · rw [map_sum, Finset.sum_congr rfl fun a ha => by
        rw [Finsupp.linearCombination_mapDomain, Function.comp_def, hone a ha]]
      simp [hs, Nat.factorial_succ]

/-- **Nilpotency on the highest vector.** -/
theorem single_replicate_mem_radical (hB : ∀ i j, B i j = B j i) (i : ι) (hd : B i i ≠ 0)
    {P : Polynomial K} (hP : P.Monic)
    (hδ : series δ i * (P.reverse : PowerSeries K)
      = ((P.comp (Polynomial.X + Polynomial.C (B i i))).reverse : PowerSeries K))
    {n : ℕ} (hn : P.natDegree < n) :
    Finsupp.single (List.replicate n (i, 0)) (1 : K) ∈ radical B δ := by
  obtain ⟨F, hperm, hsum, hone⟩ := exists_first_family B i hd n _ (Finset.card_range n)
  have hmem : ∑ l ∈ F.support, word l (C (F l)) ∈ radical B δ := by
    refine sum_word_mem_radical_of_chain B δ hB i F.support
      ((Finset.range n).toList.map (Prod.mk i)) (by simp) ?_ id _ hperm fun l hl g => ?_
    · simpa [Function.comp_def] using Finset.nodup_toList _
    · rw [List.map_map, show (Prod.snd ∘ Prod.mk i : ℕ → ℕ) = id from rfl, List.map_id] at hl
      have hsum' : ∑ a ∈ F.support, C (F a) * pairProd B a
          = (n.factorial : MvPolynomial ℕ K) * vdm K i (Finset.range n) := by
        rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [smul_eq_C_mul]
      rw [show (fun a => C (F a) * pairProd B (id a)) = fun a => C (F a) * pairProd B a from rfl,
        hsum', show Finset.range n = l.toFinset by
          rw [List.toFinset_eq_of_perm _ _ hl, Finset.toList_toFinset],
        ← mul_assoc]
      exact chain_vdm_eq_zero i n _ _ P hP hδ hn l (by simp [hl.length_eq])
        (hl.nodup_iff.2 (Finset.nodup_toList _)) _
  have hword : ∀ l ∈ F.support, word (K := K) l (C (F l))
      = F l • Finsupp.single (List.replicate n (i, 0)) 1 := by
    intro l hl
    rw [← mul_one (F l), map_mul, ← smul_eq_C_mul, map_smul, mul_one, C_1,
      show (1 : MvPolynomial ℕ K) = monomial 0 1 from rfl, word_monomial]
    congr 2
    refine List.eq_replicate_iff.2 ⟨by simp [exponents, (hperm l hl).length_eq], fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ((hperm l hl).subset hy)
    rfl
  rw [Finset.sum_congr rfl hword, ← Finset.sum_smul] at hmem
  have hfac : ∑ l ∈ F.support, F l = (n.factorial : K) := by
    rw [← hone, Finsupp.linearCombination_apply, Finsupp.sum]; simp
  rw [hfac] at hmem
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)).1 hmem

end YangianWord
