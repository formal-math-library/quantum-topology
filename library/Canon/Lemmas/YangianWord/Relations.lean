/-
The relations between lowering operators on the simple quotient of the free lowering module.
-/
import Canon.Lemmas.YangianWord.Block
import Canon.Lemmas.YangianWord.Vandermonde
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lowering relations on the simple module

Both kinds of relations between lowering operators hold modulo the radical, for every highest
weight: the quadratic relation, whose two orders cancel, and the Serre relation, whose signed
orders add up to a multiple of a product of differences that vanishes at the right length.

## Main declarations

* `YangianWord.serreSum g h n s`: the sum over the orders of `s` of iterated brackets.
* `YangianWord.qlower_quadratic`, `YangianWord.qlower_serre`: the two relations.
-/

noncomputable section

open MvPolynomial

namespace YangianWord

section SerreSum

variable {α β : Type*} [DecidableEq α] {A : Type*} [AddCommMonoid A] [Bracket A A]

/-- The sum over the orders `a₁, …, aₙ` of a set of `n` indices of `⁅g a₁, ⁅…, ⁅g aₙ, h⁆⁆⁆`. -/
def serreSum (g : α → A) (h : A) : ℕ → Finset α → A
  | 0, _ => h
  | n + 1, s => ∑ a ∈ s, ⁅g a, serreSum g h n (s.erase a)⁆

@[simp] theorem serreSum_zero (g : α → A) (h : A) (s : Finset α) : serreSum g h 0 s = h := rfl

theorem serreSum_succ (g : α → A) (h : A) (n : ℕ) (s : Finset α) :
    serreSum g h (n + 1) s = ∑ a ∈ s, ⁅g a, serreSum g h n (s.erase a)⁆ := rfl

/-- The sum over orders is natural in the index set. -/
theorem serreSum_map [DecidableEq β] (e : β ↪ α) (g : α → A) (h : A) (n : ℕ) (s : Finset β) :
    serreSum g h n (s.map e) = serreSum (g ∘ e) h n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [serreSum_succ, Finset.sum_map, ← Finset.map_erase, ih]

end SerreSum

variable {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K) (δ : ι → ℕ → K)

omit [DecidableEq ι] in
/-- A basis word, read with labels not below a bound. -/
theorem exists_word_eq_single (w : List (ι × ℕ)) (k : ℕ) :
    ∃ (w' : List (ι × ℕ)) (m : MvPolynomial ℕ K), Finsupp.single w 1 = word w' m ∧
      (w'.map Prod.snd).Nodup ∧ (∀ x ∈ w', k ≤ x.2) ∧ m ∈ supported K (Set.Ici k) := by
  induction w generalizing k with
  | nil => exact ⟨[], monomial 0 1, (word_monomial [] 0 1).symm, by simp, by simp, one_mem _⟩
  | cons a w ih =>
    obtain ⟨j, s⟩ := a
    obtain ⟨w', m, he, hnd, hge, hm⟩ := ih (k + 1)
    have hk : k ∉ w'.map Prod.snd := fun h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact absurd (hge x hx) (by omega)
    refine ⟨(j, k) :: w', X k ^ s * m, ?_, List.nodup_cons.2 ⟨hk, hnd⟩, ?_, ?_⟩
    · rw [← lower_single, he,
        lower_word j s hk (supported_mono (fun l hl => by simp at hl ⊢; omega) hm)]
    · rintro x (_ | ⟨_, hx⟩)
      · exact le_rfl
      · exact (Nat.le_succ k).trans (hge x hx)
    · exact mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (Set.self_mem_Ici))) s)
        (supported_mono (fun l hl => by simp at hl ⊢; omega) hm)

omit [DecidableEq ι] in
/-- An operator whose values on labelled words with high labels lie in a submodule takes all
values there. -/
theorem apply_mem_of_forall_word (S : Submodule K (Word K ι)) (T : Module.End K (Word K ι))
    (k : ℕ) (h : ∀ (w : List (ι × ℕ)) (m : MvPolynomial ℕ K), (w.map Prod.snd).Nodup →
      (∀ x ∈ w, k ≤ x.2) → m ∈ supported K (Set.Ici k) → T (word w m) ∈ S)
    (y : Word K ι) : T y ∈ S := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single w c =>
    obtain ⟨w', m, he, hnd, hge, hm⟩ := exists_word_eq_single (K := K) w k
    rw [← Finsupp.smul_single_one, map_smul, he]
    exact Submodule.smul_mem _ c (h w' m hnd hge hm)

/-- The block criterion for a weighted family of orders of a block. -/
theorem linearCombination_word_mem_radical (hB : ∀ i j, B i j = B j i) (β w : List (ι × ℕ))
    (F : List (ι × ℕ) →₀ K) (g : MvPolynomial ℕ K) (hF : ∀ l ∈ F.support, l.Perm β)
    (hnd : ((β ++ w).map Prod.snd).Nodup)
    (h : Finsupp.linearCombination K (pairProd B) F = 0) :
    Finsupp.linearCombination K (fun l => word (l ++ w) g) F ∈ radical B δ := by
  have h0 : ∑ l ∈ F.support, C (F l) * g * pairProd B l = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← mul_zero g, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_C_mul]; ring
  have := sum_word_mem_radical B δ hB F.support [] β w id (fun l => C (F l) * g)
    hF (by simpa using hnd) h0
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simpa [← smul_eq_C_mul, map_smul] using this

/-- The quadratic relation, modulo the radical. -/
theorem lower_quadratic_mem_radical (hB : ∀ i j, B i j = B j i) (i j : ι) (r s : ℕ)
    (y : Word K ι) :
    (lower (i, r + 1) * lower (j, s) - lower (j, s) * lower (i, r + 1)
        - (lower (i, r) * lower (j, s + 1) - lower (j, s + 1) * lower (i, r))
        + B i j • (lower (i, r) * lower (j, s) + lower (j, s) * lower (i, r)) :
          Module.End K (Word K ι)) y ∈ radical B δ := by
  refine apply_mem_of_forall_word _ _ 2 (fun w m hnd hge hm => ?_) y
  have hw : ∀ k, k < 2 → k ∉ w.map Prod.snd := fun k hk h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact absurd (hge x hx) (by omega)
  have hm0 : m ∈ supported K ({0}ᶜ : Set ℕ) := supported_mono (fun l hl => by simp at hl ⊢; omega) hm
  have hm1 : m ∈ supported K ({1}ᶜ : Set ℕ) := supported_mono (fun l hl => by simp at hl ⊢; omega) hm
  have hX : ∀ {k l : ℕ}, k ≠ l → ∀ a, (X k ^ a : MvPolynomial ℕ K) ∈ supported K ({l}ᶜ : Set ℕ) :=
    fun h a => pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simpa using h))) a
  have huv : ∀ a b, lower (i, a) (lower (j, b) (word w m))
      = word ((i, 0) :: (j, 1) :: w) (X 0 ^ a * (X 1 ^ b * m)) := fun a b => by
    rw [lower_word j b (hw 1 (by omega)) hm1, lower_word i a
      (by simpa using hw 0 (by omega)) (mul_mem (hX (by omega) b) hm0)]
  have hvu : ∀ a b, lower (j, b) (lower (i, a) (word w m))
      = word ((j, 1) :: (i, 0) :: w) (X 0 ^ a * (X 1 ^ b * m)) := fun a b => by
    rw [lower_word i a (hw 0 (by omega)) hm0, lower_word j b
      (by simpa using hw 1 (by omega)) (mul_mem (hX (by omega) a) hm1), mul_left_comm]
  have hcrit := sum_word_mem_radical B δ hB (Finset.univ : Finset Bool) [] [(i, 0), (j, 1)] w
    (fun b => if b then [(i, 0), (j, 1)] else [(j, 1), (i, 0)])
    (fun b => X 0 ^ r * (X 1 ^ s * m) *
      if b then X 0 - X 1 + C (B i j) else -(X 0 - X 1 - C (B i j)))
    (fun b _ => by cases b <;> simp [List.Perm.swap])
    (by simpa [hnd] using And.intro (hw 0 (by omega)) (hw 1 (by omega)))
    (by
      simp only [Fintype.sum_bool, pairProd, pairFactor, pairSign, ↓reduceIte, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, zero_lt_one, not_lt_zero, Bool.false_eq_true, hB j i]
      ring)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]
    at hcrit
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    huv, hvu, smul_add, ← map_smul, smul_eq_C_mul]
  convert hcrit using 1
  simp only [mul_add, mul_sub, neg_sub, map_add, map_sub, pow_succ]
  ring_nf
  abel

variable {K : Type*} [Field K] [CharZero K] (B : ι → ι → K) (δ : ι → ℕ → K)

omit [DecidableEq ι] [CharZero K] in
/-- A letter put first minus the letter put last: the pair products of a family of orders. -/
theorem linearCombination_pairProd_cons_sub_snoc (x : ι × ℕ) (β : List (ι × ℕ))
    (F : List (ι × ℕ) →₀ K) (hF : ∀ l ∈ F.support, l.Perm β) :
    Finsupp.linearCombination K (pairProd B) (F.mapDomain (List.cons x) - F.mapDomain (· ++ [x]))
      = ((β.map (pairFactor B x)).prod - (β.map fun y => pairFactor B y x).prod)
          * Finsupp.linearCombination K (pairProd B) F := by
  rw [map_sub, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain, sub_mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, Finset.mul_sum,
    mul_smul_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
  · rw [pairProd, ((hF l hl).map _).prod_eq]
  · rw [pairProd_append_cons, List.append_nil, List.map_nil, List.prod_nil, mul_one,
      ((hF l hl).map fun y => pairFactor B y x).prod_eq, mul_comm]

omit [DecidableEq ι] [CharZero K] in
/-- The bracket with a lowering operator puts a letter first minus last. -/
theorem lie_lower_word {T : Module.End K (Word K ι)} {w : List (ι × ℕ)} {g m : MvPolynomial ℕ K}
    (i : ι) (a k : ℕ) (F : List (ι × ℕ) →₀ K)
    (h₁ : T (word w m) = Finsupp.linearCombination K (fun l => word (l ++ w) (g * m)) F)
    (h₂ : T (word ((i, a) :: w) (X a ^ k * m))
      = Finsupp.linearCombination K (fun l => word (l ++ (i, a) :: w) (g * (X a ^ k * m))) F)
    (ha : ∀ l ∈ F.support, a ∉ (l ++ w).map Prod.snd) (haw : a ∉ w.map Prod.snd)
    (hg : g ∈ supported K ({a}ᶜ : Set ℕ)) (hm : m ∈ supported K ({a}ᶜ : Set ℕ)) :
    ⁅lower (K := K) (i, k), T⁆ (word w m) = Finsupp.linearCombination K
      (fun l => word (l ++ w) (X a ^ k * g * m))
      (F.mapDomain (List.cons (i, a)) - F.mapDomain (· ++ [(i, a)])) := by
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h₁,
    lower_word i k haw hm, h₂, map_sub, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Function.comp_apply,
    List.append_assoc, List.cons_append, List.nil_append]
  congr 1 <;> refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
  · rw [lower_word i k (ha l hl) (mul_mem hg hm), mul_assoc]
  · exact congrArg (word (l ++ (i, a) :: w)) (by ring)

/-- The signed orders of a Serre block and their pair products. -/
theorem exists_serre_family (hB : ∀ i j, B i j = B j i) (i j : ι) (hd : B i i ≠ 0) (M t : ℕ)
    (r : ℕ → ℕ) : ∀ n : ℕ, ∃ c : K, (0 < n → ((n : K) - 1) * B i i + 2 * B i j = 0 → c = 0) ∧
      ∀ s : Finset ℕ, s ⊆ Finset.range M → s.card = n →
      ∃ F : List (ι × ℕ) →₀ K,
        (∀ l ∈ F.support, l.Perm ((j, M) :: s.toList.map (Prod.mk i))) ∧
        Finsupp.linearCombination K (pairProd B) F = C c * vdm K i s ∧
        ∀ (w : List (ι × ℕ)) (m : MvPolynomial ℕ K), (∀ x ∈ w, x.2 ∉ insert M s) →
          m ∈ supported K ((↑(insert M s) : Set ℕ)ᶜ) →
          serreSum (fun a => lower (K := K) (i, r a)) (lower (j, t)) n s (word w m)
            = Finsupp.linearCombination K
                (fun l => word (l ++ w) (X M ^ t * (∏ a ∈ s, X a ^ r a) * m)) F := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, fun h => absurd h (lt_irrefl 0), fun s _ hs => ?_⟩
    rw [Finset.card_eq_zero.1 hs]
    refine ⟨Finsupp.single [(j, M)] 1, fun l hl => ?_, by simp [pairProd], fun w m hw hm => ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hl)]; simp
    · have : M ∉ w.map Prod.snd := fun h => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        simpa using hw x hx
      simp [lower_word j t this (by simpa using hm)]
  | succ n ih =>
    obtain ⟨c, -, ih⟩ := ih
    refine ⟨-((n + 1 : ℕ) : K) * ((((n + 1 : ℕ) : K) - 1) * B i i + 2 * B i j) * c,
      fun _ h => by rw [h, mul_zero, zero_mul], fun s hsM hs => ?_⟩
    choose! F hperm hsum happ using fun a (ha : a ∈ s) =>
      ih (s.erase a) ((Finset.erase_subset a s).trans hsM)
        (by rw [Finset.card_erase_of_mem ha, hs]; omega)
    have hβ : ∀ a ∈ s, ((i, a) :: ((j, M) :: (s.erase a).toList.map (Prod.mk i))).Perm
        ((j, M) :: s.toList.map (Prod.mk i)) := fun a ha => by
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
      rw [← List.map_cons]
      refine List.Perm.map _ ((List.perm_ext_iff_of_nodup
        (List.nodup_cons.2 ⟨by simp, (s.erase a).nodup_toList⟩) s.nodup_toList).2 fun b => ?_)
      by_cases h : b = a <;> simp [h, ha]
    refine ⟨∑ a ∈ s, ((F a).mapDomain (List.cons (i, a))
      - (F a).mapDomain (· ++ [(i, a)])), fun l hl => ?_, ?_, fun w m hw hm => ?_⟩
    · obtain ⟨a, ha, hl⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hl)
      rcases Finset.mem_union.1 (Finsupp.support_sub hl) with h | h <;>
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      · exact ((hperm a ha l' hl').cons _).trans (hβ a ha)
      · exact (List.perm_append_singleton _ l').trans
          (((hperm a ha l' hl').cons _).trans (hβ a ha))
    · rw [map_sum, map_mul, mul_assoc, mul_comm (C c) (vdm K i s), ← mul_assoc, ← hs,
        ← sum_serre_eq B hB i j hd s M fun a ha => Finset.mem_range.1 (hsM ha), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [linearCombination_pairProd_cons_sub_snoc B _ _ _ (hperm a ha), hsum a ha, List.map_cons,
        List.prod_cons, List.map_map, Finset.prod_map_toList, List.map_cons, List.prod_cons,
        List.map_map, Finset.prod_map_toList, mul_assoc, mul_comm (C c) (vdm K i _),
        mul_comm (pairFactor B (j, M) (i, a))]
      rfl
    · rw [serreSum_succ, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hins : (↑(insert M (s.erase a)) : Set ℕ) ⊆ ↑(insert M s) :=
        Finset.coe_subset.2 (Finset.insert_subset_insert M (Finset.erase_subset a s))
      have haM : a ≠ M := fun h => by simpa [h] using hsM ha
      have haw : a ∉ w.map Prod.snd := fun h => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact hw x hx (Finset.mem_insert_of_mem ha)
      have hma : m ∈ supported K ({a}ᶜ : Set ℕ) :=
        supported_mono (Set.compl_subset_compl.2 (by simp [ha])) hm
      rw [← Finset.mul_prod_erase s _ ha, mul_left_comm (X M ^ t)]
      refine lie_lower_word i a (r a) (F a)
        (happ a ha w m (fun x hx h => hw x hx (Finset.coe_subset.1 hins h))
          (supported_mono (Set.compl_subset_compl.2 hins) hm))
        (happ a ha ((i, a) :: w) (X a ^ r a * m) ?_ ?_) (fun l hl h => ?_) haw ?_ hma
      · rintro x (_ | ⟨_, hx⟩)
        · simp [haM]
        · exact fun h => hw x hx (Finset.coe_subset.1 hins h)
      · exact mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by simp [haM]))) _)
          (supported_mono (Set.compl_subset_compl.2 hins) hm)
      · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 h
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_cons.1 ((hperm a ha l hl).subset hx) with rfl | hx
          · exact haM hxa.symm
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
            exact Finset.ne_of_mem_erase (Finset.mem_toList.1 hb) hxa
        · exact haw (List.mem_map.2 ⟨x, hx, hxa⟩)
      · refine mul_mem ?_ (prod_mem fun b hb => ?_) <;>
          refine pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ ?_)) _
        · simpa using haM.symm
        · simpa using Finset.ne_of_mem_erase hb

omit [CharZero K] in
/-- The class map carries iterated brackets of lowering operators to those of their classes. -/
theorem serreSum_qlower_mk {α : Type*} [DecidableEq α] (a : α → ι × ℕ) (b : ι × ℕ) (n : ℕ)
    (s : Finset α) (y : Word K ι) :
    serreSum (fun k => qlower B δ (a k).1 (a k).2) (qlower B δ b.1 b.2) n s (mk B δ y)
      = mk B δ (serreSum (fun k => lower (a k)) (lower b) n s y) := by
  induction n generalizing s y with
  | zero => rfl
  | succ n ih =>
    simp [serreSum_succ, Ring.lie_def, LinearMap.sum_apply, map_sum, ih]

/-- **The Serre relation of lowering operators.** -/
theorem qlower_serre (hB : ∀ i j, B i j = B j i) (i j : ι) (hd : B i i ≠ 0) {M : ℕ} (hM : 0 < M)
    (hij : ((M : K) - 1) * B i i + 2 * B i j = 0) (r : ℕ → ℕ) (t : ℕ) :
    serreSum (fun a => qlower B δ i (r a)) (qlower B δ j t) M (Finset.range M) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  rw [serreSum_qlower_mk B δ (fun a => (i, r a)) (j, t), LinearMap.zero_apply, mk_eq_zero]
  refine apply_mem_of_forall_word _ _ (M + 1) (fun w m hnd hge hm => ?_) y
  obtain ⟨c, hc, hfam⟩ := exists_serre_family B hB i j hd M t r M
  obtain ⟨F, hperm, hsum, happ⟩ := hfam _ subset_rfl (Finset.card_range M)
  rw [happ w m (fun x hx => by have := hge x hx; simp; omega)
    (supported_mono (fun l hl => by simp at hl ⊢; omega) hm)]
  refine linearCombination_word_mem_radical B δ hB _ w F _ hperm ?_ (by simp [hsum, hc hM hij])
  rw [List.map_append, List.map_cons, List.map_map, List.nodup_append]
  refine ⟨?_, hnd, fun a ha b hb => ?_⟩
  · simpa [Function.comp_def] using Finset.nodup_toList _
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := hge x hx
    simp [Function.comp_def] at ha
    omega

omit [CharZero K] in
/-- **The quadratic relation of lowering operators.** -/
theorem qlower_quadratic (hB : ∀ i j, B i j = B j i) (i j : ι) (r s : ℕ) :
    qlower B δ i (r + 1) * qlower B δ j s - qlower B δ j s * qlower B δ i (r + 1)
        - (qlower B δ i r * qlower B δ j (s + 1) - qlower B δ j (s + 1) * qlower B δ i r)
      = -B i j • (qlower B δ i r * qlower B δ j s + qlower B δ j s * qlower B δ i r) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  have h := (mk_eq_zero B δ).2 (lower_quadratic_mem_radical B δ hB i j r s y)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_add, map_sub, map_smul] at h
  simp only [neg_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, qlower_mk]
  linear_combination (norm := module) h

end YangianWord
