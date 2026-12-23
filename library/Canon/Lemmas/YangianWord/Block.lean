/-
Combinations of the orders of a block of letters that lie in the radical.
-/
import Canon.Lemmas.YangianWord.Labelled
import Canon.Lemmas.YangianWord.Radical

/-!
# The block criterion

Fix a block of labelled letters inside a labelled word and combine its orders with polynomial
coefficients `c`.  Give each order the product over its pairs `k` before `l` of
`± (z k - z l - B k l)`, the sign comparing the labels.  If the sum of the coefficients times these
products vanishes then the combination lies in the radical of the free lowering module: removing
a letter of the block turns this sum into its residue.

## Main declarations

* `YangianWord.pairProd B w`: the product over the pairs of a labelled word.
* `YangianWord.res_block`: the effect of removing one letter on it.
* `YangianWord.sum_word_mem_radical`: the criterion.
-/

noncomputable section

open PowerSeries (coeff)
open MvPolynomial

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*} (B : ι → ι → K) (δ : ι → ℕ → K)

/-- The sign comparing the labels of two letters. -/
def pairSign (x y : ι × ℕ) : MvPolynomial ℕ K :=
  if x.2 < y.2 then 1 else -1

/-- The factor of an ordered pair of letters. -/
def pairFactor (x y : ι × ℕ) : MvPolynomial ℕ K :=
  pairSign x y * (X x.2 - X y.2 - C (B x.1 y.1))

/-- The product of the factors of all pairs of a word. -/
def pairProd : List (ι × ℕ) → MvPolynomial ℕ K
  | [] => 1
  | x :: w => (w.map (pairFactor B x)).prod * pairProd w

@[simp] theorem pairSign_mul_self (x y : ι × ℕ) :
    (pairSign x y : MvPolynomial ℕ K) * pairSign x y = 1 := by
  unfold pairSign; split <;> simp

/-- Splitting off one letter from the product over pairs. -/
theorem pairProd_append_cons (l₁ l₂ : List (ι × ℕ)) (x : ι × ℕ) :
    pairProd B (l₁ ++ x :: l₂) = pairProd B (l₁ ++ l₂)
      * ((l₁.map fun y => pairFactor B y x).prod * (l₂.map (pairFactor B x)).prod) := by
  induction l₁ with
  | nil => simp [pairProd, mul_comm]
  | cons y l₁ ih =>
    simp only [List.cons_append, pairProd, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]
    ring

/-- The product over pairs involves only the labels. -/
theorem pairProd_mem_supported {t : Set ℕ} {w : List (ι × ℕ)} (hw : ∀ x ∈ w, x.2 ∈ t) :
    pairProd B w ∈ supported K t := by
  induction w with
  | nil => exact one_mem _
  | cons x w ih =>
    refine mul_mem (list_prod_mem fun y hy => ?_) (ih fun y hy => hw y (by simp [hy]))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    refine mul_mem ?_ (sub_mem (sub_mem ?_ ?_) ((supported K t).algebraMap_mem _))
    · unfold pairSign; split
      · exact one_mem _
      · exact neg_mem (one_mem _)
    · exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (hw x (by simp)))
    · exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (hw z (by simp [hz])))

/-- The series that a letter `y` contributes to the residue in a letter `x` of one block. -/
def blockSeries (x y : ι × ℕ) : PowerSeries (MvPolynomial ℕ K) :=
  PowerSeries.X * geom (X y.2 - C (B x.1 y.1))

/-- Transfer factors turn into block series at the cost of a linear factor of the argument. -/
theorem res_pass_list (x : ι × ℕ) (l : List (ι × ℕ)) (hl : x.2 ∉ l.map Prod.snd)
    (U : PowerSeries (MvPolynomial ℕ K)) (g : MvPolynomial ℕ K) :
    res x.2 (U * (l.map (passLabel B x.1)).prod) g
      = res x.2 (U * (l.map (blockSeries B x)).prod)
          ((l.map fun y => X x.2 - X y.2 - C (B x.1 y.1)).prod * g) := by
  induction l generalizing U g with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc U, ih hl.2, sub_sub, mul_assoc (X x.2 - _),
      show U * (blockSeries B x y * (l.map (blockSeries B x)).prod)
        = PowerSeries.X * (U * geom (X y.2 - C (B x.1 y.1)) * (l.map (blockSeries B x)).prod) by
          rw [blockSeries]; ring,
      res_X_mul_series]
    · congr 2
      rw [passLabel, transfer]; ring
    · exact add_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (Ne.symm hl.1)))
        ((supported K _).algebraMap_mem _)

/-- Block series of the letters before `x` cancel against linear factors of the argument. -/
theorem res_cancel_list (x : ι × ℕ) (l : List (ι × ℕ)) (hl : x.2 ∉ l.map Prod.snd)
    (U : PowerSeries (MvPolynomial ℕ K)) (g : MvPolynomial ℕ K) :
    res x.2 U g = res x.2 (U * (l.map (blockSeries B x)).prod)
      ((l.map fun y => X x.2 - X y.2 + C (B x.1 y.1)).prod * g) := by
  induction l generalizing U g with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.map_cons, List.prod_cons]
    rw [ih hl.2, sub_add, mul_assoc (X x.2 - _),
      show U * (blockSeries B x y * (l.map (blockSeries B x)).prod)
        = PowerSeries.X * (geom (X y.2 - C (B x.1 y.1)) * (U * (l.map (blockSeries B x)).prod)) by
          rw [blockSeries]; ring,
      res_X_mul_series]
    · congr 2
      rw [← mul_assoc, mul_comm (1 - _), geom_mul, one_mul]
    · exact sub_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (Ne.symm hl.1)))
        ((supported K _).algebraMap_mem _)

variable [DecidableEq ι]

/-- Removing a letter from a block turns coefficient times pair product into a residue of the
same, up to a sign that depends only on the set of the other letters. -/
theorem res_block (hB : ∀ i j, B i j = B j i) {w : List (ι × ℕ)} (hw : (w.map Prod.snd).Nodup)
    {x : ι × ℕ} (hx : x ∈ w) (U : PowerSeries (MvPolynomial ℕ K)) (c : MvPolynomial ℕ K) :
    res x.2 (U * ((after x w).map (passLabel B x.1)).prod) c * pairProd B (w.erase x)
        * ((w.erase x).map (pairSign x)).prod
      = res x.2 (U * ((w.erase x).map (blockSeries B x)).prod) (c * pairProd B w) := by
  set l₁ := before x w
  set l₂ := after x w
  have hsplit : l₁ ++ x :: l₂ = w := before_append_after hx
  have herase : w.erase x = l₁ ++ l₂ := erase_eq_before_append_after hx
  have hw' : ((l₁ ++ x :: l₂).map Prod.snd).Nodup := hsplit.symm ▸ hw
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, List.mem_append,
    not_or] at hw'
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hw'
  have hfree : ∀ y ∈ l₁ ++ l₂, y.2 ∈ ({x.2}ᶜ : Set ℕ) := fun y hy he => by
    rcases List.mem_append.1 hy with h | h
    · exact h₁ (List.mem_map.2 ⟨y, h, he⟩)
    · exact h₂ (List.mem_map.2 ⟨y, h, he⟩)
  have hsgn : ((l₁ ++ l₂).map (pairSign x)).prod ∈ supported K ({x.2}ᶜ : Set ℕ) := by
    refine list_prod_mem fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    unfold pairSign; split
    · exact one_mem _
    · exact neg_mem (one_mem _)
  have hF₁ : (l₁.map fun y => pairFactor B y x).prod
      = (l₁.map (pairSign x)).prod * (l₁.map fun y => X x.2 - X y.2 + C (B x.1 y.1)).prod := by
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    have hne : y.2 ≠ x.2 := hfree y (List.mem_append_left _ hy)
    unfold pairFactor pairSign
    rw [hB y.1 x.1]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg h.not_gt]; ring
    · rw [if_neg h.not_gt, if_pos h]; ring
  have hF₂ : (l₂.map (pairFactor B x)).prod
      = (l₂.map (pairSign x)).prod * (l₂.map fun y => X x.2 - X y.2 - C (B x.1 y.1)).prod := by
    rw [← List.prod_map_mul]; rfl
  rw [herase, res_pass_list B x l₂ h₂, res_cancel_list B x l₁ h₁, ← hsplit,
    pairProd_append_cons, hF₁, hF₂]
  have hP : pairProd B (l₁ ++ l₂) * ((l₁ ++ l₂).map (pairSign x)).prod
      ∈ supported K ({x.2}ᶜ : Set ℕ) := mul_mem (pairProd_mem_supported B hfree) hsgn
  rw [mul_assoc (res _ _ _), mul_comm (res _ _ _), ← res_mul_of_free hP,
    show U * ((l₁ ++ l₂).map (blockSeries B x)).prod
      = U * (l₂.map (blockSeries B x)).prod * (l₁.map (blockSeries B x)).prod by
      rw [List.map_append, List.prod_append]; ring,
    List.map_append, List.prod_append]
  exact congrArg (res x.2 _) (by ring)

omit [DecidableEq ι] in
/-- A nonempty labelled word has no empty component. -/
theorem word_apply_nil {w : List (ι × ℕ)} (hw : w ≠ []) (g : MvPolynomial ℕ K) :
    word w g [] = 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [word_monomial, Finsupp.single_apply, if_neg]
    simp [exponents, hw]
  | add p q hp hq => rw [map_add, Finsupp.add_apply, hp, hq, add_zero]

/-- The part after a letter of a concatenation, for a letter of the first part. -/
theorem after_append_left {x : ι × ℕ} {l₁ : List (ι × ℕ)} (hx : x ∈ l₁) (l₂ : List (ι × ℕ)) :
    after x (l₁ ++ l₂) = after x l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp at hx
  | cons y l₁ ih =>
    simp only [List.cons_append, after]
    split_ifs with h
    · rfl
    · exact ih ((List.mem_cons.1 hx).resolve_left (Ne.symm h))

/-- The part after a letter of a concatenation, for a letter not in the first part. -/
theorem after_append_right {x : ι × ℕ} {l₁ : List (ι × ℕ)} (hx : x ∉ l₁) (l₂ : List (ι × ℕ)) :
    after x (l₁ ++ l₂) = after x l₂ := by
  induction l₁ with
  | nil => simp
  | cons y l₁ ih =>
    simp only [List.mem_cons, not_or] at hx
    simp [after, Ne.symm hx.1, ih hx.2]

/-- **The block criterion.** -/
theorem sum_word_mem_radical (hB : ∀ i j, B i j = B j i) {α : Type*} (s : Finset α)
    (p β q : List (ι × ℕ)) (π : α → List (ι × ℕ)) (c : α → MvPolynomial ℕ K)
    (hπ : ∀ a ∈ s, (π a).Perm β) (hnd : ((p ++ β ++ q).map Prod.snd).Nodup)
    (h : ∑ a ∈ s, c a * pairProd B (π a) = 0) :
    ∑ a ∈ s, word (p ++ π a ++ q) (c a) ∈ radical B δ := by
  rw [mem_radical]
  intro rs
  induction rs generalizing p β q π c with
  | nil =>
    rw [value_nil, Finsupp.finsetSum_apply]
    by_cases hemp : p ++ β ++ q = []
    · simp only [List.append_eq_nil_iff] at hemp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hemp
      have hnil : ∀ a ∈ s, π a = [] := fun a ha => List.perm_nil.1 (hπ a ha)
      rw [Finset.sum_congr rfl fun a ha => by rw [hnil a ha, List.append_nil, List.append_nil],
        ← Finsupp.finsetSum_apply, ← map_sum]
      rw [Finset.sum_congr rfl fun a ha => by rw [hnil a ha, pairProd, mul_one]] at h
      rw [h, map_zero, Finsupp.zero_apply]
    · refine Finset.sum_eq_zero fun a ha => word_apply_nil (fun he => hemp ?_) _
      simp only [List.append_eq_nil_iff] at he ⊢
      exact ⟨⟨he.1.1, List.perm_nil.1 (he.1.2 ▸ (hπ a ha).symm)⟩, he.2⟩
  | cons rm rs ih =>
    obtain ⟨i, r⟩ := rm
    rw [value_cons]
    dsimp only
    have hperm : ∀ a ∈ s, (p ++ π a ++ q).Perm (p ++ β ++ q) := fun a ha =>
      ((hπ a ha).append_left p).append_right q
    have hnd' : ∀ a ∈ s, ((p ++ π a ++ q).map Prod.snd).Nodup := fun a ha =>
      ((hperm a ha).map Prod.snd).nodup_iff.2 hnd
    rw [map_sum, Finset.sum_congr rfl fun a ha => by
      rw [raise_word B δ i r (hnd' a ha), List.toFinset_eq_of_perm _ _ (hperm a ha)],
      Finset.sum_comm, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨hx, rfl⟩ := hx
    have hxlab : ∀ {y}, y ∈ p ++ β ++ q → y.2 = x.2 → y = x := fun hy he =>
      List.inj_on_of_nodup_map hnd hy hx he
    have hfreeP : x ∉ β → ∀ a ∈ s, pairProd B (π a) ∈ supported K ({x.2}ᶜ : Set ℕ) :=
      fun hxβ a ha => pairProd_mem_supported B fun y hy he => by
        have hyβ : y ∈ β := (hπ a ha).subset hy
        exact hxβ (hxlab (by simp [hyβ]) he ▸ hyβ)
    have hout : x ∉ β → ∀ S : PowerSeries (MvPolynomial ℕ K),
        ∑ a ∈ s, res x.2 S (X x.2 ^ r * c a) * pairProd B (π a) = 0 := fun hxβ S => by
      rw [Finset.sum_congr rfl fun a ha => by
        rw [mul_comm, ← res_mul_of_free (hfreeP hxβ a ha), mul_left_comm, mul_comm (pairProd B _)],
        ← map_sum, ← Finset.mul_sum, h, mul_zero, map_zero]
    by_cases hxp : x ∈ p
    · have hxβ : x ∉ β := fun hxβ => by
        have := List.Nodup.of_map _ hnd
        rw [List.append_assoc, List.nodup_append] at this
        exact this.2.2 x hxp x (by simp [hxβ]) rfl
      rw [Finset.sum_congr rfl fun a ha => by
        rw [List.append_assoc, List.erase_append_left _ hxp, after_append_left hxp,
          cartanSeries_perm B δ x.1 (((hπ a ha).append_right q).append_left (after x p)),
          ← List.append_assoc]]
      refine ih (p.erase x) β q π _ hπ (hnd.sublist (List.Sublist.map _ ?_)) (hout hxβ _)
      exact (((List.erase_sublist).append_right β).append_right q)
    · by_cases hxβ : x ∈ β
      · have hx' : ∀ a ∈ s, x ∈ π a := fun a ha => (hπ a ha).symm.subset hxβ
        rw [Finset.sum_congr rfl fun a ha => by
          rw [List.append_assoc, List.erase_append_right _ hxp,
            List.erase_append_left _ (hx' a ha), after_append_right hxp,
            after_append_left (hx' a ha), ← List.append_assoc]]
        refine ih p (β.erase x) q (fun a => (π a).erase x) _ (fun a ha => (hπ a ha).erase x)
          (hnd.sublist (List.Sublist.map _
            (((List.erase_sublist).append_left p).append_right q))) ?_
        have hsg : ∀ a ∈ s, (((π a).erase x).map (pairSign x)).prod
            = ((β.erase x).map (pairSign (K := K) x)).prod := fun a ha =>
          (((hπ a ha).erase x).map _).prod_eq
        have hser : ∀ a, cartanSeries B δ x.1 (after x (π a) ++ q)
            = cartanSeries B δ x.1 q * ((after x (π a)).map (passLabel B x.1)).prod := fun a => by
          rw [cartanSeries, cartanSeries, List.map_append, List.prod_append]; ring
        have hsum : (∑ a ∈ s, res x.2 (cartanSeries B δ x.1 (after x (π a) ++ q))
            (X x.2 ^ r * c a) * pairProd B ((π a).erase x))
              * ((β.erase x).map (pairSign x)).prod = 0 := by
          rw [Finset.sum_mul, Finset.sum_congr rfl fun a ha => by
            rw [← hsg a ha, hser, res_block B hB
              (List.Nodup.sublist (List.Sublist.map _
                ((List.sublist_append_right p _).trans (List.sublist_append_left _ q)))
                (hnd' a ha)) (hx' a ha),
              (((hπ a ha).erase x).map _).prod_eq, mul_assoc],
            ← map_sum, ← Finset.mul_sum, h, mul_zero, map_zero]
        have hunit : ((β.erase x).map (pairSign (K := K) x)).prod
            * ((β.erase x).map (pairSign x)).prod = 1 := by
          rw [← List.prod_map_mul]
          exact List.prod_eq_one (by simp)
        calc ∑ a ∈ s, res x.2 (cartanSeries B δ x.1 (after x (π a) ++ q)) (X x.2 ^ r * c a)
              * pairProd B ((π a).erase x)
            = ((∑ a ∈ s, res x.2 (cartanSeries B δ x.1 (after x (π a) ++ q)) (X x.2 ^ r * c a)
              * pairProd B ((π a).erase x)) * ((β.erase x).map (pairSign x)).prod)
              * ((β.erase x).map (pairSign x)).prod := by rw [mul_assoc, hunit, mul_one]
          _ = 0 := by rw [hsum, zero_mul]
      · have hxq : x ∈ q := by
          simp only [List.mem_append] at hx; tauto
        have hxl : ∀ a ∈ s, x ∉ p ++ π a := fun a ha hm =>
          (List.mem_append.1 hm).elim hxp fun hm => hxβ ((hπ a ha).subset hm)
        rw [Finset.sum_congr rfl fun a ha => by
          rw [List.erase_append_right _ (hxl a ha), after_append_right (hxl a ha)]]
        exact ih p β (q.erase x) π _ hπ
          (hnd.sublist (List.Sublist.map _ ((List.erase_sublist).append_left (p ++ β))))
          (hout hxβ _)

end YangianWord
