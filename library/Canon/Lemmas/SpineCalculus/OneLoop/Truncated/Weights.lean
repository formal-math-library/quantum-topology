/-
Coordinates on the subdivided truncated tetrahedron.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Shapes
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Weights on chains of sets of dimensions

A point of the part of a truncated tetrahedron where the barycentric coordinates decrease is given
by weights `q` of the dimensions `1, 2, 3`, adding up to `1`, and a height `t` between the
truncation triangle (`0`) and the part where the two largest coordinates agree (`1`).  The pairs
`(q, t)` fill a prism, and nonnegative weights on a chain of sets of dimensions give every point
of it exactly once: the sets without `0` count towards the height.

## Main results

* `SpineCalculus.OneLoop.Truncated.setWeight_eq`: the weights are a function of the point.
* `SpineCalculus.OneLoop.Truncated.exists_shape_weights`: every point has weights.
-/

noncomputable section

open Finset

namespace SpineCalculus.OneLoop.Truncated

/-- The weight of the dimension `d` in weights on sets of dimensions. -/
def dimWeight (W : Finset (Fin 4) → ℝ) (d : Fin 4) : ℝ :=
  ∑ D, if d ∈ D.erase 0 then W D / (D.erase 0).card else 0

/-- The height of weights on sets of dimensions: the weight of the sets without `0`. -/
def heightWeight (W : Finset (Fin 4) → ℝ) : ℝ :=
  ∑ D, if 0 ∈ D then 0 else W D

/-- By how much the weights in `E` exceed those outside. -/
def gap (q : Fin 4 → ℝ) (E : Finset (Fin 4)) : ℝ :=
  if h : (E ×ˢ Eᶜ).Nonempty then max 0 ((E ×ˢ Eᶜ).inf' h fun p => q p.1 - q p.2) else 0

/-- The weight of a set of dimensions at a point. -/
def setWeight (q : Fin 4 → ℝ) (t : ℝ) (D : Finset (Fin 4)) : ℝ :=
  let low := max 0 (min ((D.erase 0).card * gap q (D.erase 0))
    (t - ∑ F ∈ (D.erase 0).ssubsets, F.card * gap q F))
  if 0 ∈ D then (D.erase 0).card * gap q (D.erase 0) - low else low

/-- Nonnegative weights on a chain of sets of dimensions, none of them contained in `{0}`. -/
structure IsChainWeight (W : Finset (Fin 4) → ℝ) : Prop where
  nonneg : ∀ D, 0 ≤ W D
  erase_nonempty : ∀ D, W D ≠ 0 → (D.erase 0).Nonempty
  chain : ∀ D D', W D ≠ 0 → W D' ≠ 0 → D ⊆ D' ∨ D' ⊆ D

variable {W : Finset (Fin 4) → ℝ}

/-- The gap at `E` is the weight of the two sets over `E`. -/
theorem card_mul_gap (hW : IsChainWeight W) {E : Finset (Fin 4)} (h0 : (0 : Fin 4) ∉ E) :
    E.card * gap (dimWeight W) E = W E + W (insert 0 E) := by
  have hE0 : ∀ D : Finset (Fin 4), D.erase 0 = E → D = E ∨ D = insert 0 E := by
    intro D h
    by_cases hD : (0 : Fin 4) ∈ D
    · exact Or.inr (by rw [← h, insert_erase hD])
    · exact Or.inl (by rw [← h, erase_eq_of_notMem hD])
  have hins : (insert 0 E).erase 0 = E := erase_insert h0
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h1 : W ∅ = 0 := by_contra fun h => by simpa using hW.erase_nonempty _ h
    have h2 : W (insert 0 ∅) = 0 := by_contra fun h => by simpa using hW.erase_nonempty _ h
    simp [h1] at h2 ⊢
    exact h2.symm
  have hcard : (0 : ℝ) < E.card := by exact_mod_cast hne.card_pos
  set u := (W E + W (insert 0 E)) / E.card
  have hu : 0 ≤ u := div_nonneg (add_nonneg (hW.nonneg _) (hW.nonneg _)) hcard.le
  have hp : (E ×ˢ Eᶜ).Nonempty := hne.product ⟨0, by simpa using h0⟩
  -- the difference of the weights of two dimensions, set by set
  let term : Fin 4 → Fin 4 → Finset (Fin 4) → ℝ := fun d d' D =>
    (if d ∈ D.erase 0 then W D / (D.erase 0).card else 0) -
      if d' ∈ D.erase 0 then W D / (D.erase 0).card else 0
  have hdiff : ∀ d d', dimWeight W d - dimWeight W d' = ∑ D, term d d' D := fun d d' => by
    simp only [dimWeight, term, sum_sub_distrib]
  suffices gap (dimWeight W) E = u by
    rw [this]; exact mul_div_cancel₀ _ hcard.ne'
  rw [gap, dif_pos hp]
  by_cases hc : ∀ D, W D ≠ 0 → D.erase 0 ⊆ E ∨ E ⊆ D.erase 0
  · -- `E` is comparable with all sets of the chain: the infimum is attained at `u`
    have hover : ∀ d ∈ E, ∀ d' ∉ E, (∑ D, if D.erase 0 = E then term d d' D else 0) = u := by
      intro d hd d' hd'
      have : (univ.filter fun D : Finset (Fin 4) => D.erase 0 = E) = {E, insert 0 E} := by
        ext D
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨hE0 D, by rintro (rfl | rfl); exacts [erase_eq_of_notMem h0, hins]⟩
      have hne' : E ≠ insert 0 E := fun h => h0 (h ▸ mem_insert_self _ _)
      rw [← sum_filter, this, sum_pair hne']
      simp only [term, hins, erase_eq_of_notMem h0, if_pos hd, if_neg hd', sub_zero, u]
      ring
    refine max_eq_right ?_ |>.trans (le_antisymm ?_ (le_inf' _ _ fun p hp => ?_))
    · refine le_inf' _ _ fun p hp => ?_
      simp only [mem_product, mem_compl] at hp
      rw [hdiff]
      refine sum_nonneg fun D _ => ?_
      by_cases hD : W D = 0
      · simp [term, hD]
      rcases hc D hD with h | h
      · simp only [term, if_neg fun hd' => hp.2 (h hd'), sub_zero]
        split_ifs <;> first | exact div_nonneg (hW.nonneg _) (by positivity) | exact le_rfl
      · simp only [term, if_pos (h hp.1)]
        have := div_nonneg (hW.nonneg D) (by positivity : (0 : ℝ) ≤ (D.erase 0).card)
        split_ifs <;> linarith
    · -- a dimension in no smaller set and one in all larger sets
      have hbelow : ∃ d ∈ E, ∀ D, W D ≠ 0 → D.erase 0 ⊂ E → d ∉ D.erase 0 := by
        rcases (univ.filter fun D => W D ≠ 0 ∧ D.erase 0 ⊂ E).eq_empty_or_nonempty with h | h
        · obtain ⟨d, hd⟩ := hne
          exact ⟨d, hd, fun D h1 h2 => absurd h (ne_empty_of_mem (a := D) (by simp [h1, h2]))⟩
        · obtain ⟨B, hB, hmax⟩ := exists_max_image _ (fun D => (D.erase 0).card) h
          rw [mem_filter] at hB
          obtain ⟨d, hd, hd'⟩ := exists_of_ssubset hB.2.2
          refine ⟨d, hd, fun D h1 h2 hmem => hd' ?_⟩
          rcases hW.chain D B h1 hB.2.1 with h | h
          · exact erase_subset_erase _ h hmem
          · rwa [eq_of_subset_of_card_le (erase_subset_erase _ h)
              (hmax D (mem_filter.2 ⟨mem_univ D, h1, h2⟩))]
      have habove : ∃ d' ∉ E, ∀ D, W D ≠ 0 → E ⊂ D.erase 0 → d' ∈ D.erase 0 := by
        rcases (univ.filter fun D => W D ≠ 0 ∧ E ⊂ D.erase 0).eq_empty_or_nonempty with h | h
        · exact ⟨0, h0, fun D h1 h2 => absurd h (ne_empty_of_mem (a := D) (by simp [h1, h2]))⟩
        · obtain ⟨B, hB, hmin⟩ := exists_min_image _ (fun D => (D.erase 0).card) h
          rw [mem_filter] at hB
          obtain ⟨d', hd, hd'⟩ := exists_of_ssubset hB.2.2
          refine ⟨d', hd', fun D h1 h2 => ?_⟩
          rcases hW.chain B D hB.2.1 h1 with h | h
          · exact erase_subset_erase _ h hd
          · rwa [eq_of_subset_of_card_le (erase_subset_erase _ h)
              (hmin D (mem_filter.2 ⟨mem_univ D, h1, h2⟩))]
      obtain ⟨d, hd, hbelow⟩ := hbelow
      obtain ⟨d', hd', habove⟩ := habove
      refine (inf'_le _ (b := (d, d')) (mem_product.2 ⟨hd, mem_compl.2 hd'⟩)).trans (le_of_eq ?_)
      rw [hdiff, ← hover d hd d' hd']
      refine sum_congr rfl fun D _ => ?_
      split_ifs with h
      · rfl
      by_cases hD : W D = 0
      · simp [term, hD]
      rcases hc D hD with h' | h'
      · simp only [term, if_neg (hbelow D hD (lt_of_le_of_ne h' h)),
          if_neg (fun m => hd' (h' m) : d' ∉ D.erase 0), sub_self]
      · simp only [term, if_pos (h' hd), if_pos (habove D hD (lt_of_le_of_ne h' (Ne.symm h))),
          sub_self]
    · simp only [mem_product, mem_compl] at hp
      rw [hdiff, ← hover p.1 hp.1 p.2 hp.2]
      refine sum_le_sum fun D _ => ?_
      split_ifs with h
      · exact le_rfl
      by_cases hD : W D = 0
      · simp [term, hD]
      have hnn := div_nonneg (hW.nonneg D) (by positivity : (0 : ℝ) ≤ (D.erase 0).card)
      rcases hc D hD with h' | h'
      · simp only [term, if_neg fun m => hp.2 (h' m), sub_zero]
        split_ifs <;> linarith
      · simp only [term, if_pos (h' hp.1)]
        split_ifs <;> linarith
  · -- otherwise two dimensions show that there is no gap
    push Not at hc
    obtain ⟨B, hB, hBE, hEB⟩ := hc
    obtain ⟨d', hd', hd'E⟩ := not_subset.1 hBE
    obtain ⟨d, hd, hdB⟩ := not_subset.1 hEB
    have hu0 : u = 0 := by
      have : ∀ D, D.erase 0 = E → W D = 0 := fun D hD => by_contra fun h => by
        rcases hW.chain B D hB h with h' | h'
        · exact hd'E (hD ▸ erase_subset_erase _ h' hd')
        · exact hdB (erase_subset_erase _ h' (hD ▸ hd))
      simp [u, this E (erase_eq_of_notMem h0), this _ hins]
    rw [hu0]
    refine max_eq_left ((inf'_le _ (b := (d, d'))
      (mem_product.2 ⟨hd, mem_compl.2 hd'E⟩)).trans ?_)
    rw [hdiff]
    refine sum_nonpos fun D _ => ?_
    by_cases hD : W D = 0
    · simp [term, hD]
    have hnn := div_nonneg (hW.nonneg D) (by positivity : (0 : ℝ) ≤ (D.erase 0).card)
    by_cases hdD : d ∈ D.erase 0
    · rcases hW.chain B D hB hD with h | h
      · simp only [term, if_pos hdD, if_pos (erase_subset_erase _ h hd'), sub_self, le_refl]
      · exact absurd (erase_subset_erase _ h hdD) hdB
    · simp only [term, if_neg hdD]
      split_ifs <;> linarith

/-- The weights are a function of the weights of the dimensions and the height. -/
theorem setWeight_eq (hW : IsChainWeight W) (D : Finset (Fin 4)) :
    setWeight (dimWeight W) (heightWeight W) D = W D := by
  set E := D.erase 0 with hE
  have h0 : (0 : Fin 4) ∉ E := notMem_erase _ _
  have hsum : ∑ F ∈ E.ssubsets, (F.card : ℝ) * gap (dimWeight W) F =
      ∑ F ∈ E.ssubsets, (W F + W (insert 0 F)) :=
    sum_congr rfl fun F hF => card_mul_gap hW fun h => h0 ((mem_ssubsets.1 hF).1 h)
  have hrest : heightWeight W - ∑ F ∈ E.ssubsets, (W F + W (insert 0 F)) =
      (∑ G ∈ (univ.filter fun G : Finset (Fin 4) => 0 ∉ G) \ E.ssubsets, W G) -
        ∑ F ∈ E.ssubsets, W (insert 0 F) := by
    have hsub : E.ssubsets ⊆ univ.filter fun G : Finset (Fin 4) => 0 ∉ G := fun F hF =>
      mem_filter.2 ⟨mem_univ F, fun h => h0 ((mem_ssubsets.1 hF).1 h)⟩
    have : heightWeight W = ∑ G ∈ univ.filter fun G : Finset (Fin 4) => 0 ∉ G, W G := by
      rw [sum_filter, heightWeight]
      exact sum_congr rfl fun G _ => by by_cases h : (0 : Fin 4) ∈ G <;> simp [h]
    rw [this, sum_add_distrib, ← sum_sdiff hsub]
    ring
  have key : max 0 (min ((E.card : ℝ) * gap (dimWeight W) E)
      (heightWeight W - ∑ F ∈ E.ssubsets, F.card * gap (dimWeight W) F)) = W E := by
    rw [card_mul_gap hW h0, hsum, hrest]
    by_cases hA : ∃ F ∈ E.ssubsets, W (insert 0 F) ≠ 0
    · obtain ⟨F, hF, hF0⟩ := hA
      have hzero : ∀ G, 0 ∉ G → G ∉ E.ssubsets → W G = 0 := fun G hG hGE => by_contra fun h => by
        rcases hW.chain G _ h hF0 with h' | h'
        · exact hGE (mem_ssubsets.2 (lt_of_le_of_lt
            ((subset_insert_iff_of_notMem hG).1 h') (mem_ssubsets.1 hF)))
        · exact hG (h' (mem_insert_self _ _))
      rw [hzero E h0 fun h => (mem_ssubsets.1 h).2 subset_rfl,
        sum_eq_zero fun G hG => hzero G (by simp_all) (by simp_all)]
      exact max_eq_left ((min_le_right _ _).trans
        (sub_nonpos.2 (sum_nonneg fun F _ => hW.nonneg _)))
    push Not at hA
    rw [sum_eq_zero hA, sub_zero]
    have hmem : E ∈ (univ.filter fun G : Finset (Fin 4) => 0 ∉ G) \ E.ssubsets := by
      simp [mem_ssubsets, h0]
    have hle := single_le_sum (f := W) (fun G _ => hW.nonneg G) hmem
    by_cases hB : W (insert 0 E) = 0
    · rw [hB, add_zero, min_eq_left hle, max_eq_right (hW.nonneg _)]
    rw [sum_eq_single_of_mem E hmem fun G hG hne => by_contra fun h => ?_,
      min_eq_right (le_add_of_nonneg_right (hW.nonneg _)), max_eq_right (hW.nonneg _)]
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_ssubsets] at hG
    rcases hW.chain G _ h hB with h' | h'
    · exact hG.2 (lt_of_le_of_ne ((subset_insert_iff_of_notMem hG.1).1 h') hne)
    · exact hG.1 (h' (mem_insert_self _ _))
  show (if 0 ∈ D then _ else _) = W D
  split_ifs with h
  · rw [key, card_mul_gap hW h0, hE, insert_erase h]
    ring
  · rw [key, hE, erase_eq_of_notMem h]

/-- The weights of a simplex on the sets of dimensions. -/
def shapeWeight {n : ℕ} (c : Shape n) (l : Fin (n + 1) → ℝ) (D : Finset (Fin 4)) : ℝ :=
  ∑ i, if (c.1 i).1 = D then l i else 0

/-- A set with weight is one of the shape. -/
theorem exists_of_shapeWeight_ne_zero {n : ℕ} {c : Shape n} {l : Fin (n + 1) → ℝ}
    {D : Finset (Fin 4)} (h : shapeWeight c l D ≠ 0) : ∃ i, (c.1 i).1 = D := by
  by_contra! hc
  exact h (sum_eq_zero fun i _ => if_neg (hc i))

/-- The weight of a set of the shape. -/
theorem shapeWeight_apply {n : ℕ} (c : Shape n) (l : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    shapeWeight c l (c.1 i).1 = l i := by
  rw [shapeWeight, sum_eq_single i (fun j _ hj => if_neg fun h => hj (c.2.injective h))
    (fun h => absurd (mem_univ i) h), if_pos rfl]

/-- Nonnegative weights on a shape are weights on a chain. -/
theorem isChainWeight_shapeWeight {n : ℕ} (c : Shape n) {l : Fin (n + 1) → ℝ} (hl : ∀ i, 0 ≤ l i) :
    IsChainWeight (shapeWeight c l) where
  nonneg D := sum_nonneg fun i _ => by split_ifs <;> simp [hl]
  erase_nonempty D h := by
    obtain ⟨i, rfl⟩ := exists_of_shapeWeight_ne_zero h
    rw [nonempty_iff_ne_empty, ne_eq, erase_eq_empty_iff, not_or]
    exact ⟨(c.1 i).2.1.ne_empty, (c.1 i).2.2⟩
  chain D D' h h' := by
    obtain ⟨i, rfl⟩ := exists_of_shapeWeight_ne_zero h
    obtain ⟨j, rfl⟩ := exists_of_shapeWeight_ne_zero h'
    exact (le_total i j).symm.imp (fun h => c.2.antitone h) fun h => c.2.antitone h

/-- The weights of the dimensions of a simplex. -/
theorem dimWeight_shapeWeight {n : ℕ} (c : Shape n) (l : Fin (n + 1) → ℝ) (d : Fin 4) :
    dimWeight (shapeWeight c l) d =
      ∑ i, if d ∈ (c.1 i).1.erase 0 then l i / ((c.1 i).1.erase 0).card else 0 := by
  have h : ∀ D : Finset (Fin 4), (if d ∈ D.erase 0 then shapeWeight c l D / (D.erase 0).card
      else 0) = ∑ i, if (c.1 i).1 = D then
        (if d ∈ D.erase 0 then l i / (D.erase 0).card else 0) else 0 := fun D => by
    split_ifs
    · rw [shapeWeight, sum_div]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · simp
  rw [dimWeight, sum_congr rfl fun D _ => h D, sum_comm]
  simp

/-- The height of a simplex. -/
theorem heightWeight_shapeWeight {n : ℕ} (c : Shape n) (l : Fin (n + 1) → ℝ) :
    heightWeight (shapeWeight c l) = ∑ i, if 0 ∈ (c.1 i).1 then 0 else l i := by
  have h : ∀ D : Finset (Fin 4), (if 0 ∈ D then 0 else shapeWeight c l D) =
      ∑ i, if (c.1 i).1 = D then (if 0 ∈ D then 0 else l i) else 0 := fun D => by
    split_ifs <;> simp [shapeWeight]
  rw [heightWeight, sum_congr rfl fun D _ => h D, sum_comm]
  simp

/-- The dimensions from `1` to `3` in an order `σ`, from the one with the largest weight down. -/
private def leading (σ : Equiv.Perm (Fin 3)) : Fin 4 → Finset (Fin 4)
  | 0 => ∅
  | 1 => {(σ 0).succ}
  | 2 => {(σ 0).succ, (σ 1).succ}
  | 3 => {(σ 0).succ, (σ 1).succ, (σ 2).succ}

/-- The chains of four sets over an order, switching to sets with `0` at one of three places. -/
private def prismChain (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : Fin 4 → Finset (Fin 4) :=
  ![insert 0 (leading σ 3),
    if k = 2 then leading σ 3 else insert 0 (leading σ 2),
    if k = 0 then insert 0 (leading σ 1) else leading σ 2,
    leading σ 1]

/-- The chains over an order are chains of sets of dimensions. -/
private theorem prismChain_valid : ∀ σ k, (∀ i, (prismChain σ k i).Nonempty ∧
    prismChain σ k i ≠ {0}) ∧ ∀ i j, i < j → prismChain σ k j ⊂ prismChain σ k i := by
  decide +kernel

/-- Which dimensions lie in the sets of the chains over an order. -/
private theorem mem_prismChain : ∀ σ k r i, ((σ r).succ ∈ (prismChain σ k i).erase 0 ↔
      r.val < ((prismChain σ k i).erase 0).card) ∧
    ((prismChain σ k i).erase 0).card =
      ![3, if k = 2 then 3 else 2, if k = 0 then 1 else 2, 1] i ∧
    (0 ∈ prismChain σ k i ↔ i.val + k.val < 3) := by
  decide +kernel

/-- **Every point of the prism has weights** on a shape of four sets. -/
theorem exists_shape_weights {q : Fin 4 → ℝ} (hq : ∀ d, 0 ≤ q d) (h0 : q 0 = 0)
    (hsum : ∑ d, q d = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (c : Shape 3) (l : Fin 4 → ℝ), (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      dimWeight (shapeWeight c l) = q ∧ heightWeight (shapeWeight c l) = t := by
  set σ := Tuple.sort fun r : Fin 3 => -q r.succ with hσ
  have hmono := Tuple.monotone_sort fun r : Fin 3 => -q r.succ
  set a := q (σ 0).succ
  set b := q (σ 1).succ
  set c := q (σ 2).succ
  have hab : b ≤ a := by simpa [a, b, ← hσ] using hmono (show (0 : Fin 3) ≤ 1 by decide)
  have hbc : c ≤ b := by simpa [b, c, ← hσ] using hmono (show (1 : Fin 3) ≤ 2 by decide)
  have habc : a + b + c = 1 := by
    have h := Equiv.sum_comp σ fun r : Fin 3 => q r.succ
    rw [Fin.sum_univ_three] at h
    rw [Fin.sum_univ_four, h0] at hsum
    rw [show a + b + c = _ from h, Fin.sum_univ_three]
    simpa using hsum
  have hc : 0 ≤ c := hq _
  suffices ∀ (k : Fin 3) (l : Fin 4 → ℝ), (∀ i, 0 ≤ l i) →
      (∑ i : Fin 4, if i.val + k.val < 3 then 0 else l i) = t →
      (∀ r : Fin 3, (∑ i : Fin 4,
        if r.val < (![3, if k = 2 then 3 else 2, if k = 0 then 1 else 2, 1] i : ℕ) then
          l i / (![3, if k = 2 then 3 else 2, if k = 0 then 1 else 2, 1] i : ℕ) else 0) =
        ![a, b, c] r) → l 0 + l 1 + l 2 + l 3 = 1 →
      ∃ (c : Shape 3) (l : Fin 4 → ℝ), (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
        dimWeight (shapeWeight c l) = q ∧ heightWeight (shapeWeight c l) = t by
    by_cases h1 : t ≤ a - b
    · refine this 0 ![3 * c, 2 * (b - c), a - b - t, t] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]
      · intro r; fin_cases r <;> simp [Fin.sum_univ_four] <;> ring
      · simp; linarith
    by_cases h2 : t ≤ a + b - 2 * c
    · refine this 1 ![3 * c, a + b - 2 * c - t, t - (a - b), a - b] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]
      · intro r; fin_cases r <;> simp [Fin.sum_univ_four] <;> ring
      · simp; linarith
    · refine this 2 ![1 - t, t - (a + b - 2 * c), 2 * (b - c), a - b] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; ring
      · intro r; fin_cases r <;> simp [Fin.sum_univ_four] <;> linarith
      · simp; linarith
  intro k l hl hlt hlq hlsum
  have hs : StrictAnti fun i => (⟨prismChain σ k i, (prismChain_valid σ k).1 i⟩ : Dims).1 :=
    fun i j hij => (prismChain_valid σ k).2 i j hij
  refine ⟨⟨_, hs⟩, l, hl, by rw [Fin.sum_univ_four]; exact hlsum, ?_, ?_⟩
  · funext d
    rw [dimWeight_shapeWeight]
    rcases eq_or_ne d 0 with rfl | hd
    · simp [h0]
    obtain ⟨r, hr⟩ : ∃ r, (σ r).succ = d :=
      ⟨σ.symm (d.pred hd), by rw [Equiv.apply_symm_apply, Fin.succ_pred]⟩
    subst hr
    have hq' : q (σ r).succ = ![a, b, c] r := by fin_cases r <;> rfl
    rw [hq', ← hlq r]
    exact sum_congr rfl fun i _ => by
      simp only [(mem_prismChain σ k r i).1, (mem_prismChain σ k r i).2.1]
  · rw [heightWeight_shapeWeight, ← hlt]
    exact sum_congr rfl fun i _ => by simp only [(mem_prismChain σ k 0 i).2.2]

end SpineCalculus.OneLoop.Truncated

end
