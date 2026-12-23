/-
Products of blocks of factors, reordered.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingItems

/-!
# Products of blocks of factors

Blocks of factors may be permuted in a signed product as soon as the items of every block have,
together, the parity of its forms and parameters.  Two parameters of even total degree are such a
block, though neither of them need be even.  Such a pair may also be reversed with forms of their
degrees, after which each of the two is balanced.

## Main results

* `QuantisationTheory.BVBFV.itemValue_flatMap_perm`: **the blocks permuted.**
* `QuantisationTheory.BVBFV.dataSign_pair_reversed`: a pair of parameters reversed.

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {J β ι : Type*} [DecidableEq J] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A list is its left and its right entries. -/
theorem perm_lefts_append_rights {α α' : Type*} (L : List (α ⊕ α')) :
    L.Perm ((L.filterMap Sum.getLeft?).map Sum.inl ++ (L.filterMap Sum.getRight?).map Sum.inr) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rcases x with a | b
    · exact ih.cons (Sum.inl a)
    · simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.map_cons]
      exact (ih.cons (Sum.inr b)).trans List.perm_middle.symm

omit [DecidableEq J] in
/-- Exchanging two neighbouring blocks of forms behind others. -/
theorem wedgeValue_swap_blocks (post : List (HomForm V)) :
    ∀ (pre X Y : List (HomForm V)) {N : ℕ} (w : Fin N → V),
      wedgeValue (pre ++ X ++ Y ++ post) w =
        (-1) ^ (degreeSum X * degreeSum Y) * wedgeValue (pre ++ Y ++ X ++ post) w := by
  have one : ∀ (Y : List (HomForm V)) (a : HomForm V) (pre post : List (HomForm V)) {N : ℕ}
      (w : Fin N → V), wedgeValue (pre ++ a :: Y ++ post) w =
        (-1) ^ (a.1 * degreeSum Y) * wedgeValue (pre ++ Y ++ a :: post) w := by
    intro Y
    induction Y with
    | nil => intro a pre post N w; simp [degreeSum]
    | cons b Y ih =>
      intro a pre post N w
      have h := wedgeValue_swap_behind a b (Y ++ post) pre w
      have h' := ih a (pre ++ [b]) post w
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h h' ⊢
      rw [h, h', degreeSum, mul_add, pow_add, mul_assoc]
  intro pre X
  induction X generalizing pre with
  | nil => intro Y N w; simp [degreeSum]
  | cons a X ih =>
    intro Y N w
    have h := ih (pre ++ [a]) Y w
    have h' := one Y a pre (X ++ post) w
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h h' ⊢
    rw [h, h', degreeSum, add_mul, pow_add, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (degreeSum X * _))]

/-- **Two neighbouring blocks exchanged** in a signed product. -/
theorem itemValue_swap_blocks (deg : J → ℤ) (dim : ℤ) (F : ι → ItemFactor J) (φ : ι → HomForm V)
    {act : List J} {pre post X Y : List ι}
    (hnd : (factorsItems ((pre ++ X ++ Y ++ post).map F)).Nodup)
    (hkey : ((dataItems (factorsData ((pre ++ X ++ Y ++ post).map F))).map Prod.snd).Nodup)
    (hact : act.Perm (factorsItems ((pre ++ X ++ Y ++ post).map F)))
    (hX : ((((factorsItems (X.map F)).map deg).sum : ℤ) : ZMod 2) =
      ((factorsData (X.map F)).map Prod.fst).sum + degreeTotal (dataItems (factorsData (X.map F))))
    (hY : ((((factorsItems (Y.map F)).map deg).sum : ℤ) : ZMod 2) =
      ((factorsData (Y.map F)).map Prod.fst).sum + degreeTotal (dataItems (factorsData (Y.map F))))
    (hφ : ∀ i ∈ X ++ Y, ((φ i).1 : ℤ) = (F i).1.1) {N : ℕ} (w : Fin N → V) :
    itemValue deg dim F φ act (pre ++ X ++ Y ++ post) w =
      itemValue deg dim F φ act (pre ++ Y ++ X ++ post) w := by
  have hne : ∀ a ∈ dataItems (factorsData (X.map F)), ∀ b ∈ dataItems (factorsData (Y.map F)),
      b.2 ≠ a.2 := by
    intro a ha b hb e
    simp only [factorsData, List.map_append, dataItems_append] at hkey ha hb
    exact (List.nodup_append.1 (List.nodup_append.1 hkey).1).2.2 a.2
      (List.mem_append_right _ (List.mem_map_of_mem ha)) _ (List.mem_map_of_mem hb) e.symm
  have hdeg : ∀ L : List ι, (∀ i ∈ L, ((φ i).1 : ℤ) = (F i).1.1) →
      ((degreeSum (L.map φ) : ℕ) : ℤ) = ((factorsData (L.map F)).map Prod.fst).sum := fun L hL => by
    induction L with
    | nil => simp [degreeSum]
    | cons i L ih =>
      have := hL i List.mem_cons_self
      have := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
      simp [degreeSum, factorsData] at *
      omega
  have eX := hdeg X fun i hi => hφ i (List.mem_append_left _ hi)
  have eY := hdeg Y fun i hi => hφ i (List.mem_append_right _ hi)
  -- the items of a block as those of one factor
  set x : ItemFactor J := ((0, none), factorsItems (X.map F))
  set y : ItemFactor J := ((0, none), factorsItems (Y.map F))
  have hcollapse : ∀ A B : List ι, itemSign deg ((pre ++ A ++ B ++ post).map F) act =
      itemSign deg (pre.map F ++ ((0, none), factorsItems (A.map F)) ::
        ((0, none), factorsItems (B.map F)) :: post.map F) act := fun A B => by
    simp [itemSign, factorsItems, List.flatMap_append]
  have hitems : factorsItems (pre.map F ++ x :: y :: post.map F) =
      factorsItems ((pre ++ X ++ Y ++ post).map F) := by
    simp [x, y, factorsItems, List.flatMap_append]
  have hi := itemSign_swap deg (pre.map F) (post.map F) x y (hitems ▸ hnd) (hitems ▸ hact)
  rw [← hcollapse X Y, ← hcollapse Y X] at hi
  have hd : dataSign dim (factorsData ((pre ++ X ++ Y ++ post).map F)) =
      (((factorsData (X.map F)).map Prod.fst).sum *
            degreeTotal (dataItems (factorsData (Y.map F))) +
          ((factorsData (Y.map F)).map Prod.fst).sum *
            degreeTotal (dataItems (factorsData (X.map F))) +
          degreeTotal (dataItems (factorsData (X.map F))) *
            degreeTotal (dataItems (factorsData (Y.map F)))).negOnePow *
        dataSign dim (factorsData ((pre ++ Y ++ X ++ post).map F)) := by
    simp only [factorsData, List.map_append, List.append_assoc]
    simp only [dataSign_append_eq_sign_mul, dataItems_append, degreeTotal_append,
      crossParity_append_right]
    obtain ⟨A, hA⟩ := exists_eq_negOnePow (dataSign dim ((pre.map F).map Prod.fst))
    obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim ((post.map F).map Prod.fst))
    obtain ⟨C, hC⟩ := exists_eq_negOnePow (dataSign dim ((X.map F).map Prod.fst))
    obtain ⟨D, hD⟩ := exists_eq_negOnePow (dataSign dim ((Y.map F).map Prod.fst))
    simp only [hA, hB, hC, hD, ← Int.negOnePow_add]
    refine negOnePow_congr_cast ?_
    have e := congrArg (fun z : ℤ => (z : ZMod 2)) (crossParity_add_crossParity
      (dataItems ((X.map F).map Prod.fst)) (dataItems ((Y.map F).map Prod.fst)) hne)
    push_cast at e ⊢
    linear_combination (norm := ring_nf) e
    simp [show (2 : ZMod 2) = 0 from rfl]
  rw [itemValue, itemValue, hi, hd]
  simp only [List.map_append,
    wedgeValue_swap_blocks (post.map φ) (pre.map φ) (X.map φ) (Y.map φ) w]
  rw [← signValue_negOnePow, ← mul_assoc, ← signValue_mul]
  congr 2
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (itemSign deg (pre.map F ++ Y.map F ++ X.map F ++
    post.map F) act)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow
    (dataSign dim (factorsData (pre.map F ++ Y.map F ++ X.map F ++ post.map F)))
  simp only [factorsData, List.map_append] at hB
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  push_cast [eX, eY] at hX hY ⊢
  rw [hX, hY]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- **Blocks of factors permuted**: the signed product does not change. -/
theorem itemValue_flatMap_perm (deg : J → ℤ) (dim : ℤ) (F : ι → ItemFactor J) (φ : ι → HomForm V)
    (blk : β → List ι) {act : List J} {L L' : List β} (h : L.Perm L')
    (hnd : (factorsItems ((L.flatMap blk).map F)).Nodup)
    (hkey : ((dataItems (factorsData ((L.flatMap blk).map F))).map Prod.snd).Nodup)
    (hact : act.Perm (factorsItems ((L.flatMap blk).map F)))
    (hF : ∀ b ∈ L, ((((factorsItems ((blk b).map F)).map deg).sum : ℤ) : ZMod 2) =
      ((factorsData ((blk b).map F)).map Prod.fst).sum +
        degreeTotal (dataItems (factorsData ((blk b).map F))))
    (hφ : ∀ i ∈ L.flatMap blk, ((φ i).1 : ℤ) = (F i).1.1) {N : ℕ} (w : Fin N → V) :
    itemValue deg dim F φ act (L.flatMap blk) w = itemValue deg dim F φ act (L'.flatMap blk) w := by
  suffices key : ∀ (L L' : List β), L.Perm L' → ∀ pre : List ι,
      (factorsItems ((pre ++ L.flatMap blk).map F)).Nodup →
      ((dataItems (factorsData ((pre ++ L.flatMap blk).map F))).map Prod.snd).Nodup →
      act.Perm (factorsItems ((pre ++ L.flatMap blk).map F)) →
      (∀ b ∈ L, ((((factorsItems ((blk b).map F)).map deg).sum : ℤ) : ZMod 2) =
        ((factorsData ((blk b).map F)).map Prod.fst).sum +
          degreeTotal (dataItems (factorsData ((blk b).map F)))) →
      (∀ i ∈ L.flatMap blk, ((φ i).1 : ℤ) = (F i).1.1) →
      itemValue deg dim F φ act (pre ++ L.flatMap blk) w =
        itemValue deg dim F φ act (pre ++ L'.flatMap blk) w from
    key L L' h [] hnd hkey hact hF hφ
  intro L L' h
  induction h with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | @cons z l₁ l₂ _ ih =>
    intro pre h₁ h₂ h₃ h₄ h₅
    simp only [List.flatMap_cons, ← List.append_assoc] at h₁ h₂ h₃ ⊢
    exact ih (pre ++ blk z) h₁ h₂ h₃ (fun b hb => h₄ b (List.mem_cons_of_mem _ hb))
      fun i hi => h₅ i (List.mem_append_right _ hi)
  | @swap x y l =>
    intro pre h₁ h₂ h₃ h₄ h₅
    simp only [List.flatMap_cons, ← List.append_assoc] at h₁ h₂ h₃ h₅ ⊢
    exact itemValue_swap_blocks deg dim F φ h₁ h₂ h₃ (h₄ y List.mem_cons_self)
      (h₄ x (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun i hi => h₅ i (List.mem_append_left _ hi)) w
  | @trans l₁ l₂ l₃ p₁ _ ih₁ ih₂ =>
    intro pre h₁ h₂ h₃ h₄ h₅
    have hp : ((pre ++ l₁.flatMap blk).map F).Perm ((pre ++ l₂.flatMap blk).map F) :=
      ((p₁.flatMap_right blk).append_left pre).map F
    rw [ih₁ pre h₁ h₂ h₃ h₄ h₅, ih₂ pre ((hp.flatMap_right _).nodup_iff.1 h₁)
      ((((hp.map Prod.fst).filterMap _).map Prod.snd).nodup_iff.1 h₂)
      (h₃.trans (hp.flatMap_right _)) (fun b hb => h₄ b (p₁.mem_iff.2 hb))
      fun i hi => h₅ i ((p₁.flatMap_right blk).mem_iff.2 hi)]

/-- A factor without degrees changes no sign of parameters. -/
theorem dataSign_cons_zero (dim : ℤ) (u v : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (u ++ (0, none) :: v) = dataSign dim (u ++ v) := by
  rw [dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul]
  simp [dataSign, dataItems, degreeTotal, crossParity]

/-- A parameter stands left of its form. -/
theorem dataSign_cons_parameter (dim q : ℤ) (p : Option (ℤ × ℕ))
    (u v : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (u ++ (0, p) :: (q, none) :: v) = dataSign dim (u ++ (q, p) :: v) := by
  rw [dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul]
  simp only [dataSign, dataItems_cons, degreeTotal_append, Option.toList_none, List.nil_append]
  simp [degreeTotal, crossParity, ← Int.negOnePow_add, ← mul_assoc]
  ring_nf

/-- **A pair of parameters of total degree zero, reversed**, each with a form of its degree. -/
theorem dataSign_pair_reversed (dim : ℤ) {t t' : ℤ} (ht : t + t' = 0) {a b : ℕ} (hab : a ≠ b)
    (u v : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (u ++ (0, some (t, a)) :: (0, some (t', b)) :: v) =
      dataSign dim (u ++ (t', some (t', b)) :: (t, some (t, a)) :: v) := by
  obtain rfl : t' = -t := by omega
  rw [dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul]
  simp only [dataSign, dataItems_cons, Option.toList_some, List.cons_append, List.nil_append]
  have e := crossParity_add_crossParity [(t, a)] [(-t, b)] (by simp [hab.symm])
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (dataSign dim u)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim v)
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  have e' := congrArg (fun z : ℤ => (z : ZMod 2)) e
  simp only [degreeTotal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    at e' ⊢
  have hcons : ∀ (l : List (ℤ × ℕ)) (x : ℤ × ℕ) (r : List (ℤ × ℕ)),
      crossParity l (x :: r) = crossParity l [x] + crossParity l r := fun l x r =>
    crossParity_append_right l [x] r
  have h₁ := fun l => hcons l (t, a) ((-t, b) :: dataItems v)
  have h₂ := fun l => hcons l (-t, b) ((t, a) :: dataItems v)
  have h₃ := fun l => hcons l (t, a) (dataItems v)
  have h₄ := fun l => hcons l (-t, b) (dataItems v)
  simp only [h₁, h₂, h₃, h₄]
  push_cast at e' ⊢
  linear_combination (norm := ring_nf) e'
  simp [show (2 : ZMod 2) = 0 from rfl]

end QuantisationTheory.BVBFV
