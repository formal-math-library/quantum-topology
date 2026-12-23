import Canon.Lemmas.WFoam.Structure.TreeClass

/-!
# Wheels as cyclic words

The cut wheel of a right comb of heads is the wheel of the word of the strands of its tails.
Moving the cut rotates the word, so the wheel of a word only depends on the cyclic word.

## Main definitions

* `WFoamB.StrandWords.wheelClass v`: the class of the wheel of the word `v`.
* `WFoamB.StrandWords.wheelMap`: its linear extension to polynomials.

## Main results

* `WFoamB.StrandWords.wheelWord_eq`: the class of a cut wheel of labels.
* `WFoamB.StrandWords.wheelClass_rotate`: invariance under rotation.
-/

namespace WFoamB

namespace StrandWords

open StrandDiagram (tailWords wordsOn combOrders wheelTerms)

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The class of the wheel of a word. -/
noncomputable def wheelClass (v : List (Fin n)) : ArrowAlgebra K n :=
  ((wheelTerms v).map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum

variable (K) in
/-- The wheel of the right comb of the labels `u` and `a`, cut at `a`. -/
noncomputable def wheelWord (c : ℕ → Fin n) (u : List ℕ) (a : ℕ) : ArrowAlgebra K n :=
  cls K (tailProd K c u * br (heads K (c a) (comb K u a)) (tail K (c a) a))

theorem letters_tailWord (c : ℕ → Fin n) (u : List ℕ) :
    (letters (tailWord c u) : Multiset Letter) = (u : Multiset ℕ).map Sum.inl := by
  induction u with
  | nil => exact congrArg _ letters_one
  | cons a u ih =>
    unfold tailWord at ih ⊢
    rw [List.map_cons, List.prod_cons, Multiset.coe_eq_coe.2 (letters_mul_perm _ _),
      ← Multiset.coe_add, ih, letters_point, ← Multiset.cons_coe a u, Multiset.map_cons,
      Multiset.coe_singleton, Multiset.singleton_add]

theorem letters_headWord (j : Fin n) (u : List ℕ) :
    (letters (headWord j u) : Multiset Letter) = (u : Multiset ℕ).map Sum.inr := by
  induction u with
  | nil => exact congrArg _ letters_one
  | cons a u ih =>
    unfold headWord at ih ⊢
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
      Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, ih, letters_point,
      ← Multiset.cons_coe a u, Multiset.map_cons, Multiset.coe_singleton, Multiset.singleton_add]

theorem prod_map_gen (x : List ℕ) :
    (x.map (gen K)).prod = MonoidAlgebra.single (FreeMonoid.ofList x) 1 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.map_cons, List.prod_cons, ih, gen, MonoidAlgebra.single_mul_single, mul_one]
    rfl

theorem comb_eq_sum_combOrders (u : List ℕ) (a : ℕ) :
    comb K u a = ((combOrders u.length).map fun so =>
      (so.1 : K) • MonoidAlgebra.single
        (FreeMonoid.ofList (so.2.map fun p => (u ++ [a]).getD p 0)) (1 : K)).sum := by
  set lab : ℕ → ℕ := fun p => (u ++ [a]).getD p 0 with hlab
  have hu : u = (List.range u.length).map lab :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by
      simp [hlab, List.getD_eq_getElem?_getD, List.getElem?_append, h₁]
  have ha : lab u.length = a := by simp [hlab, List.getD_eq_getElem?_getD]
  have e : comb K u a = (List.range u.length).foldr
      (fun p z => gen K (lab p) * z - z * gen K (lab p)) (gen K (lab u.length)) := by
    rw [ha]
    conv_lhs => rw [comb, hu, List.foldr_map]
    rfl
  rw [e, ← StrandDiagram.sum_combOrders (fun p => gen K (lab p))]
  refine congrArg List.sum (List.map_congr_left fun so _ => ?_)
  rw [← prod_map_gen, List.map_map, ← zsmul_eq_mul, Int.cast_smul_eq_zsmul]
  rfl

/-- The two tuples of words of a cut wheel with a given order of the heads. -/
theorem wordClass_wheel {u : List ℕ} {a : ℕ} (h : (u ++ [a]).Nodup) (c : ℕ → Fin n)
    {so : ℤ × List ℕ} (hso : so ∈ combOrders u.length) :
    wordClass K (tailWord c u * (headWord (c a) (so.2.map fun p => (u ++ [a]).getD p 0) *
        point (c a) (Sum.inl a))) =
      ArrowAlgebra.of K (StrandDiagram.ofWord fun m => tailWords ((u ++ [a]).map c) u.length m ++
        wordsOn (c a) (so.2.map Sum.inr ++ [Sum.inl u.length]) m) ∧
    wordClass K (tailWord c u * (point (c a) (Sum.inl a) *
        headWord (c a) (so.2.map fun p => (u ++ [a]).getD p 0))) =
      ArrowAlgebra.of K (StrandDiagram.ofWord fun m => tailWords ((u ++ [a]).map c) u.length m ++
        wordsOn (c a) (Sum.inl u.length :: so.2.map Sum.inr) m) := by
  set l := u ++ [a] with hl
  set lab : ℕ → ℕ := fun p => l.getD p 0 with hlab
  set σ : ℕ → ℕ := fun b => l.idxOf b with hσ
  have hperm := StrandDiagram.combOrders_perm _ so hso
  have hlen : l.length = u.length + 1 := by simp [hl]
  have hσlab : (so.2.map lab).map σ = so.2 := by
    rw [List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    have hp' : p < l.length := by
      rw [hlen]
      exact List.mem_range.1 (hperm.mem_iff.1 hp)
    simp [hσ, hlab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', h.idxOf_getElem p hp']
  have hσa : σ a = u.length := by
    have ha : a ∉ u := fun e => (List.nodup_append.1 h).2.2 a e a (List.mem_singleton_self a) rfl
    simp [hσ, hl, List.idxOf_append, ha]
  have htail : ∀ m, ((toLists (tailWord c u) m).map (Sum.map σ σ)) =
      tailWords (l.map c) u.length m := fun m => by
    have e := map_idxOf_tailWord h c u.length (by rw [hlen]; omega) m
    rw [hl, List.take_left] at e
    rw [toLists_tailWord, List.map_map]
    exact e
  have hc : ∀ w : Words n, (letters w : Multiset Letter) =
      (u : Multiset ℕ).map Sum.inl + ((so.2.map lab : List ℕ) : Multiset ℕ).map Sum.inr +
        {Sum.inl a} → Complete w := fun w hw => by
    refine complete_of_letters_eq (S := l.toFinset) (hw.trans ?_)
    have hlv : (l.toFinset).val = (l : Multiset ℕ) := by
      rw [List.toFinset_val, h.dedup]
    have hmap : ((so.2.map lab : List ℕ) : Multiset ℕ) = (l : Multiset ℕ) := by
      refine Multiset.coe_eq_coe.2 ((hperm.map lab).trans (List.Perm.of_eq ?_))
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp [hlab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
    unfold endsOf
    rw [hlv, hmap, hl, ← Multiset.coe_add, Multiset.map_add, Multiset.map_add,
      Multiset.coe_singleton,
      Multiset.map_singleton, Multiset.map_singleton]
    abel
  refine ⟨?_, ?_⟩
  · have hval : ArrowWord.rename σ (toLists (tailWord c u * (headWord (c a) (so.2.map lab) *
        point (c a) (Sum.inl a)))) = fun m => tailWords (l.map c) u.length m ++
          wordsOn (c a) (so.2.map Sum.inr ++ [Sum.inl u.length]) m := by
      funext m
      simp only [ArrowWord.rename, toLists_mul, toLists_headWord, toLists_point, List.map_append,
        htail, wordsOn]
      congr 1
      split_ifs
      · conv_rhs => rw [← hσlab, ← hσa]
        simp [List.map_map]
      · rfl
    have hp := StrandDiagram.wheel_letters_perm (u.map c) (so := so) (by rwa [List.length_map])
    rw [List.length_map] at hp
    obtain ⟨⟨-, hv⟩, -⟩ := StrandDiagram.isValid_tailWords_append (l.map c) (c a)
      (L := u.length) (by simp [hl]) hp
    rw [wordClass_eq_of_rename K (hc _ (by
        rw [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_tailWord,
          Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_headWord,
          letters_point, Multiset.coe_singleton, add_assoc])) σ (hval ▸ hv), hval]
  · have hval : ArrowWord.rename σ (toLists (tailWord c u * (point (c a) (Sum.inl a) *
        headWord (c a) (so.2.map lab)))) = fun m => tailWords (l.map c) u.length m ++
          wordsOn (c a) (Sum.inl u.length :: so.2.map Sum.inr) m := by
      funext m
      simp only [ArrowWord.rename, toLists_mul, toLists_headWord, toLists_point, List.map_append,
        htail, wordsOn]
      congr 1
      split_ifs
      · conv_rhs => rw [← hσlab, ← hσa]
        simp [List.map_map]
      · rfl
    have hp := StrandDiagram.wheel_letters_perm (u.map c) (so := so) (by rwa [List.length_map])
    rw [List.length_map] at hp
    obtain ⟨⟨-, hv⟩, -⟩ := StrandDiagram.isValid_tailWords_append (l.map c) (c a)
      (L := u.length) (by simp [hl])
      ((List.Perm.append_left _ (List.perm_append_singleton _ _).symm).trans hp)
    rw [wordClass_eq_of_rename K (hc _ (by
        rw [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_tailWord,
          Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_headWord,
          letters_point, Multiset.coe_singleton]
        abel)) σ (hval ▸ hv), hval]

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (L : List α) (g : α → List β)
    (f : β → M) : ((L.flatMap g).map f).sum = (L.map fun x => ((g x).map f).sum).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

/-- The cut wheel of labels is the wheel of their word of strands. -/
theorem wheelWord_eq {u : List ℕ} {a : ℕ} (h : (u ++ [a]).Nodup) (c : ℕ → Fin n) :
    wheelWord K c u a = wheelClass K ((u ++ [a]).map c) := by
  have hv : (u ++ [a]).map c = u.map c ++ [c a] := by simp
  rw [wheelClass]
  conv_rhs => rw [hv, StrandDiagram.wheelTerms_append, sum_map_flatMap, List.length_map]
  rw [wheelWord, comb_eq_sum_combOrders]
  generalize hg : combOrders u.length = L
  have hsub : ∀ so ∈ L, so ∈ combOrders u.length := fun so hso => hg ▸ hso
  clear hg
  induction L with
  | nil => simp [br]
  | cons so L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
      ← ih fun s hs => hsub s (List.mem_cons_of_mem _ hs)]
    obtain ⟨e₁, e₂⟩ := wordClass_wheel (K := K) h c (hsub so (List.mem_cons_self ..))
    rw [hv] at e₁ e₂
    simp only [br, add_mul, mul_add, mul_sub, map_sub, map_add, map_smul, smul_mul_assoc,
      mul_smul_comm, heads_single_ofList, tail, tailProd_eq_single, MonoidAlgebra.single_mul_single,
      mul_one, cls_single, one_smul, e₁, e₂, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.cast_neg, neg_mul, one_mul, neg_smul, add_zero]
    abel

theorem comb_append_singleton (u : List ℕ) (b a : ℕ) :
    comb K (u ++ [b]) a = u.foldr (fun x Z => br (gen K x) Z) (br (gen K b) (gen K a)) := by
  rw [comb, List.foldr_append]
  rfl

theorem graft_comb {u : List ℕ} {a : ℕ} (ha : a ∉ u) (b : ℕ) :
    graft (gen K b) a (comb K u a) = comb K (u ++ [b]) a := by
  rw [comb_append_singleton]
  induction u with
  | nil => rw [comb_nil, graft, substHead_gen, if_pos rfl]; rfl
  | cons x u ih =>
    rw [List.mem_cons, not_or] at ha
    rw [comb_cons, graft, map_br, substHead_gen, if_neg (Ne.symm ha.1), List.foldr_cons,
      ← ih ha.2]
    rfl

theorem comb_append_swap (u : List ℕ) (a b : ℕ) :
    comb K (u ++ [b]) a = -comb K (u ++ [a]) b := by
  rw [comb_append_singleton, comb_append_singleton]
  induction u with
  | nil => exact br_swap _ _
  | cons x u ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp [br]
    abel

variable [CharZero K]

/-- Moving the cut to the first tail rotates the word. -/
theorem wheelWord_rotate {u : List ℕ} {a b : ℕ} (h : (b :: (u ++ [a])).Nodup) (c : ℕ → Fin n) :
    wheelWord K c (b :: u) a = wheelWord K c (u ++ [a]) b := by
  have hua := (List.nodup_cons.1 h).2
  have ha : a ∉ u := fun e => (List.nodup_append.1 hua).2.2 a e a (List.mem_singleton_self a) rfl
  have hab : a ≠ b := fun e => (List.nodup_cons.1 h).1 (by simp [e])
  have hb : b ∉ insert a u.toFinset := by
    have := (List.nodup_cons.1 h).1
    simp only [List.mem_append, List.mem_singleton, not_or] at this
    simp [this.1, Ne.symm hab]
  have hX : LieOn (insert a (b :: u).toFinset) (comb K (b :: u) a) := lieOn_comb (u := b :: u) h
  have p := cls_tailProd_perm (List.perm_append_singleton b u).symm c (K := K) 1
    (br (heads K (c a) (comb K (b :: u) a)) (tail K (c a) a))
  have w := cls_wheel_tailProd hX (Finset.mem_insert_self a _) c (c a) (l := [b])
    (fun e => hab (List.mem_singleton.1 e)) (tailProd K c u) 1
  have r := cls_recut (lieOn_comb (K := K) hua) (Finset.mem_insert_self a _) hb (c a) (c b)
    (tailProd K c u) 1 1
  have e1 : heads K (c a) (comb K (b :: u) a) =
      -heads K (c a) (br (comb K u a) (gen K b)) := by
    rw [comb_cons, br_swap, map_neg]
  have e2 : heads K (c b) (graft (gen K b) a (comb K u a)) =
      -heads K (c b) (comb K (u ++ [a]) b) := by
    rw [graft_comb ha, comb_append_swap, map_neg]
  rw [e2] at r
  rw [tailProd_append, tailProd_cons c b [], tailProd_nil] at p
  rw [tailProd_cons, tailProd_nil] at w
  simp only [wheelWord, e1, tailProd_append, tailProd_cons, tailProd_nil, br, map_sub, map_neg,
    mul_sub, sub_mul, mul_neg, neg_mul, mul_one, one_mul, mul_assoc, neg_sub] at p w r ⊢
  linear_combination (norm := abel) p - w - r

/-- The wheel of a word only depends on the cyclic word. -/
theorem wheelClass_rotate_one (v : List (Fin n)) :
    wheelClass K (v.rotate 1) = wheelClass K v := by
  rcases v with _ | ⟨i, v⟩
  · rfl
  rcases List.eq_nil_or_concat v with rfl | ⟨v', x, rfl⟩
  · rw [List.rotate_cons_succ, List.rotate_zero, List.nil_append]
  rw [List.rotate_cons_succ, List.rotate_zero, List.concat_eq_append]
  set m := v'.length
  set c : ℕ → Fin n := fun p => (i :: (v' ++ [x])).getD p i with hc
  set u := List.range' 1 m with hu
  have hl : 0 :: (u ++ [m + 1]) = List.range (m + 2) := by
    rw [List.range_eq_range', hu, List.range'_succ (n := m + 1)]
    refine congrArg (List.cons 0) ?_
    rw [List.range'_concat, Nat.one_mul, Nat.add_comm 1 m]
  have hn : (0 :: (u ++ [m + 1])).Nodup := hl ▸ List.nodup_range
  have hmap : (0 :: (u ++ [m + 1])).map c = i :: (v' ++ [x]) := by
    rw [hl]
    refine List.ext_getElem (by simp [m]) fun p h₁ h₂ => ?_
    simp [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have hn' : ((u ++ [m + 1]) ++ [0]).Nodup := (List.perm_append_singleton _ _).nodup_iff.2 hn
  have h1 := wheelWord_eq (K := K) (u := 0 :: u) (a := m + 1) hn c
  have h2 := wheelWord_eq (K := K) (u := u ++ [m + 1]) (a := 0) hn' c
  rw [List.cons_append] at h1
  rw [List.map_cons, List.cons.injEq] at hmap
  rw [List.map_cons, hmap.1, hmap.2] at h1
  rw [List.map_append, hmap.2, List.map_singleton, hmap.1] at h2
  rw [← h1, ← h2, wheelWord_rotate hn c]

/-- The wheel of a word only depends on the cyclic word. -/
theorem wheelClass_rotate (v : List (Fin n)) (r : ℕ) :
    wheelClass K (v.rotate r) = wheelClass K v := by
  induction r with
  | zero => rw [List.rotate_zero]
  | succ r ih => rw [← List.rotate_rotate, wheelClass_rotate_one, ih]

end StrandWords

end WFoamB
