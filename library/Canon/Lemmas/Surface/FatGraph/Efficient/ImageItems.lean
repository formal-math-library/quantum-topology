/-
The images of the boundary cycles as lists of items.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.Efficient.Items
import Canon.Lemmas.Surface.FatGraph.Faithful

/-!
# Items of boundary cycles and their images

* `Surface.FatGraph.offsetArc_add`, `Surface.FatGraph.keyOffset_mate`: arcs of the circles.
* `Surface.FatGraph.exists_rotate_of_conj_boundary`: reduced items of a path conjugate to a
  boundary cycle are the items of that cycle.
* `Surface.FatGraph.not_conj_offsetArc_boundary`: no arc of a circle is conjugate to one.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {h : H.Dart}

/-! ### Arcs of circles -/

theorem offsetArc_natCast (h : H.Dart) (n : ℕ) : H.offsetArc h n = H.circleArc n h := rfl

@[simp] theorem offsetArc_zero (h : H.Dart) : H.offsetArc h 0 = [] := rfl

theorem offsetArc_negSucc (h : H.Dart) (n : ℕ) :
    H.offsetArc h (Int.negSucc n) =
      H.blowUp.revWalk (H.circleArc (n + 1) ((H.σ ^ (Int.negSucc n)) h)) := rfl

theorem σ_pow_zpow_neg (h : H.Dart) (n : ℕ) : (H.σ ^ n) ((H.σ ^ (-(n : ℤ))) h) = h := by
  rw [← zpow_natCast H.σ n, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
    Equiv.Perm.one_apply]

/-- An arc backwards is the opposite arc from its other end. -/
theorem offsetArc_neg_natCast (h : H.Dart) (n : ℕ) :
    H.offsetArc h (-(n : ℤ)) = H.blowUp.revWalk (H.circleArc n ((H.σ ^ (-(n : ℤ))) h)) := by
  cases n with
  | zero => simp [circleArc]
  | succ n =>
    rw [show -((n + 1 : ℕ) : ℤ) = Int.negSucc n by omega]
    exact offsetArc_negSucc h n

/-- One step more. -/
theorem offsetArc_add_one (h : H.Dart) (k : ℤ) :
    H.blowUp.PathEquiv (H.offsetArc h k ++ H.offsetArc ((H.σ ^ k) h) 1)
      (H.offsetArc h (k + 1)) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by simp, offsetArc_natCast, offsetArc_natCast,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, offsetArc_natCast, zpow_natCast, ← circleArc_add]
  · cases n with
    | zero => simp [PathEquiv.refl]
    | succ n =>
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, offsetArc_neg_natCast,
        offsetArc_neg_natCast, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, offsetArc_natCast,
        show n + 1 = 1 + n by omega, circleArc_add, revWalk_append, pow_one,
        show H.σ ((H.σ ^ (-((1 + n : ℕ) : ℤ))) h) = (H.σ ^ (-(n : ℤ))) h by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
          congr 2
          omega, List.append_assoc]
      refine ((PathEquiv.refl _).append (pathEquiv_revWalk_self _)).trans ?_
      rw [List.append_nil]

/-- Arcs add, up to backtracks. -/
theorem offsetArc_add (h : H.Dart) (j k : ℤ) :
    H.blowUp.PathEquiv (H.offsetArc h j ++ H.offsetArc ((H.σ ^ j) h) k)
      (H.offsetArc h (j + k)) := by
  have e : ∀ k : ℤ, (H.σ ^ k) ((H.σ ^ j) h) = (H.σ ^ (j + k)) h := fun k => by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  induction k using Int.induction_on with
  | zero => simpa using PathEquiv.refl _
  | succ i ih =>
    refine ((PathEquiv.refl _).append (offsetArc_add_one _ _).symm).trans ?_
    rw [← List.append_assoc, e, ← add_assoc]
    exact (ih.append (PathEquiv.refl _)).trans (offsetArc_add_one _ _)
  | pred i ih =>
    set u := H.offsetArc ((H.σ ^ (j + (-(i : ℤ) - 1))) h) 1
    have h1 := offsetArc_add_one ((H.σ ^ j) h) (-(i : ℤ) - 1)
    have h2 := offsetArc_add_one h (j + (-(i : ℤ) - 1))
    rw [e, sub_add_cancel] at h1
    rw [add_assoc, sub_add_cancel] at h2
    have cancel : ∀ a, H.blowUp.PathEquiv (a ++ u ++ H.blowUp.revWalk u) a := fun a => by
      have := (PathEquiv.refl a).append (pathEquiv_self_revWalk u)
      rwa [← List.append_assoc, List.append_nil] at this
    have h3 := (((PathEquiv.refl (H.offsetArc h j)).append h1).trans ih).trans h2.symm
    rw [← List.append_assoc] at h3
    exact (cancel _).symm.trans ((h3.append (PathEquiv.refl _)).trans (cancel _))

theorem keyOffset_mate {e : H.Dart × ℕ} (he : H.IsChordEnd e) :
    H.keyOffset (H.mate e) = -H.keyOffset e := by
  have hm : (H.mate e).1 ∈ H.marked ↔ e.1 ∈ H.marked := (sameVertex_mateDart e).mem_marked.symm
  unfold keyOffset
  by_cases h1 : e.1 ∈ H.marked
  · have hk := keyBound_of_mem h1
    have hiff := he.mate_snd_le_iff h1
    have hv : H.valence (H.mate e).1 = H.valence e.1 :=
      valence_eq_of_sameVertex (sameVertex_mateDart e)
    have hb := he.2
    rw [if_pos (hm.2 h1), if_pos h1, hv, keyBound_mate]
    by_cases h2 : e.2 ≤ H.valence e.1
    · rw [if_pos h2, if_neg (fun h => (hiff.1 h).not_ge h2), mate_snd]
      omega
    · rw [if_neg h2, if_pos (hiff.2 (not_le.1 h2)), mate_snd]
      omega
  · rw [if_neg fun h => h1 (hm.1 h), if_neg h1, neg_zero]

theorem offsetArc_of_notMem {h : H.Dart} (hm : h ∉ H.marked) (k : ℤ) : H.offsetArc h k = [] := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact circleArc_of_notMem hm n
  · have h1 : (H.σ ^ (-(n : ℤ))) h ∉ H.marked := fun h' => hm (by
      have := pow_mem_marked h' n
      rwa [σ_pow_zpow_neg] at this)
    rw [offsetArc_neg_natCast, circleArc_of_notMem h1, revWalk_nil]

theorem mem_circleArc {n : ℕ} {x : H.blowUp.Dart} (hx : x ∈ H.circleArc n h) :
    ∃ a, x = .inr (a, true) := by
  induction n generalizing h with
  | zero => simp [circleArc] at hx
  | succ n ih =>
    by_cases hm : h ∈ H.marked
    · rw [circleArc, dif_pos hm] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨_, rfl⟩, ih hx]
    · simp [circleArc, hm] at hx

theorem mem_offsetArc {k : ℤ} {x : H.blowUp.Dart} (hx : x ∈ H.offsetArc h k) :
    ∃ a, x = .inr (a, decide (0 ≤ k)) := by
  cases k with
  | ofNat n =>
    obtain ⟨a, rfl⟩ := mem_circleArc (hx : x ∈ H.circleArc n h)
    exact ⟨a, rfl⟩
  | negSucc n =>
    rw [offsetArc_negSucc, revWalk, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := mem_circleArc (List.mem_reverse.1 hy)
    exact ⟨a, rfl⟩

theorem length_circleArc (hm : h ∈ H.marked) (n : ℕ) : (H.circleArc n h).length = n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [circleArc, dif_pos hm]
    exact congrArg Nat.succ (ih ((H.σ_mem_marked h).2 hm))

theorem length_offsetArc (hm : h ∈ H.marked) (k : ℤ) :
    (H.offsetArc h k).length = k.natAbs := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [offsetArc_natCast, length_circleArc hm, Int.natAbs_natCast]
  · have h1 : (H.σ ^ (-(n : ℤ))) h ∈ H.marked := by
      have := (sameVertex_σ_pow ((H.σ ^ (-(n : ℤ))) h) n).mem_marked
      rw [σ_pow_zpow_neg] at this
      exact this.2 hm
    rw [offsetArc_neg_natCast, length_revWalk, length_circleArc h1, Int.natAbs_neg,
      Int.natAbs_natCast]

/-! ### Words of items -/

theorem itemsWord_cons (i : H.Dart × ℤ) (l : List (H.Dart × ℤ)) :
    H.itemsWord (i :: l) = .inl i.1 :: (H.offsetArc (H.τ i.1) i.2 ++ H.itemsWord l) := by
  rfl

@[simp] theorem itemsWord_nil (H : FatGraph) : H.itemsWord [] = [] := rfl

theorem itemsWord_append (l m : List (H.Dart × ℤ)) :
    H.itemsWord (l ++ m) = H.itemsWord l ++ H.itemsWord m :=
  List.flatMap_append

/-- Items which follow each other without backtracks give a path without backtracks. -/
theorem isReduced_itemsWord : ∀ {l : List (H.Dart × ℤ)},
    l.IsChain (fun i j => H.IsItemPair i j ∧ ¬ H.IsBacktrack i j) →
      H.blowUp.IsReduced (H.itemsWord l)
  | [], _ => List.IsChain.nil
  | i :: l, hl => by
    have ih := isReduced_itemsWord (List.IsChain.tail hl)
    have harc : H.blowUp.IsReduced (H.offsetArc (H.τ i.1) i.2) :=
      isReduced_of_forall_inr fun _ => mem_offsetArc
    have h1 : H.blowUp.IsReduced (H.offsetArc (H.τ i.1) i.2 ++ H.itemsWord l) := by
      refine isReduced_append_iff.2 ⟨harc, ih, fun x hx y hy e => ?_⟩
      cases l with
      | nil => simp at hy
      | cons j l =>
        obtain ⟨a, rfl⟩ := mem_offsetArc (List.mem_of_getLast? hx)
        obtain rfl : Sum.inl j.1 = y := Option.some.inj (itemsWord_cons j l ▸ hy :)
        exact Sum.inl_ne_inr (show (Sum.inl j.1 : H.Dart ⊕ _) = Sum.inr _ from e)
    rw [itemsWord_cons]
    cases hw : H.offsetArc (H.τ i.1) i.2 ++ H.itemsWord l with
    | nil => exact List.IsChain.singleton _
    | cons y rest =>
      rw [hw] at h1
      refine List.IsChain.cons_cons (fun e => ?_) h1
      have e' : y = .inl (H.τ i.1) := e
      subst e'
      cases hh : H.offsetArc (H.τ i.1) i.2 with
      | cons z zs =>
        rw [hh] at hw
        obtain ⟨a, ha⟩ := mem_offsetArc (h := H.τ i.1) (k := i.2) (x := z) (by
          rw [hh]; exact List.mem_cons_self)
        exact Sum.inl_ne_inr ((List.cons.inj hw).1.symm.trans ha)
      | nil =>
        rw [hh, List.nil_append] at hw
        cases l with
        | nil => simp at hw
        | cons j l =>
          rw [itemsWord_cons] at hw
          obtain ⟨⟨-, -, hn⟩, hb⟩ := (List.isChain_cons_cons.1 hl).1
          refine hb ⟨Sum.inl.inj (List.cons.inj hw).1, ?_⟩
          by_cases hm : H.τ i.1 ∈ H.marked
          · have := length_offsetArc hm i.2
            rw [hh, List.length_nil] at this
            omega
          · exact hn hm

/-- The items are read off from their word. -/
theorem itemsWord_injective : ∀ {l m : List (H.Dart × ℤ)},
    (∀ i ∈ l, H.τ i.1 ∉ H.marked → i.2 = 0) → (∀ i ∈ m, H.τ i.1 ∉ H.marked → i.2 = 0) →
      H.itemsWord l = H.itemsWord m → l = m
  | [], [], _, _, _ => rfl
  | [], j :: m, _, _, e => absurd e (List.cons_ne_nil _ _).symm
  | i :: l, [], _, _, e => absurd e (List.cons_ne_nil _ _)
  | i :: l, j :: m, hl, hm, e => by
    rw [itemsWord_cons, itemsWord_cons] at e
    obtain ⟨e1', e2⟩ := List.cons.inj e
    have e1 : i.1 = j.1 := Sum.inl.inj e1'
    rw [← e1] at e2
    have key : ∀ (a b : List H.blowUp.Dart) (p q : List (H.Dart × ℤ)),
        (∀ x ∈ a, ∀ d, x ≠ .inl d) → (∀ x ∈ b, ∀ d, x ≠ .inl d) →
        a ++ H.itemsWord p = b ++ H.itemsWord q → a = b := by
      intro a
      induction a with
      | nil =>
        intro b p q _ hb e
        cases b with
        | nil => rfl
        | cons y b =>
          cases p with
          | nil => simp at e
          | cons i p =>
            rw [itemsWord_cons, List.nil_append] at e
            exact absurd (List.cons.inj e).1.symm (hb y List.mem_cons_self i.1)
      | cons x a ih =>
        intro b p q ha hb e
        cases b with
        | nil =>
          cases q with
          | nil => simp at e
          | cons i q =>
            rw [itemsWord_cons, List.nil_append] at e
            exact absurd (List.cons.inj e).1 (ha x List.mem_cons_self i.1)
        | cons y b =>
          rw [(List.cons.inj e).1, ih b p q (fun z hz => ha z (List.mem_cons_of_mem _ hz))
            (fun z hz => hb z (List.mem_cons_of_mem _ hz)) (List.cons.inj e).2]
    have hnl : ∀ (k : ℤ), ∀ x ∈ H.offsetArc (H.τ i.1) k, ∀ d, x ≠ .inl d := fun k x hx d e => by
      obtain ⟨a, ha⟩ := mem_offsetArc hx
      exact Sum.inl_ne_inr (e.symm.trans ha)
    have harc := key _ _ _ _ (hnl _) (hnl _) e2
    rw [harc, List.append_right_inj] at e2
    have hij : i.2 = j.2 := by
      by_cases hi : H.τ i.1 ∈ H.marked
      · have h1 := length_offsetArc hi i.2
        have h2 := length_offsetArc hi j.2
        rw [harc, h2] at h1
        rcases Int.natAbs_eq_natAbs_iff.1 h1 with h3 | h3
        · exact h3.symm
        · by_contra hne
          have hpos : H.offsetArc (H.τ i.1) j.2 ≠ [] := fun h0 => by
            rw [h0, List.length_nil] at h2
            omega
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hpos
          obtain ⟨a, rfl⟩ := mem_offsetArc hx
          obtain ⟨b, hb⟩ := mem_offsetArc (harc ▸ hx : _ ∈ H.offsetArc (H.τ i.1) i.2)
          have := congrArg Prod.snd (Sum.inr.inj hb)
          rw [decide_eq_decide] at this
          omega
      · rw [hl i List.mem_cons_self hi, hm j List.mem_cons_self (e1 ▸ hi)]
    rw [Prod.ext e1 hij, itemsWord_injective (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (fun k hk => hm k (List.mem_cons_of_mem _ hk)) e2]

/-- A split of a word of items before a dart of the graph is a split of the items. -/
theorem exists_split_itemsWord : ∀ {l : List (H.Dart × ℤ)} {P Q : List H.blowUp.Dart} {a : H.Dart},
    H.itemsWord l = P ++ .inl a :: Q → ∃ l₁ l₂, l = l₁ ++ l₂ ∧ P = H.itemsWord l₁
  | [], P, Q, a, e => by simp at e
  | i :: l, [], Q, a, _ => ⟨[], i :: l, rfl, rfl⟩
  | i :: l, x :: P, Q, a, e => by
    rw [itemsWord_cons] at e
    obtain ⟨hxe, e'⟩ := List.cons.inj e
    subst hxe
    change H.offsetArc (H.τ i.1) i.2 ++ H.itemsWord l = P ++ .inl a :: Q at e'
    rcases List.append_eq_append_iff.1 e' with ⟨P', hP, hP'⟩ | ⟨c, hc, hc'⟩
    · obtain ⟨l₁, l₂, rfl, rfl⟩ := exists_split_itemsWord hP'
      exact ⟨i :: l₁, l₂, rfl, by rw [itemsWord_cons, hP]⟩
    · cases c with
      | nil =>
        obtain ⟨l₁, l₂, rfl, h1⟩ := exists_split_itemsWord (l := l) (P := [])
          (by simpa using hc'.symm)
        refine ⟨i :: l₁, l₂, rfl, ?_⟩
        rw [itemsWord_cons, ← h1, List.append_nil]
        rw [List.append_nil] at hc
        rw [hc]
      | cons y c =>
        obtain ⟨b, hb⟩ := mem_offsetArc (h := H.τ i.1) (k := i.2) (x := y) (by rw [hc]; simp)
        exact absurd ((List.cons.inj hc').1.trans hb) Sum.inl_ne_inr

theorem onCycle_self_next (a : H.Dart) : H.OnCycle a (H.next a) :=
  (onCycle_refl a).next

theorem cycleWord_ne_nil (d : H.Dart) : H.cycleWord d ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_cycleWord]; exact cyclePeriod_pos d)

/-- The items along a boundary cycle follow each other without backtracks. -/
theorem isChain_boundaryItem (hσ : ∀ a ∉ H.marked, H.σ a ≠ a) {l : List H.Dart}
    (hl : l.IsChain fun a b => b = H.next a) :
    (l.map H.boundaryItem).IsChain (fun i j => H.IsItemPair i j ∧ ¬ H.IsBacktrack i j) := by
  refine List.isChain_map H.boundaryItem |>.2 (hl.imp fun a b hb => ?_)
  subst hb
  refine ⟨⟨sameVertex_σ _, fun hm => ?_, fun hm => if_neg hm⟩, ?_⟩
  · change H.next a = (H.σ ^ (if H.τ a ∈ H.marked then (1 : ℤ) else 0)) (H.τ a)
    rw [if_pos (show H.τ a ∈ H.marked from hm), zpow_one]
    rfl
  · rintro ⟨h1, h2⟩
    change (if H.τ a ∈ H.marked then (1 : ℤ) else 0) = 0 at h2
    split_ifs at h2 with hm
    · exact one_ne_zero h2
    · exact hσ _ hm h1

theorem isChain_cycleWord_append (e : H.Dart) :
    (H.cycleWord e ++ H.cycleWord e).IsChain fun a b => b = H.next a := by
  have h : ∀ n, ((List.range n).map (H.next^[·] e)).IsChain fun a b => b = H.next a := by
    intro n
    rw [List.isChain_map]
    exact (List.isChain_range_succ _ n).2 (fun m _ => Function.iterate_succ_apply' _ _ _) |>
      fun h => (List.IsChain.prefix h (by rw [List.range_succ]; exact List.prefix_append _ _))
  have he : H.cycleWord e ++ H.cycleWord e =
      (List.range (H.cyclePeriod e + H.cyclePeriod e)).map (H.next^[·] e) := by
    rw [List.range_add, List.map_append, List.map_map]
    refine congrArg (H.cycleWord e ++ ·) (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply]
    rw [← Function.iterate_mod_minimalPeriod_eq (n := H.cyclePeriod e + i)]
    simp [cyclePeriod, Function.iterate_mod_minimalPeriod_eq]
  exact he ▸ h _

theorem isReduced_boundary_append (hσ : ∀ a ∉ H.marked, H.σ a ≠ a) (e : H.Dart) :
    H.blowUp.IsReduced (H.itemsWord ((H.cycleWord e).map H.boundaryItem) ++
      H.itemsWord ((H.cycleWord e).map H.boundaryItem)) := by
  rw [← itemsWord_append, ← List.map_append]
  exact isReduced_itemsWord (isChain_boundaryItem hσ (isChain_cycleWord_append e))

/-- An arc of a circle is not conjugate to a boundary cycle. -/
theorem not_conj_offsetArc_boundary (hσ : ∀ a ∉ H.marked, H.σ a ≠ a) (e : H.Dart) (h : H.Dart)
    (k : ℤ) (c : List H.blowUp.Dart) :
    ¬ H.blowUp.PathEquiv (H.offsetArc h k)
      (c ++ H.itemsWord ((H.cycleWord e).map H.boundaryItem) ++ H.blowUp.revWalk c) := by
  intro hp
  obtain ⟨n, hn⟩ := eq_rotate_of_conj (isReduced_of_forall_inr fun x hx => by
      rcases List.mem_append.1 hx with hx | hx <;> exact mem_offsetArc hx)
    (isReduced_boundary_append hσ e) hp
  obtain ⟨a, t, ht⟩ : ∃ a t, (H.cycleWord e).map H.boundaryItem = a :: t :=
    List.exists_cons_of_ne_nil (by simpa using cycleWord_ne_nil e)
  have hmem :
      @Membership.mem H.blowUp.Dart (List H.blowUp.Dart) _ (H.offsetArc h k) (.inl a.1) := by
    rw [hn]
    refine List.mem_rotate.2 ?_
    rw [ht, itemsWord_cons]
    exact List.mem_cons_self
  obtain ⟨b, hb⟩ := mem_offsetArc hmem
  exact Sum.inl_ne_inr hb

/-- Reduced cyclic items of a path which is conjugate to a boundary cycle are, from some place on,
the items of that cycle. -/
theorem exists_rotate_of_conj_boundary (hσ : ∀ a ∉ H.marked, H.σ a ≠ a)
    {l : List (H.Dart × ℤ)} (hne : l ≠ [])
    (hl : (l ++ l.take 1).IsChain (fun i j => H.IsItemPair i j ∧ ¬ H.IsBacktrack i j))
    (e : H.Dart) {c : List H.blowUp.Dart}
    (hp : H.blowUp.PathEquiv (H.itemsWord l)
      (c ++ H.itemsWord ((H.cycleWord e).map H.boundaryItem) ++ H.blowUp.revWalk c)) :
    ∃ n, l = ((H.cycleWord e).map H.boundaryItem).rotate n := by
  have hll : (l ++ l).IsChain (fun i j => H.IsItemPair i j ∧ ¬ H.IsBacktrack i j) := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h1 := List.isChain_append.1 (show ((a :: t) ++ [a]).IsChain _ from hl)
    refine List.isChain_append.2 ⟨h1.1, h1.1, fun x hx y hy => h1.2.2 x hx y ?_⟩
    simpa using hy
  have hred : H.blowUp.IsReduced (H.itemsWord l ++ H.itemsWord l) := by
    rw [← itemsWord_append]
    exact isReduced_itemsWord hll
  obtain ⟨n, hn⟩ := eq_rotate_of_conj hred (isReduced_boundary_append hσ e) hp
  set m := (H.cycleWord e).map H.boundaryItem
  have hm0 : m ≠ [] := by simpa [m] using cycleWord_ne_nil e
  set k := n % (H.itemsWord m).length
  have hW : H.itemsWord m ≠ [] := by
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hm0
    rw [ht, itemsWord_cons]
    exact List.cons_ne_nil _ _
  have hk : k < (H.itemsWord m).length := Nat.mod_lt _ (List.length_pos_of_ne_nil hW)
  have hrot : H.itemsWord l = (H.itemsWord m).drop k ++ (H.itemsWord m).take k := by
    rw [hn, List.rotate_eq_drop_append_take_mod]
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨Q, hQ⟩ : ∃ Q, (H.itemsWord m).drop k = .inl a.1 :: Q := by
    obtain ⟨y, Q, hy⟩ := List.exists_cons_of_ne_nil
      (fun h0 => by simp [List.drop_eq_nil_iff] at h0; omega : (H.itemsWord m).drop k ≠ [])
    rw [hy, itemsWord_cons] at hrot
    exact ⟨Q, by rw [hy, (List.cons.inj hrot).1]⟩
  obtain ⟨m₁, m₂, hm, hP⟩ := exists_split_itemsWord
    (show H.itemsWord m = (H.itemsWord m).take k ++ .inl a.1 :: Q by
      rw [← hQ, List.take_append_drop])
  refine ⟨m₁.length, itemsWord_injective (fun i hi => ?_) (fun i hi => ?_) ?_⟩
  · obtain ⟨p, q, hpq⟩ := List.append_of_mem (show i ∈ a :: t from hi)
    have h1 := hll
    rw [hpq, List.append_assoc] at h1
    have h2 := (List.isChain_append.1 h1).2.1
    rw [List.cons_append] at h2
    obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil
      (fun h0 => by simp at h0 : q ++ (p ++ i :: q) ≠ [])
    rw [hr] at h2
    exact (List.isChain_cons_cons.1 h2).1.1.2.2
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 (List.mem_rotate.1 hi)
    exact fun h => if_neg h
  · rw [hm, List.rotate_append_length_eq, itemsWord_append]
    have hlen : ((H.itemsWord m).take k).length = (H.itemsWord m₁).length := congrArg List.length hP
    rw [hrot, hP]
    congr 1
    have := congrArg H.itemsWord hm
    rw [itemsWord_append] at this
    rw [this, List.drop_append_of_le_length (by rw [← hlen, List.length_take]; omega),
      List.drop_eq_nil_of_le (by rw [← hlen, List.length_take]; omega), List.nil_append]

end FatGraph

end Surface

end
