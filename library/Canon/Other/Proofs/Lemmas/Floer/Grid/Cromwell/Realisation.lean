import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Uniqueness
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Set.Infinite

/-!
# Grid diagrams with given jumps

A sequence of jumps, followed by padding, is realised by running it on levels in `ℚ`: every jump
gives its strand a fresh level in the gap where it lands, and the padding brings the levels back
to those at the start. Numbering the levels from below gives the rows of a grid diagram.
-/

namespace Canon.GridDiagram

open Finset

/-- A sequence of exchanges of levels, with the jumps that they make. -/
inductive LevelRun : Finset ℚ → List (ℚ × ℚ) → List (ℕ × ℕ) → Finset ℚ → Prop
  | nil (S : Finset ℚ) : LevelRun S [] [] S
  | cons {S S' : Finset ℚ} {x y : ℚ} {ps : List (ℚ × ℚ)} {l : List (ℕ × ℕ)} (i j : ℕ)
      (hx : x ∈ S) (hy : y ∉ S) (hi : {z ∈ S | z < x}.card = i)
      (hj : {z ∈ S.erase x | z < y}.card = j)
      (h : LevelRun (insert y (S.erase x)) ps l S') :
      LevelRun S ((x, y) :: ps) ((i, j) :: l) S'

theorem LevelRun.append {S S' S'' : Finset ℚ} {ps ps' : List (ℚ × ℚ)} {l l' : List (ℕ × ℕ)}
    (h : LevelRun S ps l S') (h' : LevelRun S' ps' l' S'') :
    LevelRun S (ps ++ ps') (l ++ l') S'' := by
  induction h with
  | nil => exact h'
  | cons i j hx hy hi hj _ ih => exact .cons i j hx hy hi hj (ih h')

theorem LevelRun.card_eq {S S' : Finset ℚ} {ps : List (ℚ × ℚ)} {l : List (ℕ × ℕ)}
    (h : LevelRun S ps l S') : S'.card = S.card := by
  induction h with
  | nil => rfl
  | cons i j hx hy _ _ _ ih =>
    rw [ih, card_insert_of_notMem fun h ↦ hy (mem_of_mem_erase h), card_erase_of_mem hx]
    exact Nat.sub_add_cancel (card_pos.2 ⟨_, hx⟩)

/-- Between `j` points of `T` below and the rest above there is room outside any finite set. -/
theorem exists_gap (T U : Finset ℚ) {j : ℕ} (hj : j ≤ T.card) :
    ∃ y ∉ U, {z ∈ T | z < y}.card = j := by
  suffices H : ∀ B, (∀ x ∈ T, x < B) → ∃ lo hi, lo < hi ∧ hi ≤ B ∧
      ∀ y, lo < y → y < hi → {z ∈ T | z < y}.card = j by
    obtain ⟨B, hB⟩ := Finset.exists_le T
    obtain ⟨lo, hi, hlt, -, h⟩ := H (B + 1) fun x hx ↦ (hB x hx).trans_lt (lt_add_one B)
    obtain ⟨y, hy, hyU⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset U
    exact ⟨y, hyU, h y hy.1 hy.2⟩
  induction T using Finset.induction_on_max generalizing j with
  | empty => exact fun B _ ↦ ⟨B - 1, B, sub_one_lt B, le_rfl, fun y _ _ ↦ by simp_all⟩
  | insert a s has ih =>
    intro B hB
    have ha : a ∉ s := fun h ↦ lt_irrefl a (has a h)
    rw [card_insert_of_notMem ha] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨lo, hi, hlt, hle, h⟩ := ih (Nat.lt_succ_iff.1 hlt) a has
      refine ⟨lo, hi, hlt, hle.trans (hB a (mem_insert_self a s)).le, fun y h₁ h₂ ↦ ?_⟩
      rw [filter_insert, if_neg (h₂.trans_le hle).not_gt]
      exact h y h₁ h₂
    · refine ⟨a, B, hB a (mem_insert_self a s), le_rfl, fun y h₁ _ ↦ ?_⟩
      rw [filter_true_of_mem fun x hx ↦
        (mem_insert.1 hx).elim (fun e ↦ e ▸ h₁) fun h ↦ (has x h).trans h₁,
        card_insert_of_notMem ha]

/-- Any word of jumps can be run from any levels, each jump making a new level outside `U`. -/
theorem exists_levelRun (l : List (ℕ × ℕ)) (S U : Finset ℚ)
    (hl : ∀ p ∈ l, p.1 < S.card ∧ p.2 < S.card) :
    ∃ ps S', LevelRun S ps l S' ∧ (ps.map Prod.snd).Nodup ∧ ∀ y ∈ ps.map Prod.snd, y ∉ U := by
  induction l generalizing S U with
  | nil => exact ⟨[], S, .nil S, List.nodup_nil, by simp⟩
  | cons p l ih =>
    obtain ⟨hi, hj⟩ := hl p (List.mem_cons_self ..)
    obtain ⟨x, hx, hxi⟩ := exists_card_below_eq hi
    obtain ⟨y, hyU, hyj⟩ := exists_gap (S.erase x) (U ∪ S) (j := p.2)
      (by rw [card_erase_of_mem hx]; omega)
    rw [mem_union, not_or] at hyU
    have hcard : (insert y (S.erase x)).card = S.card := by
      rw [card_insert_of_notMem fun h ↦ hyU.2 (mem_of_mem_erase h), card_erase_of_mem hx]
      omega
    obtain ⟨ps, S', hrun, hnd, hU⟩ := ih (insert y (S.erase x)) (insert y U) fun q hq ↦ by
      rw [hcard]
      exact hl q (List.mem_cons_of_mem _ hq)
    refine ⟨(x, y) :: ps, S', .cons p.1 p.2 hx hyU.2 hxi hyj hrun, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun h ↦ hU y h (mem_insert_self y U), hnd⟩
    · simp only [List.map_cons, List.mem_cons]
      rintro z (rfl | hz)
      · exact hyU.1
      · exact fun h ↦ hU z hz (mem_insert_of_mem h)

private theorem image_Ico_eq_insert {α : Type*} [DecidableEq α] {f : ℕ → α} {k b : ℕ} (hk : k < b) :
    (Ico k b).image f = insert (f k) ((Ico (k + 1) b).image f) := by
  rw [Nat.Ico_succ_left_eq_erase_Ico, ← image_insert, insert_erase (mem_Ico.2 ⟨le_rfl, hk⟩)]

/-- The first pass of the padding lifts all levels above `M`, from the top down. -/
theorem exists_levelRun_down (M : ℚ) (b : ℕ) : ∀ k ≤ b, ∀ T : Finset ℚ, T.card = k →
    (∀ x ∈ T, x < M) → ∃ ps,
      LevelRun (T ∪ (Ico k b).image fun i : ℕ ↦ M + (i : ℚ)) ps
          ((List.range k).reverse.map fun i ↦ (i, i)) ((range b).image fun i : ℕ ↦ M + (i : ℚ)) ∧
        ps.map Prod.snd = (List.range k).reverse.map fun i : ℕ ↦ M + (i : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro _ T hT _
    obtain rfl := card_eq_zero.1 hT
    rw [empty_union, ← range_eq_Ico]
    exact ⟨[], .nil _, rfl⟩
  | succ k ih =>
    intro hk T hT hTM
    have hne : T.Nonempty := card_pos.1 (by omega)
    set a := T.max' hne with ha
    have haT : a ∈ T := T.max'_mem hne
    have hcard : (T.erase a).card = k := by rw [card_erase_of_mem haT]; omega
    obtain ⟨ps, hrun, hps⟩ := ih (by omega) (T.erase a) hcard
      fun x hx ↦ hTM x (mem_of_mem_erase hx)
    have hup : ∀ z ∈ (Ico (k + 1) b).image (fun i : ℕ ↦ M + (i : ℚ)), M + k < z := fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      have : (k : ℚ) < i := by exact_mod_cast (mem_Ico.1 hi).1
      linarith
    have hMk : M ≤ M + (k : ℚ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hlow : ∀ x ∈ T, x < M + (k : ℚ) := fun x hx ↦ (hTM x hx).trans_le hMk
    have herase : (T ∪ (Ico (k + 1) b).image fun i : ℕ ↦ M + (i : ℚ)).erase a =
        T.erase a ∪ (Ico (k + 1) b).image fun i : ℕ ↦ M + (i : ℚ) := by
      rw [erase_union_distrib, erase_eq_of_notMem fun h ↦
        ((hlow a haT).trans (hup a h)).false]
    refine ⟨(a, M + k) :: ps, ?_, by simp [List.range_succ, hps]⟩
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    refine .cons k k (mem_union_left _ haT) (fun h ↦ ?_) ?_ ?_ ?_
    · exact (mem_union.1 h).elim (fun h ↦ (hlow _ h).false) fun h ↦ (hup _ h).false
    · conv_rhs => rw [← hcard]
      refine congrArg card (Finset.ext fun z ↦ ?_)
      simp only [mem_filter, mem_union, mem_erase]
      refine ⟨fun ⟨h, hz⟩ ↦ ⟨hz.ne, h.resolve_right fun h ↦
        ((hlow a haT).trans (hup z h)).asymm hz⟩,
        fun ⟨hne', h⟩ ↦ ⟨Or.inl h, lt_of_le_of_ne (T.le_max' z h) hne'⟩⟩
    · rw [herase]
      conv_rhs => rw [← hcard]
      refine congrArg card (Finset.ext fun z ↦ ?_)
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨h, hz⟩ ↦ h.resolve_right fun h ↦ (hup z h).asymm hz,
        fun h ↦ ⟨Or.inl h, hlow z (mem_of_mem_erase h)⟩⟩
    · rw [herase, ← union_insert]
      rw [image_Ico_eq_insert (by omega : k < b)] at hrun
      exact hrun

/-- The second pass of the padding puts the levels `0, …, b - 1` back, from the bottom up. -/
theorem exists_levelRun_up (M : ℚ) (b : ℕ) (hM : (b : ℚ) ≤ M) : ∀ d k, k + d = b → ∃ ps,
    LevelRun ((range k).image (fun i : ℕ ↦ (i : ℚ)) ∪ (Ico k b).image fun i : ℕ ↦ M + (i : ℚ)) ps
        ((List.range' k d).map fun i ↦ (i, i)) ((range b).image fun i : ℕ ↦ (i : ℚ)) ∧
      ps.map Prod.snd = (List.range' k d).map fun i : ℕ ↦ (i : ℚ) := by
  intro d
  induction d with
  | zero =>
    rintro k rfl
    exact ⟨[], by simpa using LevelRun.nil _, rfl⟩
  | succ d ih =>
    intro k hk
    obtain ⟨ps, hrun, hps⟩ := ih (k + 1) (by omega)
    set low := (range k).image fun i : ℕ ↦ (i : ℚ) with hlowdef
    have hlow : ∀ z ∈ low, z < (k : ℚ) := fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      exact_mod_cast Finset.mem_range.1 hi
    have hkM : (k : ℚ) < M := lt_of_lt_of_le (by exact_mod_cast (by omega : k < b)) hM
    have hMk : M ≤ M + (k : ℚ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hup : ∀ z ∈ (Ico (k + 1) b).image (fun i : ℕ ↦ M + (i : ℚ)), M + k < z := fun z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      have : (k : ℚ) < i := by exact_mod_cast (mem_Ico.1 hi).1
      linarith
    have hcard : low.card = k := by
      rw [hlowdef, card_image_of_injective _ Nat.cast_injective, card_range]
    have hsplit : (Ico k b).image (fun i : ℕ ↦ M + (i : ℚ)) =
        insert (M + (k : ℚ)) ((Ico (k + 1) b).image fun i : ℕ ↦ M + (i : ℚ)) :=
      image_Ico_eq_insert (by omega)
    have herase : (low ∪ (Ico k b).image fun i : ℕ ↦ M + (i : ℚ)).erase (M + k) =
        low ∪ (Ico (k + 1) b).image fun i : ℕ ↦ M + (i : ℚ) := by
      rw [erase_union_distrib, hsplit, erase_eq_of_notMem fun h ↦
        ((hlow _ h).trans (hkM.trans_le hMk)).false, erase_insert fun h ↦ (hup _ h).false]
    refine ⟨(M + k, (k : ℚ)) :: ps, ?_, by simp [List.range'_succ, hps]⟩
    rw [List.range'_succ, List.map_cons]
    refine .cons k k ?_ ?_ ?_ ?_ ?_
    · rw [hsplit]
      exact mem_union_right _ (mem_insert_self _ _)
    · intro h
      rcases mem_union.1 h with h | h
      · exact (hlow _ h).false
      · rw [hsplit] at h
        rcases mem_insert.1 h with h | h
        · exact (hkM.trans_le hMk).ne h
        · exact ((hkM.trans_le hMk).trans (hup _ h)).false
    · conv_rhs => rw [← hcard]
      refine congrArg card (Finset.ext fun z ↦ ?_)
      simp only [mem_filter, mem_union, hsplit, mem_insert]
      refine ⟨fun ⟨h, hz⟩ ↦ h.resolve_right ?_, fun h ↦
        ⟨Or.inl h, (hlow z h).trans (hkM.trans_le hMk)⟩⟩
      rintro (rfl | h)
      · exact hz.false
      · exact (hup z h).asymm hz
    · conv_rhs => rw [← hcard]
      rw [herase]
      refine congrArg card (Finset.ext fun z ↦ ?_)
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨h, hz⟩ ↦ h.resolve_right fun h ↦
        ((hkM.trans_le hMk).trans (hup z h)).asymm hz, fun h ↦ ⟨Or.inl h, hlow z h⟩⟩
    · rw [herase, ← insert_union, hlowdef, ← image_insert, ← range_add_one]
      exact hrun

/-- The successive states of a run. -/
theorem LevelRun.exists_states {S S' : Finset ℚ} {ps : List (ℚ × ℚ)} {l : List (ℕ × ℕ)}
    (h : LevelRun S ps l S') :
    l.length = ps.length ∧ ∃ St : ℕ → Finset ℚ, St 0 = S ∧ St ps.length = S' ∧
      ∀ t (ht : t < ps.length), (ps[t]).1 ∈ St t ∧ (ps[t]).2 ∉ St t ∧
        St (t + 1) = insert (ps[t]).2 ((St t).erase (ps[t]).1) ∧
        l[t]? = some ({z ∈ St t | z < (ps[t]).1}.card,
          {z ∈ (St t).erase (ps[t]).1 | z < (ps[t]).2}.card) := by
  induction h with
  | nil S => exact ⟨rfl, fun _ ↦ S, rfl, rfl, fun t ht ↦ absurd ht (by simp)⟩
  | @cons S S' x y ps l i j hx hy hi hj _ ih =>
    obtain ⟨hlen, St, h0, hend, hstep⟩ := ih
    refine ⟨by simp [hlen], fun t ↦ Nat.casesOn t S St, rfl, hend, fun t ht ↦ ?_⟩
    obtain _ | t := t
    · exact ⟨hx, hy, by simp [h0], by simp [hi, hj]⟩
    · simpa using hstep t (by simpa using ht)

/-- A periodic run in which every level at the start is born again is realised by a diagram. -/
theorem exists_realizes_of_levelRun {S : Finset ℚ} {ps : List (ℚ × ℚ)} {l : List (ℕ × ℕ)}
    (h : LevelRun S ps l S) (hnd : (ps.map Prod.snd).Nodup) (hpos : 0 < ps.length)
    (hS : ∀ x ∈ S, x ∈ ps.map Prod.snd) :
    ∃ (n : ℕ) (G : GridDiagram n), G.Realizes S.card l := by
  obtain ⟨hlen, St, h0, hend, hstep⟩ := h.exists_states
  let n := ps.length
  let δ : Fin n → ℚ := fun t ↦ (ps[t.val]).1
  let β : Fin n → ℚ := fun t ↦ (ps[t.val]).2
  have hδ : ∀ t : Fin n, δ t ∈ St t := fun t ↦ (hstep t t.isLt).1
  have hβ : ∀ t : Fin n, β t ∉ St t := fun t ↦ (hstep t t.isLt).2.1
  have hnext : ∀ t : Fin n, St (t.val + 1) = insert (β t) ((St t).erase (δ t)) :=
    fun t ↦ (hstep t t.isLt).2.2.1
  have hβinj : Function.Injective β := fun a b e ↦ Fin.ext <| by
    have := List.nodup_iff_injective_get.1 hnd
      (a₁ := ⟨a.val, by rw [List.length_map]; exact a.isLt⟩)
      (a₂ := ⟨b.val, by rw [List.length_map]; exact b.isLt⟩) (by simpa using e)
    simpa [Fin.ext_iff] using this
  -- every level that is born ends in some column
  have hdie : ∀ t : Fin n, ∃ s, δ s = β t := fun t ↦ by
    by_contra hno
    push Not at hno
    have keep : ∀ i j, i ≤ j → j ≤ n → β t ∈ St i → β t ∈ St j := by
      intro i j hij
      induction hij with
      | refl => exact fun _ h ↦ h
      | @step j _ ih =>
        intro hj hi
        rw [hnext ⟨j, hj⟩]
        exact mem_insert_of_mem (mem_erase.2 ⟨(hno ⟨j, hj⟩).symm, ih (Nat.le_of_succ_le hj) hi⟩)
    have h₁ : β t ∈ St n := keep (t.val + 1) n t.isLt le_rfl (by
      rw [hnext]; exact mem_insert_self _ _)
    rw [hend, ← h0] at h₁
    exact hβ t (keep 0 t.val (Nat.zero_le _) t.isLt.le h₁)
  let L := univ.image β
  have hL : L.card = n := by rw [card_image_of_injective _ hβinj, card_univ, Fintype.card_fin]
  have hδL : univ.image δ = L := (eq_of_subset_of_card_le
    (image_subset_iff.2 fun t _ ↦ (hdie t).elim fun s e ↦ e ▸ mem_image_of_mem δ (mem_univ s))
    (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin, hL]))).symm
  have hδinj : Function.Injective δ := fun a b e ↦
    (card_image_iff.1 (by rw [hδL, hL, card_univ, Fintype.card_fin]) : Set.InjOn δ _)
      (mem_univ a) (mem_univ b) e
  let e := L.orderIsoOfFin hL
  let rank (f : Fin n → ℚ) (hf : ∀ t, f t ∈ L) (t : Fin n) : Fin n := e.symm ⟨f t, hf t⟩
  have hβL : ∀ t, β t ∈ L := fun t ↦ mem_image_of_mem β (mem_univ t)
  have hδL' : ∀ t, δ t ∈ L := fun t ↦ hδL ▸ mem_image_of_mem δ (mem_univ t)
  let O : Equiv.Perm (Fin n) := Equiv.ofBijective (rank β hβL) (Finite.injective_iff_bijective.1
    fun a b h ↦ hβinj (congrArg Subtype.val (e.symm.injective h)))
  let X : Equiv.Perm (Fin n) := Equiv.ofBijective (rank δ hδL') (Finite.injective_iff_bijective.1
    fun a b h ↦ hδinj (congrArg Subtype.val (e.symm.injective h)))
  have hO : ∀ t, (e (O t) : ℚ) = β t := fun t ↦ by simp [O, rank]
  have hX : ∀ t, (e (X t) : ℚ) = δ t := fun t ↦ by simp [X, rank]
  let G : GridDiagram n := ⟨O, X, fun t h ↦ hβ t (by rw [← hO, h, hX]; exact hδ t), hpos⟩
  -- the levels on a line are those of the active rows
  have hwrap : ∀ t : Fin n, St (finRotate n t).val = St (t.val + 1) := fun t ↦ by
    rw [val_finRotate]
    split_ifs with ht
    · rw [ht, hend, h0]
    · rfl
  have hactive : ∀ t r, r ∈ G.activeRows t ↔ (e r : ℚ) ∈ St t.val := by
    intro t r
    have step : ∀ t, (r ∈ G.activeRows t ↔ (e r : ℚ) ∈ St t.val) →
        (r ∈ G.activeRows (finRotate n t) ↔ (e r : ℚ) ∈ St (finRotate n t).val) := fun t ih ↦ by
      rw [hwrap, hnext, mem_activeRows_finRotate, mem_insert, mem_erase, ← ih]
      have h₁ : r = G.O t ↔ (e r : ℚ) = β t := by
        rw [← hO, Subtype.coe_inj, e.injective.eq_iff]
      have h₂ : r = G.X t ↔ (e r : ℚ) = δ t := by
        rw [← hX, Subtype.coe_inj, e.injective.eq_iff]
      rw [h₁, ne_eq, h₂]
    have base : r ∈ G.activeRows (X.symm r) ↔ (e r : ℚ) ∈ St (X.symm r).val := by
      have e₁ : X (X.symm r) = r := X.apply_symm_apply r
      refine iff_of_true ?_ ?_
      · simpa [G, e₁] using G.X_mem_activeRows (X.symm r)
      · simpa [← hX, e₁] using hδ (X.symm r)
    have upper : ∀ k (hk : k < n), (X.symm r).val ≤ k →
        (r ∈ G.activeRows ⟨k, hk⟩ ↔ (e r : ℚ) ∈ St k) := by
      intro k hk hle
      induction hle with
      | refl => exact base
      | @step k _ ih =>
        have hk' := step ⟨k, by omega⟩ (ih (by omega))
        rwa [show finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ from Fin.ext (by
          rw [val_finRotate, if_neg (by simp only; omega)])] at hk'
    obtain ⟨k, hk⟩ := t
    induction k with
    | zero =>
      have := step ⟨n - 1, by omega⟩ (upper _ _ (by have := (X.symm r).isLt; omega))
      rwa [show finRotate n ⟨n - 1, _⟩ = ⟨0, hk⟩ from Fin.ext (by
        rw [val_finRotate, if_pos (by simp only; omega)])] at this
    | succ k ih =>
      have := step ⟨k, by omega⟩ (ih (by omega))
      rwa [show finRotate n ⟨k, _⟩ = ⟨k + 1, hk⟩ from Fin.ext (by
        rw [val_finRotate, if_neg (by simp only; omega)])] at this
  have hsub : ∀ t ≤ n, St t ⊆ L := by
    intro t
    induction t with
    | zero =>
      intro _ x hx
      rw [h0] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hS x hx)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact mem_image.2 ⟨⟨i, hi⟩, mem_univ _, rfl⟩
    | succ t ih =>
      intro ht x hx
      rw [hnext ⟨t, ht⟩, mem_insert] at hx
      rcases hx with rfl | hx
      · exact hβL _
      · exact ih (Nat.le_of_succ_le ht) (mem_of_mem_erase hx)
  have hmap : ∀ t : Fin n, (G.activeRows t).image (fun r ↦ (e r : ℚ)) = St t.val := fun t ↦
    Finset.ext fun x ↦ ⟨fun hx ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
      exact (hactive t r).1 hr, fun hx ↦ mem_image.2
        ⟨e.symm ⟨x, hsub _ t.isLt.le hx⟩, (hactive t _).2 (by simpa using hx), by simp⟩⟩
  have hinj : Function.Injective fun r ↦ (e r : ℚ) := Subtype.val_injective.comp e.injective
  have hlt : ∀ r s, (e r : ℚ) < e s ↔ r < s := fun r s ↦ Subtype.coe_lt_coe.trans e.lt_iff_lt
  refine ⟨n, G, ?_, ?_⟩
  · rw [numStrands, ← h0, ← hmap ⟨0, hpos⟩, card_image_of_injective _ hinj]
  · refine List.ext_getElem? fun t ↦ ?_
    rcases lt_or_ge t n with ht | ht
    · rw [(hstep t ht).2.2.2, jumps, List.getElem?_ofFn, dif_pos ht]
      refine congrArg some (Prod.ext ?_ ?_)
      · change {r ∈ G.activeRows ⟨t, ht⟩ | r < X ⟨t, ht⟩}.card =
          {z ∈ St t | z < δ ⟨t, ht⟩}.card
        rw [← hX, ← hmap ⟨t, ht⟩, filter_image, card_image_of_injective _ hinj]
        simp only [hlt]
      · change {r ∈ G.activeRows ⟨t, ht⟩ | r ≠ X ⟨t, ht⟩ ∧ r < O ⟨t, ht⟩}.card =
          {z ∈ (St t).erase (δ ⟨t, ht⟩) | z < β ⟨t, ht⟩}.card
        rw [← hX, ← hO, ← hmap ⟨t, ht⟩, ← image_erase hinj, filter_image,
          card_image_of_injective _ hinj, filter_erase]
        refine congrArg card (Finset.ext fun r ↦ ?_)
        simp only [mem_filter, mem_erase, hlt]
        tauto
    · rw [List.getElem?_eq_none (by simpa using ht), List.getElem?_eq_none (by omega)]

/-- Every word of jumps on `b` strands becomes that of a grid diagram once padded. -/
theorem exists_realizes {b : ℕ} (hb : 0 < b) {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, p.1 < b ∧ p.2 < b) :
    ∃ (n : ℕ) (G : GridDiagram n), G.Realizes b (l ++ padJumps b) := by
  let S := (range b).image fun i : ℕ ↦ (i : ℚ)
  have hS : S.card = b := by rw [card_image_of_injective _ Nat.cast_injective, card_range]
  obtain ⟨ps₁, S₁, hrun₁, hnd₁, hfresh⟩ := exists_levelRun l S S (by rwa [hS])
  obtain ⟨B, hB⟩ := Finset.exists_le (insert (b : ℚ) (S₁ ∪ (ps₁.map Prod.snd).toFinset))
  let M := B + 1
  have hbM : (b : ℚ) < M := (hB _ (mem_insert_self _ _)).trans_lt (lt_add_one B)
  obtain ⟨ps₂, hrun₂, hps₂⟩ := exists_levelRun_down M b b le_rfl S₁ (hrun₁.card_eq.trans hS)
    fun x hx ↦ (hB x (mem_insert_of_mem (mem_union_left _ hx))).trans_lt (lt_add_one B)
  obtain ⟨ps₃, hrun₃, hps₃⟩ := exists_levelRun_up M b hbM.le b 0 (zero_add b)
  rw [Ico_self, image_empty, union_empty] at hrun₂
  rw [range_zero, image_empty, empty_union, ← range_eq_Ico, ← List.range_eq_range'] at hrun₃
  rw [← List.range_eq_range'] at hps₃
  have hall := hrun₁.append (hrun₂.append hrun₃)
  have hM : ∀ i : ℕ, M ≤ M + (i : ℚ) := fun i ↦ le_add_of_nonneg_right (Nat.cast_nonneg i)
  have hold : ∀ y ∈ ps₁.map Prod.snd, y < M := fun y hy ↦ (hB y (mem_insert_of_mem
    (mem_union_right _ (List.mem_toFinset.2 hy)))).trans_lt (lt_add_one B)
  have hnd : ((ps₁ ++ (ps₂ ++ ps₃)).map Prod.snd).Nodup := by
    simp only [List.map_append, hps₂, hps₃]
    refine List.nodup_append.2 ⟨hnd₁, List.nodup_append.2 ⟨(List.nodup_reverse.2
      List.nodup_range).map fun i j h ↦ by simpa using h,
      List.nodup_range.map Nat.cast_injective, ?_⟩, ?_⟩
    · simp only [List.mem_map, List.mem_reverse, List.mem_range]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, hj, rfl⟩ e
      have : (j : ℚ) < b := by exact_mod_cast hj
      linarith [hM i]
    · intro y hy z hz e
      subst e
      rcases List.mem_append.1 hz with hz | hz <;>
        simp only [List.mem_map, List.mem_reverse, List.mem_range] at hz <;>
        obtain ⟨i, hi, rfl⟩ := hz
      · exact absurd (hold _ hy) (hM i).not_gt
      · exact hfresh _ hy (mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  have hlen := congrArg List.length hps₃
  obtain ⟨n, G, hG⟩ := exists_realizes_of_levelRun hall hnd
    (by simp at hlen ⊢; omega) fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      simp only [List.map_append, hps₃, List.mem_append]
      exact Or.inr (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), rfl⟩))
  exact ⟨n, G, hG.1.trans hS, hG.2.trans (by rw [padJumps, List.map_append])⟩

end Canon.GridDiagram
