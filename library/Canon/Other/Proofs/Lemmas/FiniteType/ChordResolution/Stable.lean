import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Basic
import Mathlib.Tactic.Abel

/-!
# The resolution of vertices does not depend on its order

Two resolutions at different vertices commute. At one vertex they differ by a four-term sum, which
vanishes after resolving the other vertices: either these resolutions commute with it, or the
travelling end carries a part of the diagram that has no other names on the skeleton, and such a
part passes any end of a chord.
-/

noncomputable section

namespace Canon.FiniteType

namespace ChordResolution

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ}

/-! ### Words -/

/-- Substitution keeps the words that lack the replaced name. -/
theorem flatMap_eq_self {a : ℕ} {l u : List ℕ} (h : a ∉ u) :
    (u.flatMap fun x => if x = a then l else [x]) = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.mem_cons, not_or] at h
    simp [ih h.2, Ne.symm h.1]

/-- Substitution in a component that lacks the replaced name. -/
theorem subst_apply_of_notMem {a : ℕ} {l : List ℕ} {W : Words X} {c : X.Component}
    (h : a ∉ W c) : subst a l W c = W c :=
  flatMap_eq_self h

/-- Substituting for a name that is only in the substituted word. -/
theorem subst_subst {a d : ℕ} {k l : List ℕ} {W : Words X} (hd : ∀ c, d ∉ W c) :
    subst d l (subst a k W) =
      subst a (k.flatMap fun x => if x = d then l else [x]) W := by
  funext c
  simp only [subst, List.flatMap_assoc]
  refine List.flatMap_congr fun x hx => ?_
  by_cases hxa : x = a
  · simp [hxa]
  · simp [hxa, show x ≠ d from fun e => hd c (e ▸ hx)]

/-- The effect of a resolution on the number of uses of a name. -/
theorem occ_subst (W : Words X) (V : Multiset Triple) (a : ℕ) (l : List ℕ) (x : ℕ) :
    occ (subst a l W) V x =
      (if x = a then 0 else wordCount W x) + wordCount W a * l.count x +
        (vertexNames V).count x := by
  rw [occ, wordCount_subst]

/-- A resolution keeps the number of uses of every name but the resolved one. -/
theorem occ_subst_pair {W : Words X} {V : Multiset Triple} {a b c x : ℕ} {l : List ℕ}
    (hW : wordCount W a = 1) (hl : l.Perm [c, b]) (hx : x ≠ a) :
    occ (subst a l W) V x = occ W ((a, b, c) ::ₘ V) x := by
  rw [occ_subst, occ_cons, occ, hW, hl.count_eq, if_neg hx]
  simp only [Triple.names, Multiset.coe_count, List.count_cons, List.count_nil, beq_iff_eq,
    if_neg (Ne.symm hx)]
  omega

/-- A resolution removes the resolved name. -/
theorem occ_subst_self {W : Words X} {V : Multiset Triple} {a : ℕ} {l : List ℕ}
    (hl : a ∉ l) (hV : (vertexNames V).count a = 0) : occ (subst a l W) V a = 0 := by
  simp [occ_subst, List.count_eq_zero.2 hl, hV]

/-- The names of a triple. -/
theorem Triple.mem_names {t : Triple} {x : ℕ} :
    x ∈ t.names ↔ x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  simp [Triple.names]

/-- The names at the vertices of a resolved diagram are names at vertices. -/
theorem Attach.mem_vertexNames {W : Words X} {V V' : Multiset Triple} {t : Triple}
    (h : Attach W V t V') {x : ℕ} (hx : x ∈ t.names ∨ x ∈ vertexNames V') :
    x ∈ vertexNames V := by
  obtain ⟨-, t₀, rfl, hr⟩ := h
  rw [vertexNames_cons, Multiset.mem_add, ← hr.names]
  exact hx

/-- A vertex can be read from any of its edges that ends on the skeleton. -/
theorem exists_attach {W : Words X} {V : Multiset Triple} {x : ℕ} (hx : x ∈ vertexNames V)
    (hW : ∃ c, x ∈ W c) : ∃ t V', t.1 = x ∧ Attach W V t V' := by
  obtain ⟨t₀, ht₀, hxt⟩ := Multiset.mem_bind.1 hx
  obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem ht₀
  rcases Triple.mem_names.1 hxt with rfl | rfl | rfl
  · exact ⟨t₀, U, rfl, hW, t₀, rfl, .inl rfl⟩
  · exact ⟨t₀.rot, U, rfl, hW, t₀, rfl, .inr (.inl rfl)⟩
  · exact ⟨t₀.rot.rot, U, rfl, hW, t₀, rfl, .inr (.inr rfl)⟩

/-- Vertices that can be resolved depend on the words through their sets of names alone. -/
theorem Attach.of_mem {W W' : Words X} {V V' : Multiset Triple} {t : Triple}
    (h : Attach W V t V') (hm : ∀ x, (∃ c, x ∈ W c) → ∃ c, x ∈ W' c) : Attach W' V t V' :=
  ⟨hm _ h.1, h.2⟩

/-- Membership in a word after substitution for a name used once. -/
theorem exists_mem_subst {a : ℕ} {l : List ℕ} {W : Words X} {x : ℕ}
    (ha : ∃ c, a ∈ W c) :
    (∃ c, x ∈ subst a l W c) ↔ (x ≠ a ∧ ∃ c, x ∈ W c) ∨ x ∈ l := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hc
    by_cases hya : y = a
    · exact .inr (by simpa [hya] using hxy)
    · obtain rfl : x = y := by simpa [hya] using hxy
      exact .inl ⟨hya, c, hy⟩
  · rintro (⟨hxa, c, hc⟩ | hx)
    · exact ⟨c, mem_subst_of_ne hc hxa⟩
    · obtain ⟨c, hc⟩ := ha
      exact ⟨c, List.mem_flatMap.2 ⟨a, hc, by simpa using hx⟩⟩

/-! ### The class of a word -/

/-- The class of a word whose letters are named injectively by numbers. -/
theorem wordClass_map {α : Type*} [DecidableEq α] [Fintype α] {f : α → ℕ}
    (hf : Function.Injective f) (w : X.Component → List α) (hw : ∀ a, ∃ c, a ∈ w c) :
    wordClass R n (fun c => (w c).map f) = ChordWord.classOf R n w := by
  have hmem : ∀ a, f a ∈ wordNames (fun c => (w c).map f : Words X) := fun a => by
    obtain ⟨c, hc⟩ := hw a
    exact mem_wordNames (c := c) (List.mem_map_of_mem hc)
  let e : α ≃ {x // x ∈ wordNames (fun c => (w c).map f : Words X)} :=
    Equiv.ofBijective (fun a => ⟨f a, hmem a⟩) ⟨fun a b h => hf (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      simp only [wordNames, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨c, -, a, -, rfl⟩ := hx
      exact ⟨a, rfl⟩⟩
  refine (ChordWord.classOf_congr e fun c => .of_eq ?_).symm
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  simp [List.map_map, Function.comp_def, e, Equiv.ofBijective, List.attach_map_subtype_val]

/-- Renaming the chords does not change the class. -/
theorem wordClass_rename (W : Words X) {f : ℕ → ℕ}
    (hf : Set.InjOn f {x | ∃ c, x ∈ W c}) :
    wordClass R n (fun c => (W c).map f) = wordClass R n W := by
  have hS : ∀ x : {x // x ∈ wordNames W}, ∃ c, (x : ℕ) ∈ W c := fun x => by
    simpa [wordNames] using x.2
  conv_rhs => rw [wordClass]
  rw [← wordClass_map (f := fun x : {x // x ∈ wordNames W} => f x)
    (fun a b h => Subtype.ext (hf (hS a) (hS b) h)) _ fun a => by
      obtain ⟨c, hc⟩ := hS a
      exact ⟨c, List.mem_map.2 ⟨⟨a, hc⟩, List.mem_attach _ _, Subtype.ext rfl⟩⟩]
  congr 1
  funext c
  simp [List.map_map, Function.comp_def]

/-- Sums of a travelling end only read rearrangements of the word with that end. -/
theorem travel_congr {α M : Type*} [DecidableEq α] [AddCommGroup M] (a m : α) (l : List α)
    {g g' : List α → M} (h : ∀ r : List α, r.Perm (m :: l) → g r = g' r) :
    travel a m l g = travel a m l g' := by
  induction l generalizing g g' with
  | nil => rfl
  | cons x l ih =>
    simp only [travel]
    rw [h _ (List.Perm.swap m x l), h _ (List.Perm.refl _),
      ih fun r hr => h (x :: r) ((hr.cons x).trans (List.Perm.swap m x l))]

/-- A travelling end that passes a word collects the whole telescope. -/
theorem sum_travel_subset {α M : Type*} [DecidableEq α] [AddCommGroup M] (m : α)
    {S : Finset α} : ∀ (l : List α) (g : List α → M), (∀ x ∈ l, x ∈ S) →
      ∑ a ∈ S, travel a m l g = g (l ++ [m]) - g (m :: l)
  | [], g, _ => by simp [travel]
  | x :: l, g, h => by
    simp only [travel, Finset.sum_add_distrib, Finset.sum_ite_eq, h x (by simp), if_true,
      sum_travel_subset m l (fun r => g (x :: r)) fun y hy => h y (by simp [hy]),
      List.cons_append]
    abel

/-- The four-term relation on words of numbers. -/
theorem sum_travel_wordClass_eq_zero (W : Words X) {b m : ℕ} (hbm : b ≠ m)
    (hb : wordCount W b = 2) (hm : wordCount W m = 1)
    (hcount : ∀ x, x ≠ m → wordCount W x = 0 ∨ wordCount W x = 2) :
    ∑ c, travel b m (W c) (fun r => wordClass R n (Function.update W c r)) = 0 := by
  let α := {x // x ∈ wordNames W}
  let : BEq α := instBEqOfDecidableEq
  let w : X.Component → List α := fun c => (W c).attach.map fun x => ⟨x.1, mem_wordNames x.2⟩
  have hw : ∀ c, (w c).map Subtype.val = W c := fun c => by
    simp [w, List.map_map, Function.comp_def]
  have hmem : ∀ {x}, 0 < wordCount W x → x ∈ wordNames W := fun h =>
    (wordCount_pos.1 h).elim fun c hc => mem_wordNames hc
  let b' : α := ⟨b, hmem (by omega)⟩
  let m' : α := ⟨m, hmem (by omega)⟩
  have hcnt : ∀ x : α, ∑ c, (w c).count x = wordCount W x.1 := fun x =>
    Finset.sum_congr rfl fun c _ => by
      rw [← hw c, List.count_map_of_injective _ _ Subtype.val_injective]
  have key : ∀ c, travel b m (W c) (fun r => wordClass R n (Function.update W c r)) =
      travel b' m' (w c) fun r => ChordWord.classOf R n (Function.update w c r) := fun c => by
    refine ((congrArg (fun l => travel b m l _) (hw c).symm).trans
      (travel_map Subtype.val_injective b' m' (w c) _)).trans (travel_congr _ _ _ fun r hr => ?_)
    rw [← wordClass_map Subtype.val_injective (Function.update w c r)]
    · congr 1
      funext d
      by_cases hd : d = c
      · subst hd; simp
      · simp [hd, hw d]
    · intro x
      obtain ⟨d, hd⟩ : ∃ d, x ∈ w d := by
        by_contra! hne
        have h0 : wordCount W x.1 = 0 := by
          rw [← hcnt x]; simp [List.count_eq_zero, hne]
        have hx := x.2
        simp only [wordNames, Finset.mem_biUnion, List.mem_toFinset] at hx
        obtain ⟨d, -, hd⟩ := hx
        exact wordCount_eq_zero.1 h0 d hd
      refine ⟨d, ?_⟩
      by_cases hdc : d = c
      · subst hdc; simpa using hr.mem_iff.2 (List.mem_cons_of_mem _ hd)
      · simpa [hdc] using hd
  rw [Finset.sum_congr rfl fun c _ => key c]
  by_cases hcard : Fintype.card α = n
  · refine sum_travel_classOf_eq_zero w b' m' (fun h => hbm (congrArg Subtype.val h)) hcard
      fun x => ?_
    refine (hcnt x).trans ?_
    by_cases hx : x = m'
    · rw [if_pos hx, hx, hm]
    · rw [if_neg hx]
      refine (hcount x.1 fun e => hx (Subtype.ext e)).resolve_left fun h0 => ?_
      have hx := x.2
      simp only [wordNames, Finset.mem_biUnion, List.mem_toFinset] at hx
      obtain ⟨d, -, hd⟩ := hx
      exact wordCount_eq_zero.1 h0 d hd
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [ChordWord.classOf, hcard, false_and, dif_neg, not_false_eq_true]
    induction w c with
    | nil => rfl
    | cons x l ih => simp [travel, ih]

/-- Where a name is used once along the skeleton. -/
theorem exists_split {W : Words X} {a : ℕ} (ha : wordCount W a = 1) :
    ∃ i u s, W i = u ++ a :: s ∧ a ∉ u ∧ a ∉ s ∧ ∀ c, c ≠ i → a ∉ W c := by
  obtain ⟨i, hi⟩ := wordCount_pos.1 (ha.symm ▸ Nat.one_pos)
  obtain ⟨u, s, hus⟩ := List.append_of_mem hi
  have hcount : wordCount W a =
      (W i).count a + ∑ c ∈ Finset.univ.erase i, (W c).count a :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hus, List.count_append, List.count_cons_self, ha] at hcount
  refine ⟨i, u, s, hus, List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega),
    fun c hc => List.count_eq_zero.1 ?_⟩
  have : ∑ c ∈ Finset.univ.erase i, (W c).count a = 0 := by omega
  exact Finset.sum_eq_zero_iff.1 this c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)

/-- Substitution for a name used once changes one component in one place. -/
theorem subst_eq_update {W : Words X} {a : ℕ} {i : X.Component} {u s : List ℕ}
    (h : W i = u ++ a :: s) (hu : a ∉ u) (hs : a ∉ s) (ho : ∀ c, c ≠ i → a ∉ W c) (l : List ℕ) :
    subst a l W = Function.update W i (u ++ l ++ s) := by
  funext c
  by_cases hc : c = i
  · subst hc
    simp [subst, h, flatMap_eq_self hu, flatMap_eq_self hs]
  · rw [Function.update_of_ne hc, subst_apply_of_notMem (ho c hc)]

/-! ### A closed part passes a chord end -/

/-- A part of a diagram that has no other names on the skeleton passes a chord end. -/
theorem eval_block_comm {k : ℕ} (hk : Stable R X n k) (V : Multiset Triple) :
    ∀ (W : Words X) (a b : ℕ) (L : List ℕ), Multiset.card V ≤ k → wordCount W a = 1 →
      IsState (subst a (b :: L) W) V →
      (∀ x, x ∈ L ∨ x ∈ vertexNames V → x ≠ b ∧ ∀ c, x ∉ W c) →
      eval R n (subst a (L ++ [b]) W) V = eval R n (subst a (b :: L) W) V := by
  induction hc : Multiset.card V generalizing V with
  | zero =>
    intro W a b L _ ha hS hdis
    obtain rfl := Multiset.card_eq_zero.1 hc
    obtain ⟨i, u, s, hW, hu, hs, ho⟩ := exists_split ha
    rw [subst_eq_update hW hu hs ho, subst_eq_update hW hu hs ho, eval_zero, eval_zero]
    let T := subst a L W
    have hT : T = Function.update W i (u ++ L ++ s) := subst_eq_update hW hu hs ho L
    have hcount : ∀ x, wordCount (subst a (b :: L) W) x =
        wordCount T x + if x = b then 1 else 0 := fun x => by
      simp only [T, wordCount_subst, ha, one_mul, List.count_cons, beq_iff_eq, eq_comm (a := x)]
      omega
    have hS' : ∀ x, wordCount T x + (if x = b then 1 else 0) = 0 ∨
        wordCount T x + (if x = b then 1 else 0) = 2 := fun x => by
      simpa [occ, vertexNames, hcount] using hS x
    have hbL : b ∉ L := fun h => (hdis b (.inl h)).1 rfl
    have h4 : ∀ x ∈ L.toFinset,
        travel x b L (fun r => wordClass R n (Function.update W i (u ++ r ++ s))) = 0 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨hxb, hxW⟩ := hdis x (.inl hx)
      have hxpos : 0 < wordCount T x := by
        have := List.count_pos_iff.2 hx
        simp only [T, wordCount_subst, ha, one_mul]
        omega
      have hxu : x ∉ u := fun h => hxW i (hW ▸ List.mem_append_left _ h)
      have hxs : x ∉ s := fun h => hxW i (hW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have h := sum_travel_wordClass_eq_zero (R := R) (n := n) T hxb
        (by have := hS' x; rw [if_neg hxb] at this; omega)
        (by have := hS' b; rw [if_pos rfl] at this; omega)
        (fun y hy => by simpa [hy] using hS' y)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun c _ hci => by
        rw [hT, Function.update_of_ne hci]; exact travel_eq_zero (hxW c) _] at h
      simpa [hT, travel_append, travel_eq_zero hxu, travel_eq_zero hxs, List.append_assoc] using h
    have h := sum_travel_subset b L
      (fun r => wordClass R n (Function.update W i (u ++ r ++ s)))
      (S := L.toFinset) fun x hx => List.mem_toFinset.2 hx
    rw [Finset.sum_eq_zero h4] at h
    exact sub_eq_zero.1 h.symm
  | succ m ih =>
    intro W a b L hle ha hS hdis
    have hV : V ≠ 0 := fun e => by simp [e] at hc
    have hS' : IsState (subst a (L ++ [b]) W) V := fun x => by
      have := hS x
      rw [occ_subst] at this ⊢
      rwa [(List.perm_append_singleton b L).count_eq]
    have haW := wordCount_pos.1 (ha.symm ▸ Nat.one_pos)
    have hmem : ∀ x, (∃ c, x ∈ subst a (L ++ [b]) W c) ↔ ∃ c, x ∈ subst a (b :: L) W c :=
      fun x => by simp [exists_mem_subst haW, or_comm]
    by_cases h : ∃ p : Triple × Multiset Triple, Attach (subst a (b :: L) W) V p.1 p.2
    · obtain ⟨⟨⟨d, p, q⟩, V'⟩, hA⟩ := h
      rw [hk.eval_eq_step _ _ _ _ (hc ▸ hle) hS' (hA.of_mem fun x => (hmem x).2),
        hk.eval_eq_step _ _ _ _ (hc ▸ hle) hS hA]
      obtain ⟨hdb, hdW⟩ := hdis d (.inr (hA.mem_vertexNames (.inl (Triple.mem_names.2 (.inl rfl)))))
      have hS2 := hA.isState hS
      have key : ∀ l : List ℕ, l.Perm [q, p] →
          eval R n (subst d l (subst a (L ++ [b]) W)) V' =
            eval R n (subst d l (subst a (b :: L) W)) V' := by
        intro l hl
        have e₁ : subst d l (subst a (b :: L) W) =
            subst a (b :: L.flatMap fun x => if x = d then l else [x]) W := by
          rw [subst_subst hdW]; simp [Ne.symm hdb]
        have e₂ : subst d l (subst a (L ++ [b]) W) =
            subst a ((L.flatMap fun x => if x = d then l else [x]) ++ [b]) W := by
          rw [subst_subst hdW]; simp [Ne.symm hdb]
        rw [e₁, e₂]
        refine ih V' (by have hcd := hA.card; dsimp only at hcd; omega) W a b _ (by omega) ha
          (e₁ ▸ hS2.subst_pair hA.1 hl) fun x hx => ?_
        rcases hx with hx | hx
        · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
          by_cases hyd : y = d
          · refine hdis x (.inr (hA.mem_vertexNames (.inl (Triple.mem_names.2 (.inr ?_)))))
            rw [if_pos hyd, hl.mem_iff] at hxy
            simp at hxy
            tauto
          · obtain rfl : x = y := by simpa [hyd] using hxy
            exact hdis x (.inl hy)
        · exact hdis x (.inr (hA.mem_vertexNames (.inr hx)))
      simp only [step]
      rw [key _ (List.Perm.refl _), key _ (List.Perm.swap q p [])]
    · rw [eval_of_not_attach hV h,
        eval_of_not_attach hV fun ⟨p, hp⟩ => h ⟨p, hp.of_mem fun x => (hmem x).1⟩]

/-! ### The four-term relation among resolutions -/

/-- In a word, substitute for `a`, and put the chord `b` at the end `a'`. -/
def fourWord (W : Words X) (a a' b : ℕ) (l : List ℕ) : Words X :=
  subst a l (subst a' [b] W)

/-- The travelling sum of one word is the difference of its two substitutions, at each of the two
ends of the fixed chord. -/
theorem travel_map_pair {a a' b m : ℕ} (haa : a ≠ a') (g : List ℕ → FramedChordSpace R X n)
    (l : List ℕ) (hb : b ∉ l) (ha : l.count a ≤ 1) (ha' : l.count a' ≤ 1) :
    travel b m (l.map fun x => if x = a ∨ x = a' then b else x) g =
      (if a ∈ l then
        g (l.flatMap fun x => if x = a then [b, m] else if x = a' then [b] else [x]) -
          g (l.flatMap fun x => if x = a then [m, b] else if x = a' then [b] else [x]) else 0) +
      (if a' ∈ l then
        g (l.flatMap fun x => if x = a' then [b, m] else if x = a then [b] else [x]) -
          g (l.flatMap fun x => if x = a' then [m, b] else if x = a then [b] else [x]) else 0) := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih =>
    rw [List.mem_cons, not_or] at hb
    rw [List.count_cons] at ha ha'
    rw [List.map_cons, travel, ih _ hb.2 (by omega) (by omega)]
    by_cases hxa : x = a
    · subst hxa
      rw [beq_self_eq_true, if_pos rfl] at ha
      have hnot : x ∉ l := List.count_eq_zero.1 (by omega)
      have e : ∀ k : List ℕ, (l.flatMap fun y => if y = x then k else if y = a' then [b] else [y])
          = l.map fun y => if y = x ∨ y = a' then b else y := fun k => by
        rw [List.map_eq_flatMap]
        refine List.flatMap_congr fun y hy => ?_
        have : y ≠ x := fun e => hnot (e ▸ hy)
        by_cases hy' : y = a' <;> simp [this, hy', Ne.symm haa]
      simp [haa, Ne.symm haa, hnot, e, List.cons_append]
    · by_cases hxa' : x = a'
      · subst hxa'
        rw [beq_self_eq_true, if_pos rfl] at ha'
        have hnot : x ∉ l := List.count_eq_zero.1 (by omega)
        have e : ∀ k : List ℕ, (l.flatMap fun y => if y = x then k else if y = a then [b] else [y])
            = l.map fun y => if y = a ∨ y = x then b else y := fun k => by
          rw [List.map_eq_flatMap]
          refine List.flatMap_congr fun y hy => ?_
          have : y ≠ x := fun e => hnot (e ▸ hy)
          by_cases hy' : y = a <;> simp [this, hy', haa]
        simp [haa, Ne.symm haa, hnot, e, List.cons_append]
        abel
      · simp [hxa, hxa', Ne.symm hxa, Ne.symm hxa', Ne.symm hb.1]

variable (R n) in
/-- The two terms of the four-term sum at the end `a` of the fixed chord. -/
def fourDiff (W : Words X) (V : Multiset Triple) (a a' b m : ℕ) : FramedChordSpace R X n :=
  eval R n (fourWord W a a' b [b, m]) V - eval R n (fourWord W a a' b [m, b]) V

/-- The data for a four-term sum: the ends `a`, `a'` of the fixed chord, its new name `b` and the
name `m` of the moving edge, which is used once. -/
structure IsFourTerm (W : Words X) (V : Multiset Triple) (a a' b m : ℕ) : Prop where
  ne : a ≠ a'
  word_left : wordCount W a = 1
  word_right : wordCount W a' = 1
  vertex_left : a ∉ vertexNames V
  vertex_right : a' ∉ vertexNames V
  fresh : occ W V b = 0
  moving : occ W V m = 1
  moving_ne : m ≠ a ∧ m ≠ a'
  other : ∀ x, x ≠ a → x ≠ a' → x ≠ m → occ W V x = 0 ∨ occ W V x = 2

namespace IsFourTerm

variable {W : Words X} {V : Multiset Triple} {a a' b m : ℕ}

/-- The data of a four-term sum are symmetric in the two ends of the fixed chord. -/
theorem symm (h : IsFourTerm W V a a' b m) : IsFourTerm W V a' a b m :=
  ⟨h.ne.symm, h.word_right, h.word_left, h.vertex_right, h.vertex_left, h.fresh, h.moving,
    h.moving_ne.symm, fun x hx hx' => h.other x hx' hx⟩

/-- The new name differs from the three old ones. -/
theorem fresh_ne (h : IsFourTerm W V a a' b m) : b ≠ a ∧ b ≠ a' ∧ b ≠ m := by
  have := h.fresh
  simp only [occ] at this
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := h.word_left; omega
  · have := h.word_right; omega
  · have := h.moving; simp only [occ] at this; omega

/-- The new name is not in use. -/
theorem notMem (h : IsFourTerm W V a a' b m) : b ∉ vertexNames V ∧ ∀ c, b ∉ W c := by
  have := h.fresh
  simp only [occ] at this
  exact ⟨Multiset.count_eq_zero.1 (by omega), wordCount_eq_zero.1 (by omega)⟩

/-- Both ends of the fixed chord lie on the skeleton. -/
theorem mem_word (h : IsFourTerm W V a a' b m) : (∃ c, a ∈ W c) ∧ ∃ c, a' ∈ W c :=
  ⟨wordCount_pos.1 (by rw [h.word_left]; exact Nat.one_pos),
    wordCount_pos.1 (by rw [h.word_right]; exact Nat.one_pos)⟩

/-- Each term of the four-term sum is a state. -/
theorem isState (h : IsFourTerm W V a a' b m) {l : List ℕ} (hl : l.Perm [b, m]) :
    IsState (fourWord W a a' b l) V := fun x => by
  obtain ⟨hba, hba', hbm⟩ := h.fresh_ne
  have hin : wordCount (subst a' [b] W) a = 1 := by
    simp [wordCount_subst, h.ne, h.word_left, hba]
  rw [fourWord, occ_subst, hin, one_mul, hl.count_eq, wordCount_subst, h.word_right, one_mul]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hxa : x = a
  · subst hxa
    simp [hba, h.moving_ne.1, h.vertex_left]
  · by_cases hxa' : x = a'
    · subst hxa'
      simp [hxa, hba', h.moving_ne.2, h.vertex_right]
    · simp only [hxa, hxa', if_false]
      by_cases hxm : x = m
      · subst hxm
        have := h.moving
        simp only [occ] at this
        rw [if_neg hbm, if_pos rfl]
        omega
      · by_cases hxb : x = b
        · subst hxb
          have := h.fresh
          simp only [occ] at this
          rw [if_pos rfl, if_neg (Ne.symm hxm)]
          omega
        · have := h.other x hxa hxa' hxm
          simp only [occ] at this
          rw [if_neg (Ne.symm hxb), if_neg (Ne.symm hxm)]
          omega

/-- The names along the skeleton in a term of the four-term sum. -/
theorem exists_mem_fourWord (h : IsFourTerm W V a a' b m) {l : List ℕ} (hl : l.Perm [b, m])
    {x : ℕ} : (∃ c, x ∈ fourWord W a a' b l c) ↔
      (x ≠ a ∧ x ≠ a' ∧ ∃ c, x ∈ W c) ∨ x = b ∨ x = m := by
  obtain ⟨hwa, hwa'⟩ := h.mem_word
  have hin : ∃ c, a ∈ subst a' [b] W c := (exists_mem_subst hwa').2 (.inl ⟨h.ne, hwa⟩)
  rw [fourWord, exists_mem_subst hin, exists_mem_subst hwa', hl.mem_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have := h.fresh_ne
  constructor
  · rintro (⟨hxa, ⟨hxa', hx⟩ | rfl⟩ | rfl | rfl) <;> simp [*]
  · rintro (⟨hxa, hxa', hx⟩ | rfl | rfl) <;> simp [*]

end IsFourTerm

/-- A base case: the four-term relation of chord diagrams. -/
theorem fourDiff_add_fourDiff_zero {W : Words X} {a a' b m : ℕ}
    (h : IsFourTerm W 0 a a' b m) :
    fourDiff R n W 0 a a' b m + fourDiff R n W 0 a' a b m = 0 := by
  obtain ⟨hba, hba', hbm⟩ := h.fresh_ne
  let T : Words X := fun c => (W c).map fun x => if x = a ∨ x = a' then b else x
  have hT : T = fourWord W a a' b [b] := by
    funext c
    simp only [T, fourWord, subst, List.map_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun x _ => ?_
    by_cases hx : x = a' <;> by_cases hx' : x = a <;> simp [hx, hx', hba, h.ne]
  have hin : wordCount (subst a' [b] W) a = 1 := by
    simp [wordCount_subst, h.ne, h.word_left, hba]
  have hcT : ∀ x, wordCount T x + (if x = m then 1 else 0) =
      wordCount (fourWord W a a' b [b, m]) x := fun x => by
    simp only [hT, fourWord, wordCount_subst a [b], wordCount_subst a [b, m], hin, one_mul,
      List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := x)]
    omega
  have hS : ∀ x, wordCount T x + (if x = m then 1 else 0) = 0 ∨
      wordCount T x + (if x = m then 1 else 0) = 2 := fun x => by
    simpa [hcT, occ, vertexNames] using h.isState (List.Perm.refl [b, m]) x
  have hbpos : 0 < wordCount T b :=
    wordCount_pos.2 (hT ▸ (exists_mem_subst (by
      exact wordCount_pos.1 (hin.symm ▸ Nat.one_pos))).2 (.inr (by simp)))
  have hm0 : 0 < wordCount T m := by
    refine wordCount_pos.2 ?_
    obtain ⟨c, hc⟩ := wordCount_pos.1 (show 0 < wordCount W m by
      have := h.moving; simp [occ, vertexNames] at this; omega)
    exact ⟨c, List.mem_map.2 ⟨m, hc, by simp [h.moving_ne]⟩⟩
  have h4 := sum_travel_wordClass_eq_zero (R := R) (n := n) T hbm
    (by have := hS b; rw [if_neg hbm] at this; omega)
    (by have := hS m; rw [if_pos rfl] at this; omega)
    (fun x hx => by simpa [hx] using hS x)
  obtain ⟨i, u, s, hWi, hiu, his, hoi⟩ := exists_split h.word_left
  obtain ⟨j, u', s', hWj, hju, hjs, hoj⟩ := exists_split h.word_right
  have hle : ∀ (x : ℕ) (c : X.Component), wordCount W x = 1 → (W c).count x ≤ 1 := fun x c hx =>
    hx ▸ Finset.single_le_sum (f := fun d => (W d).count x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have upd : ∀ (x y : ℕ) (c : X.Component) (l : List ℕ), x ≠ y → b ≠ x →
      (∀ d, d ≠ c → x ∉ W d) →
      Function.update (fun d => (W d).map fun z => if z = x ∨ z = y then b else z) c
        ((W c).flatMap fun z => if z = x then l else if z = y then [b] else [z]) =
          fourWord W x y b l := fun x y c l hxy hbx ho => by
    funext d
    have e : fourWord W x y b l d =
        (W d).flatMap fun z => if z = x then l else if z = y then [b] else [z] := by
      simp only [fourWord, subst, List.flatMap_assoc]
      refine List.flatMap_congr fun z _ => ?_
      by_cases hz : z = y <;> by_cases hz' : z = x <;> simp [hz, hz', hxy.symm, hxy, hbx]
    by_cases hd : d = c
    · subst hd; rw [Function.update_self, e]
    · rw [Function.update_of_ne hd, e, List.map_eq_flatMap]
      refine List.flatMap_congr fun z hz => ?_
      have : z ≠ x := fun hzx => ho d hd (hzx ▸ hz)
      by_cases hz' : z = y <;> simp [this, hz', Ne.symm hxy]
  rw [Finset.sum_congr rfl fun c _ => travel_map_pair h.ne _ (W c) (h.notMem.2 c)
    (hle a c h.word_left) (hle a' c h.word_right), Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun c _ hc => if_neg (hoi c hc),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun c _ hc => if_neg (hoj c hc),
    if_pos (by rw [hWi]; simp), if_pos (by rw [hWj]; simp)] at h4
  rw [upd a a' i _ h.ne hba hoi, upd a a' i _ h.ne hba hoi] at h4
  have hT' : T = fun d => (W d).map fun z => if z = a' ∨ z = a then b else z := by
    funext c; simp [T, or_comm]
  rw [hT', upd a' a j _ h.ne.symm hba' hoj, upd a' a j _ h.ne.symm hba' hoj] at h4
  exact h4

namespace IsFourTerm

variable {W : Words X} {V V' : Multiset Triple} {a a' b m d p q : ℕ}

/-- The resolved name is none of those of the four-term sum, and the data pass to the resolved
diagrams. -/
theorem resolve (h : IsFourTerm W V a a' b m) (hA : Attach W V (d, p, q) V') (hdm : d ≠ m)
    {l : List ℕ} (hl : l.Perm [q, p]) :
    (d ≠ a ∧ d ≠ a' ∧ d ≠ b ∧ a ∉ l ∧ a' ∉ l) ∧ IsFourTerm (subst d l W) V' a a' b m := by
  have hmem : ∀ x, x ∈ ([d, q, p] : List ℕ) → x ∈ vertexNames V := fun x hx =>
    hA.mem_vertexNames (.inl (Triple.mem_names.2 (by simp at hx; tauto)))
  have hda : d ≠ a := fun e => h.vertex_left (e ▸ hmem d (by simp))
  have hda' : d ≠ a' := fun e => h.vertex_right (e ▸ hmem d (by simp))
  have hdb : d ≠ b := fun e => h.notMem.1 (e ▸ hmem d (by simp))
  have hal : a ∉ l := fun e => h.vertex_left (hmem a (List.mem_cons_of_mem _ (hl.mem_iff.1 e)))
  have hal' : a' ∉ l := fun e => h.vertex_right (hmem a' (List.mem_cons_of_mem _ (hl.mem_iff.1 e)))
  have hdV : 0 < (vertexNames V).count d := Multiset.count_pos.2 (hmem d (by simp))
  have hdW : 0 < wordCount W d := wordCount_pos.2 hA.1
  have hocc : ∀ x, occ W ((d, p, q) ::ₘ V') x = occ W V x := fun x => by
    obtain ⟨-, t₀, hV', hr⟩ := hA
    rw [hV', occ_cons, occ_cons, hr.names]
  have hd0 : wordCount W d = 1 ∧ (vertexNames V').count d = 0 ∧ p ≠ d ∧ q ≠ d := by
    have e := hocc d
    rcases h.other d hda hda' hdm with h2 | h2
    · exfalso; simp only [occ] at h2; omega
    rw [h2, occ_cons] at e
    simp only [occ, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil,
      beq_iff_eq, if_true] at e h2
    refine ⟨by omega, by omega, fun hp => ?_, fun hq => ?_⟩
    · rw [if_pos hp] at e; omega
    · rw [if_pos hq] at e; omega
  have ho : ∀ x, x ≠ d → occ (subst d l W) V' x = occ W V x := fun x hx => by
    rw [occ_subst_pair hd0.1 hl hx, hocc]
  have hdl : d ∉ l := fun e => by
    have := hl.mem_iff.1 e; simp [Ne.symm hd0.2.2.1, Ne.symm hd0.2.2.2] at this
  refine ⟨⟨hda, hda', hdb, hal, hal'⟩, h.ne, ?_, ?_,
    fun e => h.vertex_left (hA.mem_vertexNames (.inr e)),
    fun e => h.vertex_right (hA.mem_vertexNames (.inr e)), ?_, ?_, h.moving_ne,
    fun x hxa hxa' hxm => ?_⟩
  · simp [wordCount_subst, Ne.symm hda, h.word_left, List.count_eq_zero.2 hal]
  · simp [wordCount_subst, Ne.symm hda', h.word_right, List.count_eq_zero.2 hal']
  · rw [ho b (Ne.symm hdb), h.fresh]
  · rw [ho m (Ne.symm hdm), h.moving]
  · by_cases hxd : x = d
    · subst hxd; exact .inl (occ_subst_self hdl hd0.2.1)
    · rw [ho x hxd]; exact h.other x hxa hxa' hxm

/-- Resolving another vertex commutes with forming the four-term sum. -/
theorem fourDiff_eq {k : ℕ} (hk : Stable R X n k) (hle : Multiset.card V ≤ k)
    (h : IsFourTerm W V a a' b m) (hA : Attach W V (d, p, q) V') (hdm : d ≠ m) :
    fourDiff R n W V a a' b m = fourDiff R n (subst d [q, p] W) V' a a' b m -
      fourDiff R n (subst d [p, q] W) V' a a' b m := by
  obtain ⟨⟨hda, hda', hdb, -, -⟩, -⟩ := h.resolve hA hdm (List.Perm.refl [q, p])
  have key : ∀ k', k'.Perm [b, m] → eval R n (fourWord W a a' b k') V =
      eval R n (fourWord (subst d [q, p] W) a a' b k') V' -
        eval R n (fourWord (subst d [p, q] W) a a' b k') V' := by
    intro k' hk'
    have hc : ∀ l : List ℕ, l.Perm [q, p] →
        subst d l (fourWord W a a' b k') = fourWord (subst d l W) a a' b k' := fun l hl => by
      obtain ⟨⟨-, -, -, hal, hal'⟩, -⟩ := h.resolve hA hdm hl
      rw [fourWord, fourWord, subst_comm hda (by rw [hk'.mem_iff]; simp [hdb, hdm]) hal,
        subst_comm hda' (by simp [hdb]) hal']
    rw [hk.eval_eq_step _ _ _ _ hle (h.isState hk')
      ⟨(h.exists_mem_fourWord hk').2 (.inl ⟨hda, hda', hA.1⟩), hA.2⟩, step,
      ← hc _ (List.Perm.refl _), ← hc _ (List.Perm.swap q p [])]
  simp only [fourDiff, key _ (List.Perm.refl _), key _ (List.Perm.swap b m [])]
  abel

/-- If the moving edge alone joins the vertices to the skeleton, the sum vanishes at each end. -/
theorem fourDiff_eq_zero {k : ℕ} (hk : Stable R X n k) (hle : Multiset.card V ≤ k)
    (h : IsFourTerm W V a a' b m) (hV : V ≠ 0)
    (hd : ∀ x, x ∈ vertexNames V → (∃ c, x ∈ W c) → x = m) :
    fourDiff R n W V a a' b m = 0 := by
  obtain ⟨hba, hba', hbm⟩ := h.fresh_ne
  have hperm : [m, b].Perm [b, m] := List.Perm.swap b m []
  have hm := h.moving
  simp only [occ] at hm
  have hnone : ∀ x, x ∈ vertexNames V → ∀ l : List ℕ, l.Perm [b, m] →
      (∃ c, x ∈ fourWord W a a' b l c) → x = m := by
    intro x hx l hl hxw
    rcases (h.exists_mem_fourWord hl).1 hxw with ⟨-, -, hxW⟩ | rfl | rfl
    · exact hd x hx hxW
    · exact absurd hx h.notMem.1
    · rfl
  by_cases hmV : m ∈ vertexNames V
  · have hmW : ∀ c, m ∉ W c :=
      wordCount_eq_zero.1 (by have := Multiset.count_pos.2 hmV; omega)
    obtain ⟨t₀, ht₀, hxt⟩ := Multiset.mem_bind.1 hmV
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem ht₀
    obtain ⟨p, q, hr⟩ : ∃ p q, t₀.IsRotation (m, p, q) := by
      rcases Triple.mem_names.1 hxt with rfl | rfl | rfl
      · exact ⟨_, _, .inl rfl⟩
      · exact ⟨_, _, .inr (.inl rfl)⟩
      · exact ⟨_, _, .inr (.inr rfl)⟩
    have hA : ∀ l : List ℕ, l.Perm [b, m] →
        Attach (fourWord W a a' b l) (t₀ ::ₘ U) (m, p, q) U := fun l hl =>
      ⟨(h.exists_mem_fourWord hl).2 (.inr (.inr rfl)), t₀, rfl, hr⟩
    have hin : ∀ c, m ∉ subst a' [b] W c := fun c hc => by
      rcases (exists_mem_subst h.mem_word.2).1 ⟨c, hc⟩ with ⟨-, c', hc'⟩ | hc'
      · exact hmW c' hc'
      · exact hbm (List.mem_singleton.1 hc').symm
    have ha1 : wordCount (subst a' [b] W) a = 1 := by
      simp [wordCount_subst, h.ne, h.word_left, hba]
    have block : ∀ L : List ℕ, L.Perm [q, p] →
        eval R n (subst a (L ++ [b]) (subst a' [b] W)) U =
          eval R n (subst a (b :: L) (subst a' [b] W)) U := by
      intro L hL
      refine eval_block_comm hk U _ a b L
        (by have := Multiset.card_cons t₀ U; omega) ha1 ?_ fun x hx => ?_
      · have := ((hA _ (List.Perm.refl _)).isState (h.isState (List.Perm.refl _))).subst_pair
          (hA _ (List.Perm.refl _)).1 hL
        rwa [fourWord, subst_subst hin, show ([b, m].flatMap fun x => if x = m then L else [x]) =
          b :: L by simp [hbm]] at this
      · have hxV : x ∈ vertexNames (t₀ ::ₘ U) := by
          rw [vertexNames_cons, Multiset.mem_add, ← hr.names]
          rcases hx with hx | hx
          · exact .inl (Triple.mem_names.2 (by have := hL.mem_iff.1 hx; simp at this; tauto))
          · exact .inr hx
        refine ⟨fun e => h.notMem.1 (e ▸ hxV), fun c hc => ?_⟩
        rcases (exists_mem_subst h.mem_word.2).1 ⟨c, hc⟩ with ⟨-, c', hc'⟩ | hc'
        · exact hmW c' (hd x hxV ⟨c', hc'⟩ ▸ hc')
        · exact h.notMem.1 (List.mem_singleton.1 hc' ▸ hxV)
    have e : ∀ l : List ℕ, l.Perm [b, m] → ∀ L : List ℕ,
        subst m L (fourWord W a a' b l) =
          subst a (l.flatMap fun x => if x = m then L else [x]) (subst a' [b] W) := fun l _ L =>
      subst_subst hin
    rw [fourDiff, hk.eval_eq_step _ _ _ _ hle (h.isState (List.Perm.refl _))
      (hA _ (List.Perm.refl _)), hk.eval_eq_step _ _ _ _ hle (h.isState hperm) (hA _ hperm), step,
      step, e _ (List.Perm.refl _), e _ (List.Perm.refl _), e _ hperm, e _ hperm]
    simp only [List.flatMap_cons, List.flatMap_nil, if_true, if_neg hbm, List.append_nil,
      List.singleton_append]
    rw [block _ (List.Perm.refl _), block _ (List.Perm.swap q p []), sub_self]
  · have e : ∀ l : List ℕ, l.Perm [b, m] → eval R n (fourWord W a a' b l) V = 0 := fun l hl =>
      eval_of_not_attach hV fun ⟨⟨t, V'⟩, hA⟩ => by
        have ht := hA.mem_vertexNames (.inl (Triple.mem_names.2 (.inl rfl)))
        exact hmV (hnone _ ht l hl hA.1 ▸ ht)
    rw [fourDiff, e _ (List.Perm.refl _), e _ hperm, sub_self]

end IsFourTerm

/-- The four-term relation after all other resolutions. -/
theorem fourDiff_add_fourDiff {k : ℕ} (hk : Stable R X n k) (V : Multiset Triple) :
    ∀ (W : Words X) (a a' b m : ℕ), Multiset.card V ≤ k → IsFourTerm W V a a' b m →
      fourDiff R n W V a a' b m + fourDiff R n W V a' a b m = 0 := by
  induction hc : Multiset.card V using Nat.strong_induction_on generalizing V with
  | _ j ih =>
    intro W a a' b m hle h
    subst hc
    rcases eq_or_ne V 0 with rfl | hV
    · exact fourDiff_add_fourDiff_zero h
    by_cases hd : ∃ d, d ≠ m ∧ d ∈ vertexNames V ∧ ∃ c, d ∈ W c
    · obtain ⟨d, hdm, hdV, hdW⟩ := hd
      obtain ⟨⟨d, p, q⟩, V', rfl, hA⟩ := exists_attach hdV hdW
      have hlt : Multiset.card V' < Multiset.card V := by have := hA.card; omega
      have h₁ := ih _ hlt V' rfl _ a a' b m (by omega) (h.resolve hA hdm (List.Perm.refl [q, p])).2
      have h₂ := ih _ hlt V' rfl _ a a' b m (by omega) (h.resolve hA hdm (List.Perm.swap q p [])).2
      rw [h.fourDiff_eq hk hle hA hdm, h.symm.fourDiff_eq hk hle hA hdm,
        sub_add_sub_comm, h₁, h₂, sub_zero]
    · push Not at hd
      have hd' : ∀ x, x ∈ vertexNames V → (∃ c, x ∈ W c) → x = m := fun x hx ⟨c, hc⟩ => by
        by_contra hxm
        exact hd x hxm hx c hc
      rw [h.fourDiff_eq_zero hk hle hV hd', h.symm.fourDiff_eq_zero hk hle hV hd', add_zero]

/-! ### Independence of the order and of the names -/

/-- A fresh name. -/
theorem exists_fresh (W : Words X) (V : Multiset Triple) : ∃ b, occ W V b = 0 := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (wordNames W ∪ (vertexNames V).toFinset)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset] at hb
  refine ⟨b, ?_⟩
  rw [occ, Multiset.count_eq_zero.2 hb.2, wordCount_eq_zero.2 fun c hc => hb.1 (mem_wordNames hc)]

/-- A triple with renamed entries has the renamed names. -/
theorem vertexNames_map (f : ℕ → ℕ) (V : Multiset Triple) :
    vertexNames (V.map (Triple.map f)) = (vertexNames V).map f := by
  simp [vertexNames, Multiset.bind_map, Multiset.map_bind, Triple.names, Triple.map]

/-- Renaming that fixes all names at vertices fixes the vertices. -/
theorem map_eq_self {f : ℕ → ℕ} {V : Multiset Triple} (h : ∀ x ∈ vertexNames V, f x = x) :
    V.map (Triple.map f) = V := by
  refine (Multiset.map_congr rfl fun t ht => ?_).trans V.map_id
  have hm : ∀ x, x ∈ t.names → f x = x := fun x hx => h x (Multiset.mem_bind.2 ⟨t, ht, hx⟩)
  simp [Triple.map, hm t.1 (Triple.mem_names.2 (.inl rfl)),
    hm t.2.1 (Triple.mem_names.2 (.inr (.inl rfl))),
    hm t.2.2 (Triple.mem_names.2 (.inr (.inr rfl)))]

/-- Two neighbouring edges of one vertex give the same resolution. -/
theorem step_rot {k : ℕ} (hk : Stable R X n k) {W : Words X} {V : Multiset Triple} {t : Triple}
    (hle : Multiset.card V ≤ k) (hS : IsState W (t ::ₘ V)) (ha : ∃ i, t.1 ∈ W i)
    (hb : ∃ i, t.2.1 ∈ W i) : step R n W t V = step R n W t.rot V := by
  obtain ⟨a, a', c⟩ := t
  obtain ⟨hWa, hne, hca, hVa⟩ := hS.attached ha
  obtain ⟨hWa', hca', hne', hVa'⟩ := (hS.cons_rotate (.inr (.inl rfl))).attached hb
  dsimp only [Triple.rot] at hWa hne hca hVa hWa' hca' hne' hVa' ⊢
  obtain ⟨b, hb0⟩ := exists_fresh W ((a, a', c) ::ₘ V)
  rw [occ_cons] at hb0
  have hocc : ∀ x, occ W V x + ([a, a', c] : List ℕ).count x = occ W ((a, a', c) ::ₘ V) x :=
    fun x => by rw [occ_cons]; simp [Triple.names]
  have h : IsFourTerm W V a a' b c := by
    refine ⟨hne.symm, hWa, hWa', Multiset.count_eq_zero.1 hVa, Multiset.count_eq_zero.1 hVa',
      by omega, ?_, ⟨hca, hca'⟩, fun x hx hx' hxc => ?_⟩
    · have := hocc c
      simp only [List.count_cons, List.count_nil, beq_iff_eq, if_neg (Ne.symm hca),
        if_neg (Ne.symm hca'), if_true] at this
      rcases hS c with e | e <;> omega
    · have := hocc x
      simp only [List.count_cons, List.count_nil, beq_iff_eq, if_neg (Ne.symm hx),
        if_neg (Ne.symm hx'), if_neg (Ne.symm hxc)] at this
      simpa [← this] using hS x
  obtain ⟨hba, hba', hbc⟩ := h.fresh_ne
  have ren : ∀ (x y : ℕ), IsFourTerm W V x y b c → ∀ l : List ℕ, l.Perm [y, c] →
      IsState (subst x l W) V →
      eval R n (subst x l W) V =
        eval R n (fourWord W x y b (l.map fun z => if z = y then b else z)) V := by
    intro x y hxy l hl hSt
    obtain ⟨hbx, hby, -⟩ := hxy.fresh_ne
    have hnone : occ (subst x l W) V b = 0 := by
      have := hxy.fresh
      simp only [occ] at this
      rw [occ_subst, hxy.word_left, hl.count_eq, if_neg hbx]
      simp [Ne.symm hby, hxy.fresh_ne.2.2.symm]
      exact ⟨by omega, Multiset.count_eq_zero.1 (by omega)⟩
    rw [← hk.eval_rename _ _ (fun z => if z = y then b else z) hle hSt fun u hu v hv e => ?_]
    · rw [map_eq_self fun z hz => if_neg (by rintro rfl; exact hxy.vertex_right hz)]
      congr 1
      funext d
      simp only [fourWord, subst, List.map_flatMap, List.flatMap_assoc]
      refine List.flatMap_congr fun z _ => ?_
      by_cases hz : z = y
      · subst hz; simp [hxy.ne.symm, hbx]
      · by_cases hzx : z = x
        · subst hzx; simp [hz]
        · simp [hz, hzx]
    · by_cases hu' : u = y <;> by_cases hv' : v = y <;> simp [hu', hv'] at e ⊢
      · exact (hv (e ▸ hnone)).elim
      · exact (hu (e ▸ hnone)).elim
      · exact e
  have hS₁ := fun l hl => hS.subst_pair ha (l := l) hl
  have hS₂ := fun l hl => (hS.cons_rotate (.inr (.inl rfl))).subst_pair hb (l := l) hl
  have key := fourDiff_add_fourDiff hk V W a a' b c hle h
  have e₁ : step R n W (a, a', c) V = -fourDiff R n W V a a' b c := by
    rw [step, fourDiff, ren a a' h [c, a'] (List.Perm.swap a' c []) (hS₁ _ (List.Perm.refl _)),
      ren a a' h [a', c] (List.Perm.refl _) (hS₁ _ (List.Perm.swap c a' []))]
    simp [hca', neg_sub]
  have e₂ : step R n W (a', c, a) V = fourDiff R n W V a' a b c := by
    rw [step, fourDiff, ren a' a h.symm [a, c] (List.Perm.refl _) (hS₂ _ (List.Perm.refl _)),
      ren a' a h.symm [c, a] (List.Perm.swap a c []) (hS₂ _ (List.Perm.swap a c []))]
    simp [hca]
  rw [e₁, e₂, neg_eq_iff_add_eq_zero, key]

/-- The resolutions at any two vertices agree. -/
theorem step_eq_step {k : ℕ} (hk : Stable R X n k) {W : Words X} {V V₁ V₂ : Multiset Triple}
    {t₁ t₂ : Triple} (hle : Multiset.card V ≤ k + 1) (hS : IsState W V)
    (h₁ : Attach W V t₁ V₁) (h₂ : Attach W V t₂ V₂) :
    step R n W t₁ V₁ = step R n W t₂ V₂ := by
  have hc₁ := h₁.card
  have hS₁ := h₁.isState hS
  have hS₂ := h₂.isState hS
  obtain ⟨hw₁, u₁, rfl, hr₁⟩ := h₁
  obtain ⟨hw₂, u₂, he, hr₂⟩ := h₂
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · obtain rfl := (Multiset.cons_inj_right _).1 he
    rcases hr₁.symm.trans hr₂ with rfl | rfl | rfl
    · rfl
    · exact step_rot hk (by omega) hS₁ hw₁ hw₂
    · exact (step_rot hk (by omega) hS₂ hw₂ hw₁).symm
  · obtain ⟨U, rfl, rfl⟩ : ∃ U, V₁ = u₂ ::ₘ U ∧ V₂ = u₁ ::ₘ U := by
      rcases Multiset.cons_eq_cons.1 he with ⟨e, -⟩ | ⟨-, U, e₁, e₂⟩
      · exact absurd e hne
      · exact ⟨U, e₁, e₂⟩
    obtain ⟨a₁, p₁, q₁⟩ := t₁
    obtain ⟨a₂, p₂, q₂⟩ := t₂
    obtain ⟨hW₁, hp₁, hq₁, hV₁⟩ := hS₁.attached hw₁
    obtain ⟨hW₂, hp₂, hq₂, hV₂⟩ := hS₂.attached hw₂
    dsimp only at *
    rw [vertexNames_cons, ← hr₂.names, Multiset.count_add, Nat.add_eq_zero_iff,
      Multiset.count_eq_zero, Triple.mem_names] at hV₁
    rw [vertexNames_cons, ← hr₁.names, Multiset.count_add, Nat.add_eq_zero_iff,
      Multiset.count_eq_zero, Triple.mem_names] at hV₂
    simp only [not_or] at hV₁ hV₂
    simp only [Multiset.card_cons] at hle
    have one : ∀ (a p q a' p' q' : ℕ) (u' : Triple), a' ≠ a →
        IsState W ((a, p, q) ::ₘ u' ::ₘ U) → u'.IsRotation (a', p', q') →
        (∃ c, a ∈ W c) → (∃ c, a' ∈ W c) → ∀ l : List ℕ, l.Perm [q, p] →
        eval R n (subst a l W) (u' ::ₘ U) = step R n (subst a l W) (a', p', q') U := by
      intro a p q a' p' q' u' hne' hSt hr hwa hwa' l hl
      obtain ⟨c, hc⟩ := hwa'
      exact hk.eval_eq_step _ _ _ _ (by simp only [Multiset.card_cons]; omega)
        (hSt.subst_pair hwa hl) ⟨⟨c, mem_subst_of_ne hc hne'⟩, u', rfl, hr⟩
    have hp : [p₁, q₁].Perm [q₁, p₁] := List.Perm.swap q₁ p₁ []
    have hp' : [p₂, q₂].Perm [q₂, p₂] := List.Perm.swap q₂ p₂ []
    simp only [step]
    rw [one _ _ _ _ _ _ _ hV₂.1.1 hS₁ hr₂ hw₁ hw₂ _ (List.Perm.refl _),
      one _ _ _ _ _ _ _ hV₂.1.1 hS₁ hr₂ hw₁ hw₂ _ hp,
      one _ _ _ _ _ _ _ hV₁.1.1 hS₂ hr₁ hw₂ hw₁ _ (List.Perm.refl _),
      one _ _ _ _ _ _ _ hV₁.1.1 hS₂ hr₁ hw₂ hw₁ _ hp']
    simp only [step]
    have comm : ∀ l l' : List ℕ, l.Perm [q₁, p₁] → l'.Perm [q₂, p₂] →
        subst a₂ l' (subst a₁ l W) = subst a₁ l (subst a₂ l' W) := fun l l' hl hl' =>
      subst_comm hV₂.1.1 (by rw [hl.mem_iff]; simp [hV₂.1.2.1, hV₂.1.2.2])
        (by rw [hl'.mem_iff]; simp [hV₁.1.2.1, hV₁.1.2.2]) W
    rw [comm _ _ (List.Perm.refl _) (List.Perm.refl _), comm _ _ hp (List.Perm.refl _),
      comm _ _ (List.Perm.refl _) hp', comm _ _ hp hp']
    abel

/-- Substitution commutes with a renaming that separates the replaced name from the others. -/
theorem map_subst {f : ℕ → ℕ} {a : ℕ} {l : List ℕ} {W : Words X}
    (h : ∀ c, ∀ x ∈ W c, f x = f a → x = a) :
    (fun c => (subst a l W c).map f) = subst (f a) (l.map f) (fun c => (W c).map f) := by
  funext c
  simp only [subst, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  by_cases hxa : x = a
  · simp [hxa]
  · simp [hxa, show f x ≠ f a from fun e => hxa (h c x hx e)]

/-- A name at a vertex is in use. -/
theorem occ_ne_zero_of_mem {W : Words X} {V : Multiset Triple} {x : ℕ}
    (h : x ∈ vertexNames V ∨ ∃ c, x ∈ W c) : occ W V x ≠ 0 := by
  rcases h with h | h
  · have := Multiset.count_pos.2 h
    simp only [occ]; omega
  · have := wordCount_pos.2 h
    simp only [occ]; omega

/-- The number of uses after renaming. -/
theorem occ_map {W : Words X} {V : Multiset Triple} {f : ℕ → ℕ}
    (hf : Set.InjOn f {a | occ W V a ≠ 0}) {a : ℕ} (ha : occ W V a ≠ 0) :
    occ (fun c => (W c).map f) (V.map (Triple.map f)) (f a) = occ W V a := by
  have hl : ∀ l : List ℕ, (∀ x ∈ l, occ W V x ≠ 0) → (l.map f).count (f a) = l.count a := by
    intro l h
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.count_cons, List.count_cons,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, show f x ≠ f a from fun e => hxa (hf (h x (by simp)) ha e)]
  simp only [occ, wordCount, vertexNames_map]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => hl _ fun x hx => occ_ne_zero_of_mem (.inr ⟨c, hx⟩)
  · obtain ⟨l, hl'⟩ : ∃ l : List ℕ, vertexNames V = ↑l := ⟨_, (Multiset.coe_toList _).symm⟩
    rw [hl', Multiset.map_coe, Multiset.coe_count, Multiset.coe_count]
    exact hl l fun x hx => occ_ne_zero_of_mem (.inl (hl' ▸ hx))

/-- Renaming keeps states. -/
theorem IsState.map {W : Words X} {V : Multiset Triple} {f : ℕ → ℕ} (hS : IsState W V)
    (hf : Set.InjOn f {a | occ W V a ≠ 0}) :
    IsState (fun c => (W c).map f) (V.map (Triple.map f)) := fun y => by
  by_cases h0 : occ (fun c => (W c).map f) (V.map (Triple.map f)) y = 0
  · exact .inl h0
  · obtain ⟨a, ha, rfl⟩ : ∃ a, occ W V a ≠ 0 ∧ f a = y := by
      simp only [occ, vertexNames_map] at h0
      rcases Nat.eq_zero_or_pos (wordCount (fun c => (W c).map f) y) with e | e
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.count_pos.1 (by omega :
          0 < ((vertexNames V).map f).count y))
        exact ⟨a, occ_ne_zero_of_mem (.inl ha), rfl⟩
      · obtain ⟨c, hc⟩ := wordCount_pos.1 e
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        exact ⟨a, occ_ne_zero_of_mem (.inr ⟨c, ha⟩), rfl⟩
    rw [occ_map hf ha] at h0 ⊢
    exact hS a

/-- The resolution does not depend on the order of the vertices resolved, nor on names. -/
theorem stable : ∀ k, Stable R X n k
  | 0 => by
    refine ⟨fun W V t V' hle _ hA => ?_, fun W V f hle _ hf => ?_⟩
    · have := hA.card; omega
    · obtain rfl := Multiset.card_eq_zero.1 (Nat.le_zero.1 hle)
      exact wordClass_rename W fun x hx y hy =>
        hf (occ_ne_zero_of_mem (.inr hx)) (occ_ne_zero_of_mem (.inr hy))
  | k + 1 => by
    have hk := stable k
    have wd : ∀ (W : Words X) V t V', Multiset.card V ≤ k + 1 → IsState W V → Attach W V t V' →
        eval R n W V = step R n W t V' := by
      intro W V t V' hle hS hA
      obtain ⟨p, hp, he⟩ := exists_eval_eq_step (R := R) (n := n) ⟨(t, V'), hA⟩
      exact he.trans (step_eq_step hk hle hS hp hA)
    refine ⟨wd, fun W V f hle hS hf => ?_⟩
    rcases eq_or_ne V 0 with rfl | hV
    · exact hk.eval_rename W 0 f (by simp) hS hf
    by_cases h : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2
    · obtain ⟨⟨t, V'⟩, hA⟩ := h
      dsimp only at hA
      have hcard := hA.card
      have hSt := hA.isState hS
      obtain ⟨hWt, hp, hq, hVt⟩ := hSt.attached hA.1
      have hA' : Attach (fun c => (W c).map f) (V.map (Triple.map f)) (t.map f)
          (V'.map (Triple.map f)) := by
        obtain ⟨⟨c, hc⟩, t₀, rfl, hr⟩ := hA
        exact ⟨⟨c, List.mem_map_of_mem hc⟩, t₀.map f, Multiset.map_cons _ _ _, hr.map f⟩
      rw [wd _ _ _ _ (by simpa using hle) (hS.map hf) hA', wd _ _ _ _ hle hS hA]
      have hone : ∀ l : List ℕ, l.Perm [t.2.2, t.2.1] →
          eval R n (subst (f t.1) (l.map f) fun c => (W c).map f) (V'.map (Triple.map f)) =
            eval R n (subst t.1 l W) V' := by
        intro l hl
        have hin : ∀ x, occ (subst t.1 l W) V' x ≠ 0 → occ W V x ≠ 0 := fun x hx => by
          by_cases hxt : x = t.1
          · subst hxt
            exact occ_ne_zero_of_mem (.inr hA.1)
          · rw [occ_subst_pair hWt hl hxt] at hx
            obtain ⟨-, t₀, hV', hr⟩ := hA
            rwa [hV', occ_cons, ← hr.names, ← occ_cons]
        rw [← map_subst fun c x hx e =>
          hf (occ_ne_zero_of_mem (.inr ⟨c, hx⟩)) (occ_ne_zero_of_mem (.inr hA.1)) e]
        exact hk.eval_rename _ V' f (by omega) (hSt.subst_pair hA.1 hl)
          (hf.mono fun x hx => hin x hx)
      simp only [step, Triple.map]
      exact congrArg₂ (· - ·) (hone [t.2.2, t.2.1] (List.Perm.refl _))
        (hone [t.2.1, t.2.2] (List.Perm.swap _ _ _))
    · refine (eval_of_not_attach (by simpa using hV) fun ⟨⟨t, V'⟩, hA⟩ => h ?_).trans
        (eval_of_not_attach hV h).symm
      have ht := hA.mem_vertexNames (.inl (Triple.mem_names.2 (.inl rfl)))
      rw [vertexNames_map, Multiset.mem_map] at ht
      obtain ⟨y, hy, hyt⟩ := ht
      obtain ⟨c, hc⟩ := hA.1
      obtain ⟨x, hx, hxt⟩ := List.mem_map.1 hc
      obtain rfl : x = y := hf (occ_ne_zero_of_mem (.inr ⟨c, hx⟩)) (occ_ne_zero_of_mem (.inl hy))
        (hxt.trans hyt.symm)
      obtain ⟨t', V'', -, hA''⟩ := exists_attach hy ⟨c, hx⟩
      exact ⟨(t', V''), hA''⟩

/-- The resolution may start at any vertex with an edge to the skeleton. -/
theorem eval_eq_step {W : Words X} {V V' : Multiset Triple} {t : Triple} (hS : IsState W V)
    (hA : Attach W V t V') : eval R n W V = step R n W t V' :=
  (stable _).eval_eq_step W V t V' le_rfl hS hA

/-- The resolution does not depend on the names of the edges. -/
theorem eval_rename {W : Words X} {V : Multiset Triple} {f : ℕ → ℕ} (hS : IsState W V)
    (hf : Set.InjOn f {a | occ W V a ≠ 0}) :
    eval R n (fun c => (W c).map f) (V.map (Triple.map f)) = eval R n W V :=
  (stable _).eval_rename W V f le_rfl hS hf

end ChordResolution

end Canon.FiniteType
