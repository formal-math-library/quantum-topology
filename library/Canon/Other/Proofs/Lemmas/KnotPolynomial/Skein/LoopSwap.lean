import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Swap

/-!
# Order of two components of which one crosses itself

The component is cut at a crossing with itself into two loops. While the other component passes
one of the loops, the second loop lies over, or under, everything that changes, so it may be
deleted; what is left is a diagram with fewer crossings.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} {o : X → Bool} {x : X} {b : Bool}

/-- A list in which only one crossing matters, met first at `(x, b)`. -/
lemma isAscending_singleton {l₁ l₂ : List (X × Bool)} (hnd : (l₁ ++ (x, b) :: l₂).Nodup)
    (hox : o x = !b) (hl₁ : (x, !b) ∉ l₁) :
    IsAscending {x} o (l₁ ++ (x, b) :: l₂) := by
  simp only [List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := hnd
  have hl₁' : ∀ a ∈ l₁, a.1 ≠ x :=
    fst_ne_of_notMem (fun h => h₄ _ h _ (by simp) rfl) hl₁
  refine List.pairwise_append.2 ⟨?_, List.pairwise_cons.2 ⟨?_, ?_⟩, ?_⟩
  · exact h₁.imp_of_mem fun {a _} ha _ _ _ hm => absurd (Finset.mem_singleton.1 hm) (hl₁' a ha)
  · rintro ⟨y, c⟩ hc (rfl : x = y) -
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · exact absurd hc h₂
    · exact hox
  · refine h₃.imp_of_mem fun {a c} ha hc hac he hm => absurd ?_ hac
    obtain ⟨y, d⟩ := a
    obtain ⟨y', d'⟩ := c
    obtain rfl : y = y' := he
    obtain rfl : y = x := Finset.mem_singleton.1 hm
    rcases Bool.eq_or_eq_not d b with rfl | rfl
    · exact absurd ha h₂
    · rcases Bool.eq_or_eq_not d' b with rfl | rfl
      · exact absurd hc h₂
      · rfl
  · exact fun a ha c _ _ hm => absurd (Finset.mem_singleton.1 hm) (hl₁' a ha)

/-- A list that misses a visit of `x` is ascending at `x` for every pattern. -/
lemma isAscending_singleton_of_notMem {l : List (X × Bool)} (hnd : l.Nodup) (h : (x, b) ∉ l) :
    IsAscending {x} o l := by
  refine hnd.imp_of_mem fun {a c} ha hc hac he hm => absurd ?_ hac
  obtain ⟨y, d⟩ := a
  obtain ⟨y', d'⟩ := c
  obtain rfl : y = y' := he
  obtain rfl : y = x := Finset.mem_singleton.1 hm
  rcases Bool.eq_or_eq_not d b with rfl | rfl
  · exact absurd ha h
  · rcases Bool.eq_or_eq_not d' b with rfl | rfl
    · exact absurd hc h
    · rfl

/-- When every crossing that matters, apart from `x`, has a visit outside the middle stretch, only
the set of visits in that stretch and the order at `x` matter. -/
lemma IsAscending.change_middle {T : Finset X} {P N₀ N Q : List (X × Bool)}
    (h : IsAscending T o (P ++ N₀ ++ Q)) (hnd : (P ++ N₀ ++ Q).Nodup) (hp : N.Perm N₀)
    (hT : ∀ y ∈ T, y = x ∨ ∃ d, (y, d) ∈ P ++ Q) (hN : IsAscending {x} o N) :
    IsAscending T o (P ++ N ++ Q) := by
  simp only [isAscending_append, List.mem_append, hp.mem_iff] at h ⊢
  refine ⟨⟨h.1.1, ?_, h.1.2.2⟩, h.2⟩
  have hPQ : ∀ u ∈ P ++ Q, u ∉ N := fun u hu hN' => by
    simp only [List.nodup_append, List.mem_append] at hnd
    rcases List.mem_append.1 hu with hu | hu
    · exact hnd.1.2.2 u hu u (hp.mem_iff.1 hN') rfl
    · exact hnd.2.2 u (Or.inr (hp.mem_iff.1 hN')) u hu rfl
  have hnN : N.Nodup := hp.nodup_iff.2 hnd.of_append_left.of_append_right
  refine (hN.and hnN).imp_of_mem fun {a c} ha hc hac he hm => ?_
  rcases hT _ hm with hax | ⟨d, hd⟩
  · exact hac.1 he (Finset.mem_singleton.2 hax)
  · exfalso
    obtain ⟨y, e⟩ := a
    obtain ⟨y', e'⟩ := c
    obtain rfl : y = y' := he
    obtain rfl | rfl : d = e ∨ d = e' := by
      rcases hac with ⟨-, hne⟩
      cases d <;> cases e <;> cases e' <;> simp_all
    · exact hPQ _ hd ha
    · exact hPQ _ hd hc

variable [DecidableEq X]

/-- The crossing of a visit in `K` does not avoid `K`. -/
lemma fst_notMem_avoiding {S : Finset X} {K : List (X × Bool)} {u : X × Bool} (hu : u ∈ K) :
    u.1 ∉ avoiding S K.toFinset := by
  obtain ⟨y, c⟩ := u
  intro h
  obtain ⟨-, h₁, h₂⟩ := mem_avoiding.1 h
  cases c
  · exact h₁ (List.mem_toFinset.2 hu)
  · exact h₂ (List.mem_toFinset.2 hu)

/-- A live crossing that does not avoid `K` has a visit in `K`. -/
lemma exists_mem_of_notMem_avoiding {S : Finset X} {K : List (X × Bool)} {y : X}
    (hy : y ∈ S \ avoiding S K.toFinset) : ∃ d, (y, d) ∈ K := by
  by_contra h
  push Not at h
  simp only [Finset.mem_sdiff, mem_avoiding, List.mem_toFinset] at hy
  exact hy.2 ⟨hy.1, h false, h true⟩

variable [Finite X] {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
  {σ : Equiv.Perm (X × Bool)} {S : Finset X}

omit [DecidableEq X] in
/-- A traversal with prescribed first and last blocks and a block that starts with a given path. -/
lemma exists_isTraversal_around {pre post : List (List (X × Bool))} {l : List (X × Bool)}
    {u w c : X × Bool} (hpre : ∀ d ∈ pre, IsBlock σ d) (hpost : ∀ d ∈ post, IsBlock σ d)
    (hnd : (pre.flatten ++ post.flatten).Nodup) (hl : IsPath σ u l w) (hlnd : l.Nodup)
    (hc : c ∈ l) (hcP : c ∉ pre.flatten ++ post.flatten) :
    ∃ M r, IsTraversal σ (pre ++ M ++ (l ++ r) :: post) := by
  obtain ⟨r, hr, hrnd⟩ := exists_block_extending hl (List.ne_nil_of_mem hc) hlnd
  have hb : ∀ d ∈ pre ++ post, IsBlock σ d := fun d hd =>
    (List.mem_append.1 hd).elim (hpre d) (hpost d)
  have hdisj : ∀ a ∈ l ++ r, a ∉ (pre ++ post).flatten := fun a ha hat => hcP (by
    simpa using (mem_iff_of_sameCycle (mem_flatten_iff_of_isBlock hb)
      (hr.sameCycle ha (List.mem_append_left r hc))).1 hat)
  obtain ⟨M, hM⟩ := exists_isTraversal_append (σ := σ) (ts := pre ++ (l ++ r) :: post)
    (fun d hd => by
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · exact hpre d hd
      · exact hr
      · exact hpost d hd)
    (by
      have hperm : (pre ++ (l ++ r) :: post).flatten.Perm
          ((pre.flatten ++ post.flatten) ++ (l ++ r)) := by
        simp only [List.flatten_append, List.flatten_cons]
        rw [List.append_assoc pre.flatten post.flatten]
        exact List.perm_append_comm.append_left _
      refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨hnd, hrnd, fun a ha a' ha' e => ?_⟩)
      exact hdisj a' ha' (by simpa [← e] using ha))
  exact ⟨M, r, hM.perm (by
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left pre)⟩

/-- Two adjacent components may change places if the second crosses itself at its base point. -/
lemma transports_swap_of_loop (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S)
    (hn : S.card ≤ n + 1) {pre post : List (List (X × Bool))} {B L M : List (X × Bool)}
    {x : X} {b : Bool} (hx : x ∈ S)
    (hts : IsTraversal σ (pre ++ B :: ((x, b) :: (L ++ (x, !b) :: M)) :: post)) :
    Transports v z g F σ S (pre ++ B :: ((x, b) :: (L ++ (x, !b) :: M)) :: post)
      (pre ++ ((x, b) :: (L ++ (x, !b) :: M)) :: B :: post) := by
  intro f hf hdep o o' ho ho' hfo
  set A := (x, b) :: (L ++ (x, !b) :: M) with hA
  set P := pre.flatten
  set Q := post.flatten
  set N₀ := B ++ (x, b) :: (L ++ [(x, !b)]) with hN₀
  have ho₀ : IsAscending S o (P ++ N₀ ++ (M ++ Q)) := by simpa [P, Q, A, N₀] using ho
  have hnd : (P ++ N₀ ++ (M ++ Q)).Nodup := by simpa [P, Q, A, N₀] using hts.nodup
  have hcompl : ∀ u, u ∈ P ++ N₀ ++ (M ++ Q) := fun u => by
    simpa [P, Q, A, N₀] using hts.complete u
  have perm_of : ∀ {l : List (X × Bool)}, l.Nodup → (∀ u, u ∈ l) →
      l.Perm (P ++ N₀ ++ (M ++ Q)) := fun hl hlc =>
    (List.perm_ext_iff_of_nodup hl hnd).2 fun u => iff_of_true (hlc u) (hcompl u)
  set l₁ := (P ++ (x, b) :: L) ++ (B ++ (x, !b) :: M) ++ Q with hl₁
  have hperm₁ : l₁.Perm (P ++ N₀ ++ (M ++ Q)) := by
    simp only [l₁, N₀, ← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
    simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    abel
  have hnd₁ : l₁.Nodup := hperm₁.nodup_iff.2 hnd
  have hcompl₁ : ∀ u, u ∈ l₁ := fun u => hperm₁.mem_iff.2 (hcompl u)
  set o₁ := ascendingPattern l₁
  have ho₁ : IsAscending S o₁ l₁ := isAscending_ascendingPattern S hnd₁
  have hxb : ∀ c, (x, c) ∈ N₀ := fun c => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl <;> simp [N₀]
  have hox : o x = !b := by
    have h := (isAscending_append.1 (isAscending_append.1 ho₀).1).2.1
    rw [show N₀ = (B ++ [(x, b)]) ++ (L ++ [(x, !b)]) by simp [N₀]] at h
    exact (isAscending_append.1 h).2.2 (x, b) (by simp) (x, !b) (by simp) rfl hx
  have hAblock : IsBlock σ A := hts.isBlock A (by simp)
  obtain ⟨hxyP, hxyQ, hxyM⟩ : (∀ c, (x, c) ∉ P) ∧ (∀ c, (x, c) ∉ Q) ∧ ∀ c, (x, c) ∉ M := by
    have h := hnd
    simp only [List.nodup_append, List.mem_append] at h
    exact ⟨fun c hc => h.1.2.2 _ hc _ (hxb c) rfl,
      fun c hc => h.2.2 _ (Or.inr (hxb c)) _ (Or.inr hc) rfl,
      fun c hc => h.2.2 _ (Or.inr (hxb c)) _ (Or.inl hc) rfl⟩
  have hndA : A.Nodup :=
    (show (P ++ (B ++ A) ++ Q).Nodup by simpa [P, Q, A] using hts.nodup
      ).of_append_left.of_append_right.of_append_right
  obtain ⟨hL', hM'⟩ := hAblock.smoothPerm_self hndA
  have hother : ∀ d ∈ pre ++ post, IsBlock (smoothPerm σ x) d := fun d hd =>
    (hts.isBlock d (by simp at hd ⊢; tauto)).congr fun ⟨y, c⟩ ha => smoothPerm_apply_of_ne <| by
      rintro rfl
      have := List.mem_flatten.2 ⟨d, hd, ha⟩
      simp only [List.flatten_append, List.mem_append] at this
      exact this.elim (hxyP c) (hxyQ c)
  have hflat : ∀ N c, IsBlock (smoothPerm σ x) N → (x, c) ∈ N → (x, !c) ∉ N →
      IsFlat σ (avoiding S (P ++ Q ++ N).toFinset) ∧
        (avoiding S (P ++ Q ++ N).toFinset).card ≤ n := fun N c hN hc hc' => by
    refine ⟨hS.avoiding_loop (w := (x, c)) hx (fun u => ?_) (by simp [hc])
      (by simp [hc', hxyP, hxyQ]), ?_⟩
    · simpa [P, Q] using mem_flatten_iff_of_isBlock (ts := pre ++ post ++ [N]) (fun d hd => by
        rcases List.mem_append.1 hd with hd | hd
        · exact hother d hd
        · exact List.eq_of_mem_singleton hd ▸ hN) u
    · have : (avoiding S (P ++ Q ++ N).toFinset).card < S.card :=
        Finset.card_lt_card ⟨avoiding_subset _, fun h =>
          fst_notMem_avoiding (K := P ++ Q ++ N) (u := (x, c)) (by simp [hc]) (h hx)⟩
      omega
  have hfix : ∀ (N : List (X × Bool)) (σ' : Equiv.Perm (X × Bool)),
      (∀ u, u.1 ∉ avoiding S (P ++ Q ++ N).toFinset → σ' u = σ u) →
      ∀ u ∈ P ++ Q ++ N, σ' u = σ u := fun N σ' h u hu => h u (fst_notMem_avoiding hu)
  have hends : ∀ (σ' : Equiv.Perm (X × Bool)), (∀ u ∈ P ++ Q, σ' u = σ u) →
      ∀ d ∈ pre ++ post, IsBlock σ' d := fun σ' h d hd =>
    (hts.isBlock d (by simp at hd ⊢; tauto)).congr fun a ha => h a (by
      simpa [P, Q] using List.mem_flatten.2 ⟨d, hd, ha⟩)
  have hndPQ : (P ++ Q).Nodup := by
    have hsub : (P ++ Q).Sublist (P ++ N₀ ++ (M ++ Q)) :=
      (List.sublist_append_left P N₀).append (List.sublist_append_right M Q)
    exact hsub.nodup hnd
  obtain ⟨_, hu, hAL, rfl, hAM⟩ : ∃ u, IsPath σ (x, b) [(x, b)] (σ (x, b)) ∧
      IsPath σ (σ (x, b)) L u ∧ (x, !b) = u ∧ IsPath σ (σ (x, !b)) M (x, b) := by
    obtain ⟨-, u, rfl, h⟩ := hAblock
    obtain ⟨w, h₁, rfl, h₂⟩ := isPath_append.1 h
    exact ⟨_, ⟨rfl, rfl⟩, h₁, rfl, h₂⟩
  -- first stage: the loop through `M` is idle
  obtain ⟨hU, hUn⟩ := hflat (M ++ [(x, b)]) b hM' (by simp)
    (by simp [hxyM])
  set U := avoiding S (P ++ Q ++ (M ++ [(x, b)])).toFinset
  have htouch : ∀ y ∈ S \ U, y = x ∨ ∃ d, (y, d) ∈ P ++ (M ++ Q) := fun y hy => by
    obtain ⟨d, hd⟩ := exists_mem_of_notMem_avoiding hy
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hd ⊢
    rcases hd with (h | h) | h | ⟨rfl, -⟩
    · exact Or.inr ⟨d, Or.inl h⟩
    · exact Or.inr ⟨d, Or.inr (Or.inr h)⟩
    · exact Or.inr ⟨d, Or.inr (Or.inl h)⟩
    · exact Or.inl rfl
  have hoT := ho₀.mono (Finset.sdiff_subset (t := U))
  have hfU : ∀ p, IsAscending U p (P ++ (B ++ A) ++ Q) → F σ U p = g (numCycles σ) :=
    fun p hp => hF.value σ U _ p hU hUn hts (by simpa [P, Q] using hp)
  have hfo₁ : f o₁ = g (numCycles σ) := by
    have hstage := eq_of_stage hF hS hn hU (avoiding_subset _) hUn (o := o) (o' := o₁) ?_ hf hdep ?_
      (hfo.trans (hfU o (by simpa [A, N₀] using ho₀.mono (avoiding_subset _))).symm)
    · rw [hstage]
      refine hF.value σ U _ o₁ hU hUn (hts.perm ((List.Perm.swap A B _).append_left pre)) ?_
      have := IsAscending.swap_middle (P := P ++ (x, b) :: L) (l := B) (m := (x, !b) :: M) (Q := Q)
        (S := U) (ho₁.mono (avoiding_subset _)) fun a _ c hc he hm => by
          rcases List.mem_cons.1 hc with rfl | hc
          · exact fst_notMem_avoiding (u := (x, b)) (by simp) (he ▸ hm)
          · exact fst_notMem_avoiding (u := c) (by simp [hc]) (he ▸ hm)
      simpa [P, Q, A] using this
    · intro σ' hσ'
      have hfix' := hfix _ σ' hσ'
      have hpath : IsPath σ' (σ (x, !b)) (M ++ [(x, b)]) (σ (x, b)) :=
        (hAM.congr fun a ha => hfix' a (by simp [ha])).append ⟨rfl, hfix' _ (by simp)⟩
      obtain ⟨W, r, hW⟩ := exists_isTraversal_around
        (fun d hd => hends σ' (fun u hu => hfix' u (List.mem_append_left _ hu)) d
          (List.mem_append_left _ hd))
        (fun d hd => hends σ' (fun u hu => hfix' u (List.mem_append_left _ hu)) d
          (List.mem_append_right _ hd))
        hndPQ hpath
        (List.nodup_append.2 ⟨hnd.of_append_right.of_append_left, by simp, fun a ha c hc e =>
          hxyM b ((e.trans (List.eq_of_mem_singleton hc)) ▸ ha)⟩)
        (c := (x, b)) (by simp) (by simp only [List.mem_append, not_or]; exact ⟨hxyP b, hxyQ b⟩)
      have hrot : IsBlock σ' (((x, b) :: r) ++ M) := IsBlock.rotate_append (l := M)
        (by simpa [List.append_assoc] using hW.isBlock ((M ++ [(x, b)]) ++ r) (by simp))
      have hW' := hW.replace_block hrot (by
        simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
        simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
        abel)
      refine ⟨_, hW', ?_⟩
      have e : (pre ++ W ++ ((x, b) :: r ++ M) :: post).flatten =
          P ++ (W.flatten ++ (x, b) :: r) ++ (M ++ Q) := by simp [P, Q]
      have hnd' := hW'.nodup
      have hcompl' := hW'.complete
      rw [e] at hnd' hcompl' ⊢
      have hN : (W.flatten ++ (x, b) :: r).Perm N₀ :=
        (List.perm_append_left_iff P).1
          ((List.perm_append_right_iff (M ++ Q)).1 (perm_of hnd' hcompl'))
      refine hoT.change_middle hnd hN htouch
        (isAscending_singleton hnd'.of_append_left.of_append_right hox fun hy => ?_)
      have hyA : (x, !b) ∈ ((x, b) :: r ++ M) := by
        refine hrot.apply_mem_iff.1 ?_
        rw [hσ' (x, !b) (fst_notMem_avoiding (u := (x, b)) (by simp))]
        cases M with
        | nil => simp [IsPath] at hAM; simp [hAM]
        | cons m M => simp [← hAM.1]
      have hdis : (W.flatten ++ (((x, b) :: r) ++ M)).Nodup := by
        have := hnd'
        simp only [List.append_assoc, List.cons_append] at this ⊢
        exact (List.sublist_append_left _ Q).nodup (by
          simpa [List.append_assoc] using this.of_append_right)
      exact List.disjoint_of_nodup_append hdis hy hyA
    · intro y hy hyU
      refine (ho₁.mono (Finset.sdiff_subset (t := U))).eqOn ?_ hcompl₁ y
        (Finset.mem_sdiff.2 ⟨hy, hyU⟩)
      have hp : ((x, b) :: (L ++ B ++ [(x, !b)])).Perm N₀ := by
        simp only [N₀, ← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe]
        simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
        abel
      have := hoT.change_middle hnd hp htouch
        (isAscending_singleton (l₁ := []) (hp.nodup_iff.2 hnd.of_append_left.of_append_right)
          hox (by simp))
      simpa [l₁] using this
  -- second stage: the loop through `L` is idle
  obtain ⟨hV, hVn⟩ := hflat (L ++ [(x, !b)]) (!b) hL' (by simp)
    (by
      simp only [Bool.not_not, List.mem_append, List.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h => ?_, by simp⟩
      have := hndA
      simp only [A, List.nodup_cons, List.mem_append] at this
      exact this.1 (Or.inl h))
  set W := avoiding S (P ++ Q ++ (L ++ [(x, !b)])).toFinset
  have htouch₂ : ∀ y ∈ S \ W, y = x ∨ ∃ d, (y, d) ∈ (P ++ (x, b) :: L) ++ Q := fun y hy => by
    obtain ⟨d, hd⟩ := exists_mem_of_notMem_avoiding hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd ⊢
    rcases hd with (h | h) | h | ⟨rfl, -⟩
    · exact Or.inr ⟨d, Or.inl (Or.inl h)⟩
    · exact Or.inr ⟨d, Or.inr h⟩
    · exact Or.inr ⟨d, Or.inl (Or.inr (Or.inr h))⟩
    · exact Or.inl rfl
  have hT₁ := ho₁.mono (Finset.sdiff_subset (t := W))
  have hxbmid : (x, b) ∉ B ++ (x, !b) :: M := fun h =>
    List.disjoint_of_nodup_append hnd₁.of_append_left (by simp) h
  have hfW : f o₁ = F σ W o₁ := by
    refine hfo₁.trans (hF.value σ W _ o₁ hV hVn hts ?_).symm
    have := IsAscending.swap_middle (P := P) (l := (x, b) :: L) (m := B) (Q := (x, !b) :: M ++ Q)
      (o := o₁) (S := W) (by simpa [l₁] using ho₁.mono (avoiding_subset _)) fun a ha c _ _ hm => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact fst_notMem_avoiding (u := (x, !b)) (by simp) hm
        · exact fst_notMem_avoiding (u := a) (by simp [ha]) hm
    simpa [P, Q, A] using this
  have hstage := eq_of_stage hF hS hn hV (avoiding_subset _) hVn (o := o₁) (o' := o') ?_ hf hdep ?_
    hfW
  · rw [hstage]
    refine hF.value σ W _ o' hV hVn (hts.perm ((List.Perm.swap A B _).append_left pre))
      (ho'.mono (avoiding_subset _))
  · intro σ' hσ'
    have hfix' := hfix _ σ' hσ'
    have hxfix : σ' (x, b) = σ (x, b) :=
      hσ' _ (fst_notMem_avoiding (u := (x, !b)) (by simp))
    have hpath : IsPath σ' (x, b) ((x, b) :: L) (x, !b) :=
      ⟨rfl, hxfix ▸ hAL.congr fun a ha => hfix' a (by simp [ha])⟩
    obtain ⟨W', r, hW⟩ := exists_isTraversal_around
      (fun d hd => hends σ' (fun u hu => hfix' u (List.mem_append_left _ hu)) d
        (List.mem_append_left _ hd))
      (fun d hd => hends σ' (fun u hu => hfix' u (List.mem_append_left _ hu)) d
        (List.mem_append_right _ hd))
      hndPQ hpath (hnd₁.of_append_left.of_append_left.of_append_right)
      (c := (x, b)) (by simp) (by simp only [List.mem_append, not_or]; exact ⟨hxyP b, hxyQ b⟩)
    have hW' : IsTraversal σ' (pre ++ ((x, b) :: L ++ r) :: (W' ++ post)) := hW.perm (by
      rw [List.append_assoc]
      exact List.perm_middle.append_left pre)
    refine ⟨_, hW', ?_⟩
    have e : (pre ++ ((x, b) :: L ++ r) :: (W' ++ post)).flatten =
        (P ++ (x, b) :: L) ++ (r ++ W'.flatten) ++ Q := by simp [P, Q]
    have hnd' := hW'.nodup
    have hcompl' := hW'.complete
    rw [e] at hnd' hcompl' ⊢
    have hN : (r ++ W'.flatten).Perm (B ++ (x, !b) :: M) :=
      (List.perm_append_left_iff (P ++ (x, b) :: L)).1 ((List.perm_append_right_iff Q).1
        ((perm_of hnd' hcompl').trans hperm₁.symm))
    exact hT₁.change_middle hnd₁ hN htouch₂ (isAscending_singleton_of_notMem
      hnd'.of_append_left.of_append_right fun h => hxbmid (hN.mem_iff.1 h))
  · intro y hy hyW
    refine ((ho'.mono (Finset.sdiff_subset (t := W))).eqOn ?_
      (hts.perm ((List.Perm.swap A B _).append_left pre)).complete) y
      (Finset.mem_sdiff.2 ⟨hy, hyW⟩)
    have hp : ((x, !b) :: M ++ B).Perm (B ++ (x, !b) :: M) := List.perm_append_comm
    have := hT₁.change_middle hnd₁ hp htouch₂ (isAscending_singleton_of_notMem
      (hp.nodup_iff.2 hnd₁.of_append_left.of_append_right) fun h => hxbmid (hp.mem_iff.1 h))
    simpa [P, Q, A] using this

end SkeinState

end Canon
