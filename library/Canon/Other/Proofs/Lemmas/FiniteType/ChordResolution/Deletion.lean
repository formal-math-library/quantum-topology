import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Inverse
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Deletion

/-!
# Deleting a chord commutes with resolving vertices

Deleting a chord from the resolution of a closed diagram on the circle gives the sum over the
chords that the diagram had from the start: the chords made by resolving a vertex are deleted with
opposite signs.
-/

noncomputable section

namespace Canon.FiniteType

namespace ChordResolution

open CircleChordSum JacobiDiagram

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The names of the chords along the skeleton: those used twice there. -/
def pairNames {X : Skeleton} (W : Words X) : Finset ℕ :=
  (wordNames W).filter fun a => wordCount W a = 2

/-- A name is that of a chord when it occurs twice along the skeleton. -/
theorem mem_pairNames {X : Skeleton} {W : Words X} {a : ℕ} :
    a ∈ pairNames W ↔ wordCount W a = 2 := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨c, hc⟩ := wordCount_pos.1 (h ▸ Nat.two_pos)
  exact mem_wordNames hc

/-- Taking out a name filters the word. -/
theorem subst_nil {X : Skeleton} (a : ℕ) (W : Words X) :
    subst a [] W = fun c => (W c).filter fun x => decide (x ≠ a) := by
  funext c
  simp only [subst]
  induction W c with
  | nil => rfl
  | cons y u ih => by_cases h : y = a <;> simp [h, ih]

/-- Counting in a list of elements of a subtype is counting their values. -/
theorem count_map_val {S : Finset ℕ} (l : List {x // x ∈ S}) (x : {x // x ∈ S}) :
    @List.count _ instBEqOfDecidableEq x l = (l.map Subtype.val).count x.1 := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, List.count_cons, beq_iff_eq, ih, Subtype.ext_iff]

/-- Deleting a chord from the diagram drawn by names. -/
theorem chordDeletion_wordClass (W : Words Skeleton.circle) :
    chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) (n + 1)
        (wordClass R (n + 1) W)) =
      ∑ a ∈ pairNames W, DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
        (wordClass R n (subst a [] W)) := by
  classical
  set S := wordNames W
  set v : Skeleton.circle.Component → List {x // x ∈ S} := fun c =>
    (W c).attach.map fun x => ⟨x.1, mem_wordNames x.2⟩
  have hcount : ∀ x : {x // x ∈ S},
      ∑ c, @List.count _ instBEqOfDecidableEq x (v c) = wordCount W x := fun x =>
    Finset.sum_congr rfl fun c _ => by
      rw [count_map_val]
      simp [v, List.map_map, Function.comp_def]
  have hsub : ∀ a, wordNames (subst a [] W) = S.erase a := fun a => by
    ext x
    simp [S, wordNames, subst_nil, and_comm]
  have hcard : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  by_cases hn : S.card = n + 1
  swap
  · rw [wordClass, ChordWord.classOf, dif_neg (fun h => hn (hcard.symm.trans h.1)), map_zero,
      map_zero]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    have haS : a ∈ S := (Finset.mem_filter.1 ha).1
    have : (wordNames (subst a [] W)).card ≠ n := by
      rw [hsub, Finset.card_erase_of_mem haS]
      have := Finset.card_pos.2 ⟨a, haS⟩
      omega
    rw [wordClass, ChordWord.classOf,
      dif_neg (fun h => this ((Fintype.card_coe _).symm.trans h.1)), map_zero]
  by_cases hgood : ∀ x ∈ S, wordCount W x = 2
  swap
  · push Not at hgood
    obtain ⟨y, hyS, hy⟩ := hgood
    rw [wordClass, ChordWord.classOf,
      dif_neg (fun h => hy ((hcount ⟨y, hyS⟩).symm.trans (h.2 _))), map_zero, map_zero]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    have hya : y ≠ a := fun e => hy (e ▸ mem_pairNames.1 ha)
    have hy' : y ∈ wordNames (subst a [] W) := by rw [hsub]; exact Finset.mem_erase.2 ⟨hya, hyS⟩
    rw [wordClass, ChordWord.classOf, dif_neg, map_zero]
    intro h
    refine hy ?_
    have h2 : wordCount (subst a [] W) y = 2 := by
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h.2 ⟨y, hy'⟩)
      rw [count_map_val]
      simp [List.map_map, Function.comp_def]
    simpa [wordCount_subst, hya] using h2
  have hP : pairNames W = S := Finset.filter_true_of_mem hgood
  have hl : ∀ x : {x // x ∈ S}, @List.count _ instBEqOfDecidableEq x (v (.inl 0)) = 2 := fun x => by
    have := (hcount x).trans (hgood x.1 x.2)
    simpa using this
  have hv : ∀ c, v c = v (.inl 0) := fun c => by
    rcases c with c | c
    · rw [Subsingleton.elim c 0]
    · exact c.elim0
  have hW : wordClass R (n + 1) W =
      ChordWord.classOf R (n + 1) fun _ : Skeleton.circle.Component => v (.inl 0) :=
    congrArg (ChordWord.classOf R (n + 1)) (funext hv)
  rw [hP, hW, ← subElem_univ (hcard.trans hn), chordDeletion_subElem_univ _ hl, deletionSum,
    ← Finset.sum_coe_sort S fun a => DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (wordClass R n (subst a [] W))]
  refine Finset.sum_congr rfl fun a _ => ?_
  set J := (Finset.univ : Finset {x // x ∈ S}).erase a
  have hJ : J.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard, hn,
      Nat.add_sub_cancel]
  rw [subElem, ChordDiagram.lof_classOf_congr hJ,
    ← wordClass_map (f := fun x : {x // x ∈ J} => (x.1.1 : ℕ))
      (fun x y h => Subtype.ext (Subtype.ext h))
      (fun _ : Skeleton.circle.Component => subList J (v (.inl 0))) fun x => ⟨.inl 0, ?_⟩]
  · congr 2
    funext c
    rw [subst_nil]
    have hc : (v c).map Subtype.val = W c := by simp [v, List.map_map, Function.comp_def]
    rw [show (fun x : {x // x ∈ J} => (x.1.1 : ℕ)) = Subtype.val ∘ Subtype.val from rfl,
      ← List.map_map, map_subtype_subList, ← hv c]
    show _ = (W c).filter _
    rw [← hc]
    refine Eq.trans ?_ List.filter_map.symm
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    exact decide_eq_decide.2 ⟨fun h e => Finset.ne_of_mem_erase h (Subtype.ext e),
      fun h => Finset.mem_erase.2 ⟨fun e => h (congrArg Subtype.val e), Finset.mem_univ x⟩⟩
  · refine List.mem_filterMap.2 ⟨x.1, ?_, by simp [x.2]⟩
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 x.1.2
    rw [← hv c]
    exact List.mem_map.2 ⟨⟨x.1.1, List.mem_toFinset.1 hc⟩, List.mem_attach _ _, rfl⟩

/-- **Deleting a chord from a resolution.** Only the chords that the diagram had from the start
remain to be deleted. -/
theorem chordDeletion_eval (V : Multiset Triple) :
    ∀ W : Words Skeleton.circle, IsState W V →
      chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) (n + 1)
          (eval R (n + 1) W V)) =
        ∑ a ∈ pairNames W, DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
          (eval R n (subst a [] W) V) := by
  induction hk : Multiset.card V generalizing V with
  | zero =>
    intro W _
    obtain rfl := Multiset.card_eq_zero.1 hk
    simp only [eval_zero]
    exact chordDeletion_wordClass W
  | succ k ih =>
    intro W hS
    classical
    have hV : V ≠ 0 := fun h => by simp [h] at hk
    by_cases hA : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2
    swap
    · rw [eval_of_not_attach hV hA, map_zero, map_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [eval_of_not_attach hV, map_zero]
      rintro ⟨p, ⟨c, hc⟩, h⟩
      refine hA ⟨p, ⟨c, ?_⟩, h⟩
      rw [subst_nil] at hc
      exact (List.mem_filter.1 hc).1
    obtain ⟨⟨⟨a, b, c⟩, V'⟩, hat⟩ := hA
    replace hat : Attach W V (a, b, c) V' := hat
    have hS' := hat.isState hS
    obtain ⟨hWa, hba, hca, -⟩ := hS'.attached (t := (a, b, c)) hat.1
    dsimp only at hWa hba hca
    have hcard : Multiset.card V' = k := by have := hat.card; omega
    set W₁ := subst a [c, b] W
    set W₂ := subst a [b, c] W
    have hS₁ : IsState W₁ V' := hS'.subst_pair hat.1 (List.Perm.refl _)
    have hS₂ : IsState W₂ V' := hS'.subst_pair hat.1 (List.Perm.swap c b [])
    have hP₂ : pairNames W₂ = pairNames W₁ := by
      ext x
      simp only [mem_pairNames, W₁, W₂, wordCount_subst, (List.Perm.swap b c []).count_eq x]
    have hlt : ∀ z, z = b ∨ z = c → wordCount W z ≠ 2 := by
      intro z hz h2
      have h := hS' z
      rw [occ_cons] at h
      simp only [occ, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil,
        beq_iff_eq] at h
      rcases hz with rfl | rfl <;> simp at h <;> omega
    have hT : (pairNames W₁).filter (fun x => ¬(x = b ∨ x = c)) = pairNames W := by
      ext x
      simp only [Finset.mem_filter, mem_pairNames, W₁, wordCount_subst, hWa, one_mul]
      constructor
      · rintro ⟨h, hx⟩
        push Not at hx
        rw [List.count_eq_zero.2 (by simp [hx.1, hx.2]), Nat.add_zero] at h
        by_cases hxa : x = a
        · simp [hxa] at h
        · simpa [hxa] using h
      · intro h
        have hxbc : ¬(x = b ∨ x = c) := fun e => hlt x e h
        have hxa : x ≠ a := fun e => by rw [e, hWa] at h; omega
        refine ⟨?_, hxbc⟩
        push Not at hxbc
        rw [List.count_eq_zero.2 (by simp [hxbc.1, hxbc.2]), if_neg hxa, Nat.add_zero, h]
    have hmid : ∀ x ∈ pairNames W₁, (x = b ∨ x = c) → subst x [] W₁ = subst x [] W₂ := by
      intro x _ hx
      funext i
      simp only [subst, W₁, W₂, List.flatMap_assoc]
      refine List.flatMap_congr fun y _ => ?_
      by_cases hy : y = a
      · rcases hx with hx | hx <;> by_cases hbc : b = c <;> simp [hy, hx, hbc, eq_comm]
      · simp [hy]
    have hout : ∀ x ∈ pairNames W, eval R n (subst x [] W₁) V' - eval R n (subst x [] W₂) V' =
        eval R n (subst x [] W) V := by
      intro x hx
      have h2 := mem_pairNames.1 hx
      have hxa : x ≠ a := fun e => by rw [e, hWa] at h2; omega
      have hxbc : x ≠ b ∧ x ≠ c :=
        ⟨fun e => hlt x (.inl e) h2, fun e => hlt x (.inr e) h2⟩
      have hst : IsState (subst x [] W) V := by
        intro y
        have h := hS y
        have hx0 := hS x
        simp only [occ, wordCount_subst, List.count_nil, mul_zero, add_zero] at h hx0 ⊢
        by_cases hyx : y = x
        · subst hyx
          left
          rw [if_pos rfl]
          omega
        · rw [if_neg hyx]
          exact h
      have hat' : Attach (subst x [] W) V (a, b, c) V' := by
        obtain ⟨⟨i, hi⟩, hrest⟩ := hat
        exact ⟨⟨i, mem_subst_of_ne hi (Ne.symm hxa)⟩, hrest⟩
      rw [eval_eq_step hst hat', step]
      simp only [W₁, W₂,
        subst_comm hxa (l' := [c, b]) (l := []) (by simp [hxbc.1, hxbc.2]) (by simp),
        subst_comm hxa (l' := [b, c]) (l := []) (by simp [hxbc.1, hxbc.2]) (by simp)]
    rw [eval_eq_step hS hat, step, map_sub, map_sub, ih V' hcard W₁ hS₁, ih V' hcard W₂ hS₂, hP₂,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (pairNames W₁) (fun x => x = b ∨ x = c),
      Finset.sum_eq_zero (fun x hx => by
        rw [hmid x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2, sub_self]),
      zero_add, hT]
    exact Finset.sum_congr rfl fun x hx => by rw [← map_sub, hout x hx]

/-- The resolution of a diagram in which no edge joins two points of the circle is killed by
deleting one chord. -/
theorem chordDeletion_resolveDiagram_eq_zero (D : JacobiDiagram Skeleton.circle Empty)
    (h : ∀ p q, D.mate (pointEnd (.inl 0) p) ≠ pointEnd (.inl 0) q) (m : ℕ) :
    chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) m
      (resolveDiagram R m D)) = 0 := by
  cases m with
  | zero =>
    simpa using chordDeletion_iterate_lof 0 (resolveDiagram R 0 D)
  | succ n =>
    have hl := isEdgeLabelling_edgeName D
    rw [resolveDiagram, value, chordDeletion_eval _ _ (isState_of_labelling hl)]
    refine Finset.sum_eq_zero fun x hx => absurd (mem_pairNames.1 hx) ?_
    have hnd : (words D (edgeName D) (.inl 0)).Nodup := by
      refine List.nodup_ofFn.2 fun p q e => ?_
      by_contra hne
      exact h q p (hl.2 (pointEnd (.inl 0) q) (pointEnd (.inl 0) p)
        (fun e' => hne (by simpa [pointEnd] using e')) e)
    have hle := List.nodup_iff_count_le_one.1 hnd x
    simp only [wordCount]
    rw [Fintype.sum_sum_type]
    simp
    omega

end ChordResolution

end Canon.FiniteType
