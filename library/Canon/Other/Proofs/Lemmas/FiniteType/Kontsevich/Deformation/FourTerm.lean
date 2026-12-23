import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.WordRelations

/-!
# The four-term relation of words

Two neighbouring letters with a common arc: commuting the first past the sum of the two ways in
which the second may meet its arcs gives zero.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- The end `e` is the next after `f` on their component. -/
def IsJustAfter (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (e f : Fin m × Bool) : Prop :=
  (endpoints P e).1 = (endpoints P f).1 ∧ (endpoints P f).2 < (endpoints P e).2 ∧
    ∀ g, g ≠ e → g ≠ f → (endpoints P g).1 = (endpoints P f).1 →
      ¬((endpoints P g).2 ∈ Ioo (endpoints P f).2 (endpoints P e).2)

/-- Putting an element in at an index cuts the list there. -/
lemma insertIdx_eq_take_append {α : Type*} (e : α) :
    ∀ (L : List α) (i : ℕ), i ≤ L.length → L.insertIdx i e = L.take i ++ e :: L.drop i
  | L, 0, _ => by simp
  | [], i + 1, h => by simp at h
  | a :: L, i + 1, h => by simp [insertIdx_eq_take_append e L i (by simpa using h)]

variable {P Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} {e f : Fin m × Bool}

/-- The other ends, sorted, are those of any choice that differs only at `e`. -/
lemma filter_sortedEnds (hP : Injective (endpoints P)) (hQ : Injective (endpoints Q))
    (h : ∀ x, x ≠ e → endpoints Q x = endpoints P x) (c : (Skeleton.circles n).Component) :
    (sortedEnds Q c).filter (fun x => decide (x ≠ e)) =
      (sortedEnds P c).filter (fun x => decide (x ≠ e)) := by
  refine List.Perm.eq_of_pairwise (le := fun a b => (endpoints P a).2 < (endpoints P b).2)
    (fun a b _ _ h h' => absurd h (lt_asymm h'))
    (((pairwise_sortedEnds hQ c).filter _).imp_of_mem fun {a b} ha hb hab => ?_)
    ((pairwise_sortedEnds hP c).filter _)
    ((List.perm_ext_iff_of_nodup ((nodup_sortedEnds c).filter _)
      ((nodup_sortedEnds c).filter _)).2 fun x => ?_)
  · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    rwa [h a ha.2, h b hb.2] at hab
  · simp only [List.mem_filter, mem_sortedEnds, decide_eq_true_eq]
    exact and_congr_left fun hx => by rw [h x hx]

/-- The sorted ends when `e` is next after `f`. -/
lemma sortedEnds_eq_insert_after (hQ : Injective (endpoints Q)) (h : IsJustAfter Q e f) {L}
    (hL : (sortedEnds Q (.inl (endpoints Q f).1)).filter (fun x => decide (x ≠ e)) = L) :
    sortedEnds Q (.inl (endpoints Q f).1) = L.insertIdx (L.idxOf f + 1) e ∧ f ∈ L := by
  set c : (Skeleton.circles n).Component := .inl (endpoints Q f).1
  have hmem : ∀ x, x ∈ L ↔ x ≠ e ∧ Sum.inl (endpoints Q x).1 = c := fun x => by
    rw [← hL]; simp [mem_sortedEnds, and_comm]
  have hfe : f ≠ e := fun hh => lt_irrefl _ (hh ▸ h.2.1)
  have hf : f ∈ L := (hmem f).2 ⟨hfe, rfl⟩
  have hi : L.idxOf f < L.length := List.idxOf_lt_length_iff.2 hf
  refine ⟨?_, hf⟩
  have hpw : L.Pairwise fun a b => (endpoints Q a).2 < (endpoints Q b).2 :=
    hL ▸ (pairwise_sortedEnds hQ c).filter _
  rw [insertIdx_eq_take_append e L _ hi]
  have hsplit : L.take (L.idxOf f + 1) = L.take (L.idxOf f) ++ [f] := by
    rw [List.take_succ_eq_append_getElem hi, List.getElem_idxOf]
  have hp := hpw
  rw [← List.take_append_drop (L.idxOf f + 1) L] at hp
  obtain ⟨hp1, hp2, hp3⟩ := List.pairwise_append.1 hp
  have htake : ∀ a ∈ L.take (L.idxOf f + 1), a = f ∨ (endpoints Q a).2 < (endpoints Q f).2 := by
    intro a ha
    rw [hsplit] at ha hp1
    rcases List.mem_append.1 ha with ha | ha
    · exact .inr ((List.pairwise_append.1 hp1).2.2 a ha f (by simp))
    · exact .inl (List.mem_singleton.1 ha)
  refine sortedEnds_eq hQ c (fun x => ?_) (List.pairwise_append.2
    ⟨hp1, List.pairwise_cons.2 ⟨fun b hb => ?_, hp2⟩, fun a ha b hb => ?_⟩)
  · rcases eq_or_ne x e with rfl | hx
    · simp only [List.mem_append, List.mem_cons, true_or, or_true, true_iff]
      exact congrArg Sum.inl h.1
    · rw [List.mem_append, List.mem_cons, or_iff_right_of_imp (a := x = e) (fun h => absurd h hx),
        ← List.mem_append, List.take_append_drop, hmem]
      simp [hx]
  · have hbf := hp3 f (by rw [hsplit]; simp) b hb
    have hbe := ((hmem b).1 (List.mem_of_mem_drop hb))
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · exact h.2.2 b hbe.1 (fun hh => lt_irrefl _ (hh ▸ hbf)) (Sum.inl_injective hbe.2) ⟨hbf, hlt⟩
    · exact hbe.1 (hQ (Prod.ext ((Sum.inl_injective hbe.2).trans h.1.symm) heq))
  · have hae : (endpoints Q a).2 < (endpoints Q e).2 := by
      rcases htake a ha with rfl | hlt
      exacts [h.2.1, hlt.trans h.2.1]
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [hae, hp3 a ha b hb]

/-- The sorted ends when `f` is next after `e`. -/
lemma sortedEnds_eq_insert_before (hQ : Injective (endpoints Q)) (h : IsJustAfter Q f e) {L}
    (hL : (sortedEnds Q (.inl (endpoints Q f).1)).filter (fun x => decide (x ≠ e)) = L) :
    sortedEnds Q (.inl (endpoints Q f).1) = L.insertIdx (L.idxOf f) e ∧ f ∈ L := by
  set c : (Skeleton.circles n).Component := .inl (endpoints Q f).1
  have hmem : ∀ x, x ∈ L ↔ x ≠ e ∧ Sum.inl (endpoints Q x).1 = c := fun x => by
    rw [← hL]; simp [mem_sortedEnds, and_comm]
  have hfe : f ≠ e := fun hh => lt_irrefl _ (hh ▸ h.2.1)
  have hf : f ∈ L := (hmem f).2 ⟨hfe, rfl⟩
  have hi : L.idxOf f < L.length := List.idxOf_lt_length_iff.2 hf
  refine ⟨?_, hf⟩
  have hpw : L.Pairwise fun a b => (endpoints Q a).2 < (endpoints Q b).2 :=
    hL ▸ (pairwise_sortedEnds hQ c).filter _
  rw [insertIdx_eq_take_append e L _ hi.le]
  have hdrop : L.drop (L.idxOf f) = f :: L.drop (L.idxOf f + 1) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf]
  have hp := hpw
  rw [← List.take_append_drop (L.idxOf f) L] at hp
  obtain ⟨hp1, hp2, hp3⟩ := List.pairwise_append.1 hp
  have hefirst : ∀ b ∈ L.drop (L.idxOf f), (endpoints Q e).2 < (endpoints Q b).2 := by
    intro b hb
    rw [hdrop] at hb hp2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.2.1
    · exact h.2.1.trans ((List.pairwise_cons.1 hp2).1 b hb)
  refine sortedEnds_eq hQ c (fun x => ?_) (List.pairwise_append.2
    ⟨hp1, List.pairwise_cons.2 ⟨hefirst, hp2⟩, fun a ha b hb => ?_⟩)
  · rcases eq_or_ne x e with rfl | hx
    · simp only [List.mem_append, List.mem_cons, true_or, or_true, true_iff]
      exact congrArg Sum.inl h.1.symm
    · rw [List.mem_append, List.mem_cons, or_iff_right_of_imp (a := x = e) (fun h => absurd h hx),
        ← List.mem_append, List.take_append_drop, hmem]
      simp [hx]
  · have haf : (endpoints Q a).2 < (endpoints Q f).2 :=
      hp3 a ha f (by rw [hdrop]; simp)
    rcases List.mem_cons.1 hb with rfl | hb
    · have hax := (hmem a).1 (List.mem_of_mem_take ha)
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hlt | heq
      · refine h.2.2 a (fun hh => lt_irrefl _ (hh ▸ haf)) hax.1 ?_ ⟨hlt, haf⟩
        exact (Sum.inl_injective hax.2).trans h.1
      · exact hax.1 (hQ (Prod.ext ((Sum.inl_injective hax.2).trans h.1) heq.symm))
    · exact hp3 a ha b hb

variable (P) in
/-- The data of the relation in which the end `e` travels around the chord `k`. -/
def fourTermData (e : Fin m × Bool) (k : Fin m) (hk : k ≠ e.1) :
    FourTermData (Skeleton.circles n) m where
  word c := ((sortedEnds P c).filter fun x => decide (x ≠ e)).map Prod.fst
  fixedChord := k
  movingChord := e.1
  fixedChord_ne_movingChord := hk
  count_eq b := by
    classical
    have hfull : ∀ c, (((sortedEnds P c).filter fun x => decide (x ≠ e)).map Prod.fst).count b +
        (if Sum.inl (endpoints P e).1 = c then (if e.1 = b then 1 else 0) else 0) =
        ((pairingWord P).word c).count b := fun c => by
      rw [pairingWord_word]
      by_cases hc : Sum.inl (endpoints P e).1 = c
      · have hperm : (sortedEnds P c).Perm
            (e :: (sortedEnds P c).filter fun x => decide (x ≠ e)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_sortedEnds c)
            (List.nodup_cons.2 ⟨by simp, (nodup_sortedEnds c).filter _⟩)).2 fun x => ?_
          rcases eq_or_ne x e with rfl | hx
          · simp [mem_sortedEnds, hc]
          · simp [mem_sortedEnds, hx]
        rw [(hperm.map Prod.fst).count_eq, List.map_cons, List.count_cons, if_pos hc]
        simp
      · rw [if_neg hc, add_zero, List.filter_eq_self.2 fun x hx => ?_]
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hc (mem_sortedEnds.1 hx)
    have := (pairingWord P).count_eq_two b
    simp only [← hfull, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    have hsum : ∀ s : ℕ, s + (if e.1 = b then 1 else 0) = 2 → s = if b = e.1 then 1 else 2 :=
      fun s hs => by
        rcases eq_or_ne e.1 b with hb | hb
        · rw [if_pos hb] at hs; rw [if_pos hb.symm]; omega
        · rw [if_neg hb] at hs; rw [if_neg hb.symm]; omega
    exact hsum _ this

/-- The diagrams with one end just before or just after either end of another chord satisfy the
four-term relation. -/
theorem fourTerm_of_isJustAfter {P₁ P₁' P₂ P₂' : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (h₁ : Injective (endpoints P₁)) (h₁' : Injective (endpoints P₁'))
    (h₂ : Injective (endpoints P₂)) (h₂' : Injective (endpoints P₂'))
    {e : Fin m × Bool} {k : Fin m} (hk : k ≠ e.1)
    (a₁' : ∀ x, x ≠ e → endpoints P₁' x = endpoints P₁ x)
    (a₂ : ∀ x, x ≠ e → endpoints P₂ x = endpoints P₁ x)
    (a₂' : ∀ x, x ≠ e → endpoints P₂' x = endpoints P₁ x)
    (b₁ : IsJustAfter P₁ (k, false) e) (b₁' : IsJustAfter P₁' e (k, false))
    (b₂ : IsJustAfter P₂ (k, true) e) (b₂' : IsJustAfter P₂' e (k, true)) :
    (ChordSpace.ofDiagram ℂ (pairingDiagram P₁') - ChordSpace.ofDiagram ℂ (pairingDiagram P₁)) +
      (ChordSpace.ofDiagram ℂ (pairingDiagram P₂') - ChordSpace.ofDiagram ℂ (pairingDiagram P₂)) =
        0 := by
  classical
  set T := fourTermData P₁ e k hk
  set L := fun c => (sortedEnds P₁ c).filter fun x => decide (x ≠ e)
  have hke : ∀ s, (k, s) ≠ e := fun s h => hk (congrArg Prod.fst h)
  have hLmem : ∀ s, (k, s) ∈ L (.inl (endpoints P₁ (k, s)).1) := fun s => by
    simp [L, mem_sortedEnds, hke s]
  set pos : Bool → Σ c, Fin (T.word c).length := fun s =>
    ⟨.inl (endpoints P₁ (k, s)).1, ⟨(L (.inl (endpoints P₁ (k, s)).1)).idxOf (k, s), by
      show _ < (List.map Prod.fst _).length
      rw [List.length_map]
      exact List.idxOf_lt_length_iff.2 (hLmem s)⟩⟩
  have hfixed : T.fixedEnds = Finset.univ.image pos := by
    ext ⟨c, i⟩
    simp only [FourTermData.fixedEnds, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hget
      have hi : (i : ℕ) < (L c).length := by
        have := i.isLt
        simpa [T, fourTermData, L] using this
      have hfst : ((L c)[(i : ℕ)]).1 = k := by
        rw [List.get_eq_getElem] at hget
        simpa [T, fourTermData, L] using hget
      have hmem := List.getElem_mem hi
      have hc : Sum.inl (endpoints P₁ (L c)[(i : ℕ)]).1 = c :=
        mem_sortedEnds.1 (List.mem_filter.1 hmem).1
      refine ⟨((L c)[(i : ℕ)]).2, ?_⟩
      have hx : (k, ((L c)[(i : ℕ)]).2) = (L c)[(i : ℕ)] := Prod.ext hfst.symm rfl
      generalize hgx : (L c)[(i : ℕ)] = x at hc hx ⊢
      subst hc
      obtain ⟨k', s'⟩ := x
      obtain rfl : k = k' := congrArg Prod.fst hx
      simp only [pos]
      congr 1
      refine Fin.ext ?_
      show (L _).idxOf (k, s') = i
      have := ((nodup_sortedEnds (P := P₁) (.inl (endpoints P₁ (k, s')).1)).filter
        fun x => decide (x ≠ e)).idxOf_getElem _ hi
      change (L _).idxOf (L _)[(i : ℕ)] = i at this
      rwa [hgx] at this
    · rintro ⟨s, hs⟩
      obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hs
      obtain rfl := eq_of_heq hi
      simp [T, fourTermData, L, List.getElem_idxOf]
  have hposinj : Injective pos := fun s t h => by
    have h' := congrArg (fun p : Σ c, Fin (T.word c).length => (p.1, (p.2 : ℕ))) h
    simp only [pos, Prod.mk.injEq, Sum.inl.injEq] at h'
    have hidx := h'.2
    rw [← h'.1] at hidx
    have hmt : (k, t) ∈ L (.inl (endpoints P₁ (k, s)).1) := by rw [h'.1]; exact hLmem t
    exact congrArg Prod.snd ((List.idxOf_inj (hLmem s)).1 hidx)
  have hins : ∀ {Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}, Injective (endpoints Q) →
      (∀ x, x ≠ e → endpoints Q x = endpoints P₁ x) → ∀ (s : Bool) (i : ℕ)
      (hi : i ≤ (T.word (pos s).1).length),
      sortedEnds Q (pos s).1 = (L (pos s).1).insertIdx i e → e ∈ sortedEnds Q (pos s).1 →
      pairingDiagram Q = .mk (T.insertWord (pos s).1 i hi) := by
    intro Q hQ hag s i hi hlist he
    refine congrArg ChordDiagram.mk (ChordWord.ext (funext fun c => ?_))
    rw [pairingWord_word]
    simp only [FourTermData.insertWord]
    rcases eq_or_ne c (pos s).1 with rfl | hc
    · rw [update_self, hlist]
      exact List.map_insertIdx ..
    · rw [update_of_ne hc]
      show _ = (L c).map Prod.fst
      rw [show L c = sortedEnds Q c from ?_]
      show List.filter (fun x => decide (x ≠ e)) (sortedEnds P₁ c) = _
      rw [← filter_sortedEnds h₁ hQ hag c]
      refine List.filter_eq_self.2 fun x hx => ?_
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hc ((mem_sortedEnds.1 hx).symm.trans (mem_sortedEnds.1 he))
  have hafter : ∀ {Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}, Injective (endpoints Q) →
      (∀ x, x ≠ e → endpoints Q x = endpoints P₁ x) → ∀ s, IsJustAfter Q e (k, s) →
      pairingDiagram Q = T.insertAfter (pos s) := by
    intro Q hQ hag s hb
    have hc : (pos s).1 = .inl (endpoints Q (k, s)).1 := by simp [pos, hag _ (hke s)]
    obtain ⟨hl, -⟩ := sortedEnds_eq_insert_after hQ hb (L := L (pos s).1)
      (by rw [← hc]; exact filter_sortedEnds h₁ hQ hag _)
    rw [← hc] at hl
    exact hins hQ hag s _ (pos s).2.isLt hl (mem_sortedEnds.2 (by rw [hc, hb.1]))
  have hbefore : ∀ {Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}, Injective (endpoints Q) →
      (∀ x, x ≠ e → endpoints Q x = endpoints P₁ x) → ∀ s, IsJustAfter Q (k, s) e →
      pairingDiagram Q = T.insertBefore (pos s) := by
    intro Q hQ hag s hb
    have hc : (pos s).1 = .inl (endpoints Q (k, s)).1 := by simp [pos, hag _ (hke s)]
    obtain ⟨hl, -⟩ := sortedEnds_eq_insert_before hQ hb (L := L (pos s).1)
      (by rw [← hc]; exact filter_sortedEnds h₁ hQ hag _)
    rw [← hc] at hl
    exact hins hQ hag s _ (pos s).2.isLt.le hl (mem_sortedEnds.2 (by rw [hc, hb.1]))
  have h := ChordSpace.satisfiesFourTerm_ofDiagram (R := ℂ) T
  rw [hfixed, Finset.sum_image fun x _ y _ hxy => hposinj hxy, Fintype.sum_bool] at h
  rw [hafter h₁' a₁' false b₁', hbefore h₁ (fun _ _ => rfl) false b₁,
    hafter h₂' a₂' true b₂', hbefore h₂ a₂ true b₂, add_comm]
  exact h

namespace Mesh

variable {M : Mesh n} {up : M.Arc → Prop} {A : Fin m × Bool → M.Arc}

/-- Two ends with neighbouring heights on one arc are neighbours on the component. -/
lemma isJustAfter_levelPairing {x : Fin m × Bool → ℝ} (hAf : A f = A e) (hx : x f < x e)
    (hn : ∀ g, g ≠ e → g ≠ f → A g = A e → ¬(x g ∈ Ioo (x f) (x e))) :
    (up (A e) → IsJustAfter (M.levelPairing up A x) e f) ∧
      (¬up (A e) → IsJustAfter (M.levelPairing up A x) f e) := by
  have key : ∀ g, g ≠ e → g ≠ f → (endpoints (M.levelPairing up A x) g).1 = (A e).1 →
      ∀ lo hi, (lo = e ∨ lo = f) → (hi = e ∨ hi = f) →
        (endpoints (M.levelPairing up A x) g).2 ∈ Ioo (endpoints (M.levelPairing up A x) lo).2
          (endpoints (M.levelPairing up A x) hi).2 → False := by
    intro g hge hgf hc lo hi hlo hhi hmem
    rw [endpoints_levelPairing, endpoints_levelPairing, endpoints_levelPairing] at hmem
    rw [endpoints_levelPairing] at hc
    have hlo' : A lo = A e := by rcases hlo with rfl | rfl; exacts [rfl, hAf]
    have hhi' : A hi = A e := by rcases hhi with rfl | rfl; exacts [rfl, hAf]
    rw [hlo', hhi'] at hmem
    have hg : A g = A e := by
      generalize A g = p at hc hmem ⊢
      generalize A e = q at hc hmem ⊢
      obtain ⟨i, k⟩ := p
      obtain ⟨i', l⟩ := q
      obtain rfl : i = i' := hc
      rcases levelPoint_lt_levelPoint hmem.1 with h1 | ⟨rfl, -⟩
      · rcases levelPoint_lt_levelPoint hmem.2 with h2 | ⟨rfl, -⟩
        · exact absurd h1 h2.not_gt
        · rfl
      · rfl
    rw [hg, mem_Ioo, levelPoint_lt_iff, levelPoint_lt_iff] at hmem
    refine hn g hge hgf hg ?_
    rcases hlo with rfl | rfl <;> rcases hhi with rfl | rfl <;> rcases hmem with
      ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> first
      | exact absurd h1 h3
      | exact absurd h3 h1
      | exact ⟨h2, h4⟩
      | exact ⟨h4, h2⟩
      | exact absurd (h2.trans h4) (by linarith)
      | exact absurd (h4.trans h2) (by linarith)
  have h0 : ∀ g, (g = e ∨ g = f) → (endpoints (M.levelPairing up A x) g).1 = (A e).1 := by
    rintro g (rfl | rfl) <;> rw [endpoints_levelPairing]
    · rfl
    · rw [hAf]; rfl
  refine ⟨fun hu => ⟨(h0 e (.inl rfl)).trans (h0 f (.inr rfl)).symm, ?_, fun g hge hgf hc hmem =>
      key g hge hgf (hc.trans (h0 f (.inr rfl))) f e (.inr rfl) (.inl rfl) hmem⟩,
    fun hu => ⟨(h0 f (.inr rfl)).trans (h0 e (.inl rfl)).symm, ?_, fun g hgf hge hc hmem =>
      key g hge hgf (hc.trans (h0 e (.inl rfl))) e f (.inl rfl) (.inr rfl) hmem⟩⟩ <;>
    rw [endpoints_levelPairing, endpoints_levelPairing, hAf]
  · exact (M.levelPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hx⟩)
  · exact (M.levelPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hx⟩)

/-- Of two neighbouring letters the end `e` of the lower may be put half a step below or above the
level of the upper, the latter drawing the letters interchanged, when the other end of the lower
letter is not on the arcs of the upper. -/
lemma pairingDiagram_halfStep (hA : ∀ i, A (i, false) ≠ A (i, true)) {j k : Fin m} {s : Bool}
    (hjk : (k : ℕ) = j + 1) (hd : ∀ s', A (k, !s) ≠ A (j, s')) :
    pairingDiagram (M.levelPairing up A wordHeight) =
        pairingDiagram (M.levelPairing up A (update wordHeight (k, s) (-(j : ℝ) - 1 / 2))) ∧
      pairingDiagram (M.levelPairing up (fun e => A (Equiv.swap j k e.1, e.2)) wordHeight) =
        pairingDiagram (M.levelPairing up A (update wordHeight (k, s) (-(j : ℝ) + 1 / 2))) := by
  have hkR : ((k : ℕ) : ℝ) = (j : ℕ) + 1 := by exact_mod_cast hjk
  constructor
  · refine levelPairing_congr (separated_wordHeight hA) 1 (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) fun e e' ha hlt => ?_
    simp only [Equiv.refl_apply, update_apply]
    simp only [wordHeight, neg_lt_neg_iff, Nat.cast_lt] at hlt
    split_ifs with h1 h2 h2
    · subst h1; subst h2; exact absurd hlt (lt_irrefl _)
    · subst h1
      show -((j : ℕ) : ℝ) - 1 / 2 < -((e'.1 : ℕ) : ℝ)
      have : ((e'.1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) :=
        Nat.cast_le.2 (by have := hjk ▸ hlt; omega)
      linarith
    · subst h2
      show -((e.1 : ℕ) : ℝ) < _
      have : ((k : ℕ) : ℝ) + 1 ≤ ((e.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · simpa [wordHeight] using hlt
  · refine levelPairing_congr (separated_wordHeight fun i => hA _) (Equiv.swap j k)
      ((Equiv.swap j k).prodCongr (Equiv.refl Bool)) (fun e => rfl) (fun e => ?_) ?_
    · obtain ⟨i, u⟩ := e
      simp
    rintro ⟨i, u⟩ ⟨i', u'⟩ ha hlt
    simp only [wordHeight, neg_lt_neg_iff, Nat.cast_lt] at hlt
    show update wordHeight (k, s) _ (Equiv.swap j k i, u) <
      update wordHeight (k, s) _ (Equiv.swap j k i', u')
    have hsep : ¬(i' = j ∧ i = k ∧ u' = !s) := by
      rintro ⟨rfl, rfl, rfl⟩
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha
      exact hd u ha.symm
    simp only [update_apply, Prod.mk.injEq]
    have hswap : ∀ l, Equiv.swap j k l = k ↔ l = j := fun l => by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [hswap]
    split_ifs with h1 h2 h2
    · rw [h1.1, h2.1] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [h1.1] at hlt
      show -((j : ℕ) : ℝ) + 1 / 2 < -((Equiv.swap j k i' : ℕ) : ℝ)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
      have : ((i' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · rw [h2.1] at hlt
      show -((Equiv.swap j k i : ℕ) : ℝ) < -((j : ℕ) : ℝ) + 1 / 2
      have : ((j : ℕ) : ℝ) ≤ ((Equiv.swap j k i : ℕ) : ℝ) := Nat.cast_le.2 <| by
        rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      linarith
    · have hne : ¬(i' = j ∧ i = k) := fun h => hsep ⟨h.1, h.2, by
        cases u' <;> cases s <;> simp_all⟩
      simp only [wordHeight, neg_lt_neg_iff, Nat.cast_lt, Equiv.swap_apply_def]
      simp only [Fin.ext_iff] at hne ⊢
      split_ifs <;> omega

/-- Two neighbouring letters with a common arc `a`, the first between `a` and `b`, the second
between `a` and a third arc: commuting the first past the sum of the second and of its copy at `b`
gives zero. -/
theorem arcsClass_fourTerm (hA : ∀ i, A (i, false) ≠ A (i, true)) {j k : Fin m}
    (hjk : (k : ℕ) = j + 1) (hfirst : A (k, false) = A (j, false))
    (hd : ∀ s, A (k, true) ≠ A (j, s)) :
    (M.arcsClass up A - M.arcsClass up (fun e => A (Equiv.swap j k e.1, e.2))) +
      (M.arcsClass up (update A (k, false) (A (j, true))) -
        M.arcsClass up fun e => update A (k, false) (A (j, true)) (Equiv.swap j k e.1, e.2)) = 0 :=
            by
  classical
  set B := update A (k, false) (A (j, true))
  have hkj : k ≠ j := fun h => by simp [h] at hjk
  have hBo : ∀ x, x ≠ (k, false) → B x = A x := fun x hx => update_of_ne hx ..
  have hBk : B (k, false) = A (j, true) := update_self ..
  have hB : ∀ i, B (i, false) ≠ B (i, true) := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · rw [hBk, hBo _ (by simp)]; exact (hd true).symm
    · rw [hBo _ (by simp [hi]), hBo _ (by simp)]; exact hA i
  have hdB : ∀ s', B (k, !false) ≠ B (j, s') := fun s' => by
    rw [hBo _ (by simp), hBo _ (by simp [hkj.symm])]; exact hd s'
  have hkR : ((k : ℕ) : ℝ) = (j : ℕ) + 1 := by exact_mod_cast hjk
  set lo := update (wordHeight (m := m)) (k, false) (-(j : ℝ) - 1 / 2)
  set hi := update (wordHeight (m := m)) (k, false) (-(j : ℝ) + 1 / 2)
  obtain ⟨eA, eA'⟩ := pairingDiagram_halfStep (up := up) (s := false) hA hjk hd
  obtain ⟨eB, eB'⟩ := pairingDiagram_halfStep (up := up) (s := false) hB hjk hdB
  have hint : ∀ (g : Fin m × Bool), g ≠ (k, false) → ∀ y : ℝ, (y = -(j : ℝ) - 1 / 2 ∨
      y = -(j : ℝ) + 1 / 2) → wordHeight g ≠ y := by
    rintro ⟨i, u⟩ - y hy heq
    simp only [wordHeight] at heq
    rcases hy with rfl | rfl
    · have h1 : ((i : ℕ) : ℝ) * 2 = ((j : ℕ) : ℝ) * 2 + 1 := by linarith
      have h2 : (i : ℕ) * 2 = (j : ℕ) * 2 + 1 := by exact_mod_cast h1
      omega
    · have h1 : ((i : ℕ) : ℝ) * 2 + 1 = ((j : ℕ) : ℝ) * 2 := by linarith
      have h2 : (i : ℕ) * 2 + 1 = (j : ℕ) * 2 := by exact_mod_cast h1
      omega
  have hsep : ∀ (C : Fin m × Bool → M.Arc), (∀ i, C (i, false) ≠ C (i, true)) → ∀ y : ℝ,
      (y = -(j : ℝ) - 1 / 2 ∨ y = -(j : ℝ) + 1 / 2) →
      M.Separated C (update wordHeight (k, false) y) := by
    intro C hC y hy e e' hc hxx
    rcases eq_or_ne e (k, false) with rfl | he <;> rcases eq_or_ne e' (k, false) with rfl | he'
    · rfl
    · rw [update_self, update_of_ne he'] at hxx
      exact absurd hxx.symm (hint e' he' y hy)
    · rw [update_self, update_of_ne he] at hxx
      exact absurd hxx (hint e he y hy)
    · rw [update_of_ne he, update_of_ne he'] at hxx
      exact separated_wordHeight hC e e' hc hxx
  have hnone : ∀ g : Fin m × Bool, g ≠ (k, false) →
      ¬(wordHeight g ∈ Ioo (-(j : ℝ) - 1 / 2) (-(j : ℝ))) ∧
        ¬(wordHeight g ∈ Ioo (-(j : ℝ)) (-(j : ℝ) + 1 / 2)) := by
    rintro ⟨i, u⟩ -
    constructor <;> rintro ⟨h1, h2⟩ <;> simp only [wordHeight] at h1 h2
    · have h3 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
      have h4 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by linarith
      norm_cast at h3 h4; omega
    · have h3 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by linarith
      have h4 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith
      norm_cast at h3 h4; omega
  -- the neighbours on the arc of either end of the upper letter
  have hadj : ∀ (C : Fin m × Bool → M.Arc) (s : Bool), C (k, false) = C (j, s) →
      (up (C (j, s)) → IsJustAfter (M.levelPairing up C lo) (j, s) (k, false) ∧
          IsJustAfter (M.levelPairing up C hi) (k, false) (j, s)) ∧
      (¬up (C (j, s)) → IsJustAfter (M.levelPairing up C lo) (k, false) (j, s) ∧
          IsJustAfter (M.levelPairing up C hi) (j, s) (k, false)) := by
    intro C s hC
    have hjs : ((j, s) : Fin m × Bool) ≠ (k, false) := by simp [hkj.symm]
    have hlo := isJustAfter_levelPairing (up := up) (A := C) (e := (j, s)) (f := (k, false))
      (x := lo) hC (by simp [lo, update_of_ne hjs, wordHeight]) fun g _ hg _ hmem => (hnone g hg).1
        (by simpa [lo, update_of_ne hg, update_of_ne hjs, wordHeight] using hmem)
    have hhi := isJustAfter_levelPairing (up := up) (A := C) (e := (k, false)) (f := (j, s))
      (x := hi) hC.symm (by simp [hi, update_of_ne hjs, wordHeight]) fun g hg _ _ hmem =>
        (hnone g hg).2
        (by simpa [hi, update_of_ne hg, update_of_ne hjs, wordHeight] using hmem)
    rw [hC] at hhi
    exact ⟨fun hu => ⟨hlo.1 hu, hhi.1 hu⟩, fun hu => ⟨hlo.2 hu, hhi.2 hu⟩⟩
  -- the diagrams with the moving end after and before the two ends of the upper letter
  let aftA := if up (A (j, false)) then hi else lo
  let befA := if up (A (j, false)) then lo else hi
  let aftB := if up (A (j, true)) then hi else lo
  let befB := if up (A (j, true)) then lo else hi
  have hBj : B (k, false) = B (j, true) := by rw [hBk, hBo _ (by simp [hkj.symm])]
  have hupB : up (B (j, true)) ↔ up (A (j, true)) := by rw [hBo _ (by simp [hkj.symm])]
  have hval : ∀ x ∈ [aftA, befA, aftB, befB], (x = lo ∨ x = hi) := by
    simp only [aftA, befA, aftB, befB, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;> split_ifs <;> simp
  have hsep' : ∀ (C : Fin m × Bool → M.Arc), (∀ i, C (i, false) ≠ C (i, true)) →
      ∀ x ∈ [aftA, befA, aftB, befB], M.Separated C x := fun C hC x hx => by
    rcases hval x hx with rfl | rfl
    exacts [hsep C hC _ (.inl rfl), hsep C hC _ (.inr rfl)]
  have hoff : ∀ (C : Fin m × Bool → M.Arc), (∀ x, x ≠ (k, false) → C x = A x) →
      ∀ x ∈ [aftA, befA, aftB, befB], ∀ g, g ≠ (k, false) →
        endpoints (M.levelPairing up C x) g = endpoints (M.levelPairing up A befA) g := by
    intro C hC x hx g hg
    rw [endpoints_levelPairing, endpoints_levelPairing, hC g hg]
    congr 1
    rcases hval x hx with rfl | rfl <;> rcases hval befA (by simp) with h | h <;>
      simp [h, lo, hi, update_of_ne hg]
  have h4 := fourTerm_of_isJustAfter (P₁ := M.levelPairing up A befA)
    (P₁' := M.levelPairing up A aftA) (P₂ := M.levelPairing up B befB)
    (P₂' := M.levelPairing up B aftB) (e := (k, false)) (k := j)
    (levelPairing_injective (hsep' A hA befA (by simp)))
    (levelPairing_injective (hsep' A hA aftA (by simp)))
    (levelPairing_injective (hsep' B hB befB (by simp)))
    (levelPairing_injective (hsep' B hB aftB (by simp))) hkj.symm
    (hoff A (fun _ _ => rfl) aftA (by simp)) (hoff B hBo befB (by simp)) (hoff B hBo aftB (by simp))
    (by
      by_cases hu : up (A (j, false))
      · simpa [befA, hu] using ((hadj A false hfirst).1 hu).1
      · simpa [befA, hu] using ((hadj A false hfirst).2 hu).2)
    (by
      by_cases hu : up (A (j, false))
      · simpa [aftA, hu] using ((hadj A false hfirst).1 hu).2
      · simpa [aftA, hu] using ((hadj A false hfirst).2 hu).1)
    (by
      by_cases hu : up (A (j, true))
      · simpa [befB, hu] using ((hadj B true hBj).1 (hupB.2 hu)).1
      · simpa [befB, hu] using ((hadj B true hBj).2 (mt hupB.1 hu)).2)
    (by
      by_cases hu : up (A (j, true))
      · simpa [aftB, hu] using ((hadj B true hBj).1 (hupB.2 hu)).2
      · simpa [aftB, hu] using ((hadj B true hBj).2 (mt hupB.1 hu)).1)
  -- the signs
  set c := fun (C : Fin m × Bool → M.Arc) => ∏ i, M.arcSign up (C (i, false)) * M.arcSign up
      (C (i, true))
  have hswap : ∀ C : Fin m × Bool → M.Arc, c (fun e => C (Equiv.swap j k e.1, e.2)) = c C :=
    fun C => Equiv.prod_comp (Equiv.swap j k)
      fun i => M.arcSign up (C (i, false)) * M.arcSign up (C (i, true))
  have hcB : c B * M.arcSign up (A (j, false)) = c A * M.arcSign up (A (j, true)) := by
    have hrest : ∀ i ∈ Finset.univ.erase k,
        M.arcSign up (B (i, false)) * M.arcSign up (B (i, true)) =
          M.arcSign up (A (i, false)) * M.arcSign up (A (i, true)) := fun i hi => by
      rw [hBo _ (by simp [Finset.ne_of_mem_erase hi]), hBo _ (by simp)]
    simp only [c]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_congr rfl hrest,
      ← Finset.mul_prod_erase _ (fun i => M.arcSign up (A (i, false)) * M.arcSign up (A (i, true)))
        (Finset.mem_univ k), hBk, hBo (k, true) (by simp), hfirst]
    ring
  have hsq : ∀ b : M.Arc, M.arcSign up b * M.arcSign up b = 1 := fun b => by
    by_cases hb : up b <;> simp [arcSign, hb]
  have hsub : ∀ (C : Fin m × Bool → M.Arc) (b : M.Arc) (aft bef : Fin m × Bool → ℝ),
      aft = (if up b then hi else lo) → bef = (if up b then lo else hi) →
      pairingDiagram (M.levelPairing up C wordHeight) = pairingDiagram (M.levelPairing up C lo) →
      pairingDiagram (M.levelPairing up (fun e => C (Equiv.swap j k e.1, e.2)) wordHeight) =
        pairingDiagram (M.levelPairing up C hi) →
      M.arcsClass up C - M.arcsClass up (fun e => C (Equiv.swap j k e.1, e.2)) =
        (-(M.arcSign up b) * c C) • (ChordSpace.ofDiagram ℂ
            (pairingDiagram (M.levelPairing up C aft))
          - ChordSpace.ofDiagram ℂ (pairingDiagram (M.levelPairing up C bef))) := by
    intro C b aft bef ha hb hl hh
    rw [arcsClass, arcsClass, show (∏ i, M.arcSign up (C (Equiv.swap j k i, false)) *
      M.arcSign up (C (Equiv.swap j k i, true))) = c C from hswap C, hl, hh, ← smul_sub]
    subst ha hb
    by_cases hu : up b <;> simp [arcSign, hu, sub_eq_add_neg, add_comm, c]
  have e1 := hsub A (A (j, false)) aftA befA rfl rfl eA eA'
  have e2 := hsub B (A (j, true)) aftB befB rfl rfl eB eB'
  rw [e1, e2]
  have hsc : -(M.arcSign up (A (j, true))) * c B = -(M.arcSign up (A (j, false))) * c A := by
    have h1 := hsq (A (j, true))
    have h2 := hsq (A (j, false))
    linear_combination (-(M.arcSign up (A (j, true))) * M.arcSign up (A (j, false))) * hcB +
      (M.arcSign up (A (j, true)) * c B) * h2 - (M.arcSign up (A (j, false)) * c A) * h1
  rw [hsc, ← smul_add]
  rw [h4, smul_zero]

end Mesh

end Canon.Kontsevich
