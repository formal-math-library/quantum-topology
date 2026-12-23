import Canon.Lemmas.WFoam.Numbering.DiscSplit

/-!
# A renumbering of the vertices and the caps is a symmetry of the congruence of foams

The relations of a foam with the disc unzips generate the same congruence as without them
(`WFoamB.cong_foamAux_iff`, `WFoamB.cong_ofoamAux_iff`), since the disc unzip respects the
latter. Hence every permutation of the numbers of the vertices and of the caps carries congruent
foams to congruent foams (`WFoamB.Cong.permute_foamAux`, `WFoamB.Cong.permute_ofoamAux`): for
the relations of `wTF` and of `wTFo`, and for those of their skeleta.
-/

namespace WFoamB

open Diagram

variable {M : Diagram Bool → Diagram Bool → Prop}

/-- A congruence is contained in another one that its operations respect. -/
theorem Cong.of_respects {κ κ' : Type} {u : κ → Diagram Bool → Diagram Bool}
    {u' : κ' → Diagram Bool → Diagram Bool} (hM : IsMoves M)
    (hu : ∀ (i : κ) (a : Diagram Bool), a.Valid → (u i a).Valid)
    (hp : ∀ (i : κ) (a b : Diagram Bool), a.Valid → b.Valid → ParityEq a b →
      ParityEq (u i a) (u i b))
    (hr : ∀ (i : κ) (a b : Diagram Bool), a.Valid → b.Valid → ParityEq a b → Cong M u' a b →
      Cong M u' (u i a) (u i b))
    {a b : Diagram Bool} (h : Cong M u a b) : Cong M u' a b := by
  let r : Diagram Bool → Diagram Bool → Prop := fun a b =>
    a = b ∨ (a.Valid ∧ b.Valid ∧ ParityEq a b ∧ Cong M u' a b)
  have hpr : ∀ {a b : Diagram Bool}, r a b → a.proper.Valid ∧ b.proper.Valid ∧
      ParityEq a.proper b.proper ∧ Cong M u' a.proper b.proper := by
    rintro a b (rfl | h)
    · exact ⟨valid_proper a, valid_proper a, .refl _, Cong.refl _ _ _⟩
    · rw [proper_of_valid h.1, proper_of_valid h.2.1]
      exact h
  have key : r a b := by
    refine h r ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      (fun a b hab => Or.inr ⟨(hM.valid a b hab).1, (hM.valid a b hab).2.1,
        (hM.valid a b hab).2.2, Cong.of _ _ hab⟩) ?_ ?_ ?_
    · rintro a b (rfl | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, h3.symm, h4.symm M u'⟩
    · rintro a b c (rfl | h) (rfl | h')
      · exact Or.inl rfl
      · exact Or.inr h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans M u' h'.2.2.2⟩
    · intro a a' b b' h h'
      obtain ⟨va, va', p, c⟩ := hpr h
      obtain ⟨vb, vb', p', c'⟩ := hpr h'
      exact Or.inr ⟨va.juxt vb, va'.juxt vb', p.juxt va.1 va'.1 p',
        Cong.juxt_of_valid va va' vb vb' c c'⟩
    · intro ins out D a b h
      obtain ⟨va, vb, p, c⟩ := hpr h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (va.rewire D), if_pos (vb.rewire D)]
      exact ⟨va.rewire D, vb.rewire D, p.rewire D va vb,
        Cong.rewire_of_valid D va vb (va.rewire D) (vb.rewire D) c⟩
    · intro i a b h
      obtain ⟨va, vb, p, c⟩ := hpr h
      refine Or.inr ?_
      unfold properOp
      rw [if_pos (hu i _ va), if_pos (hu i _ vb)]
      exact ⟨hu i _ va, hu i _ vb, hp i _ _ va vb p, hr i _ _ va vb p c⟩
  rcases key with rfl | h
  · exact Cong.refl _ _ _
  · exact h.2.2.2

section Dispatch

variable {o : Bool} {a b : Diagram Bool}

/-- The reversal of an edge respects the congruence without disc unzips. -/
theorem EdgeCong.switchEdge (ha : a.Valid) (hb : b.Valid) (h : EdgeCong M o a b) (ε : End) :
    EdgeCong M o (WFoamB.switchEdge ε a) (WFoamB.switchEdge ε b) :=
  Cong.aux_of_valid (u := WFoamB.edgeAux o) (Sum.inl (Sum.inl ε)) ha hb
    ((valid_switchEdge _ _).2 ha) ((valid_switchEdge _ _).2 hb) h

/-- The unzip of an edge between two vertices respects the congruence without disc unzips. -/
theorem EdgeCong.unzip (ha : a.Valid) (hb : b.Valid) (hp : ParityEq a b) (h : EdgeCong M o a b)
    (ε : End) : EdgeCong M o (WFoamB.unzip ε a) (WFoamB.unzip ε b) := by
  have step : ∀ v, EdgeCong M o (WFoamB.edgeUnzipFrom v a) (WFoamB.edgeUnzipFrom v b) := fun v =>
    Cong.aux_of_valid (u := WFoamB.edgeAux o) (Sum.inl (Sum.inr (Sum.inl v))) ha hb
      (valid_edgeUnzipFrom ha v) (valid_edgeUnzipFrom hb v) h
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · rw [unzip_of_ne fun v hv => hε ⟨v, hv⟩, unzip_of_ne fun v hv => hε ⟨v, hv⟩]
    exact h
  obtain ⟨v, rfl⟩ := hε
  have hF := hp.strandFrom_map ha.1 (End.leg v 0)
  have hI := hp.strandInto_map ha.1 (End.leg v 0)
  rcases hfa : a.strandFrom (End.leg v 0) with _ | sa <;>
    rcases hfb : b.strandFrom (End.leg v 0) with _ | sb
  rotate_left
  · rw [hfa, hfb] at hF; cases hF
  · rw [hfa, hfb] at hF; cases hF
  · rw [unzip_of_from hfa, unzip_of_from hfb]
    exact step v
  rcases hia : a.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩ <;>
    rcases hib : b.strandInto (End.leg v 0) with _ | ⟨x', w', e'⟩
  · rw [unzip_of_into_not_leg hfa (fun t ht => by rw [hia] at ht; cases ht),
      unzip_of_into_not_leg hfb (fun t ht => by rw [hib] at ht; cases ht)]
    exact h
  · rw [hia, hib] at hI; cases hI
  · rw [hia, hib] at hI; cases hI
  rw [hia, hib] at hI
  obtain rfl : x = x' := congrArg Prod.fst (Option.some.inj hI)
  by_cases hx : ∃ v' l', x = End.leg v' l'
  · obtain ⟨v', l', rfl⟩ := hx
    rw [unzip_of_into_leg hfa hia, unzip_of_into_leg hfb hib]
    split_ifs
    · exact step v'
    · exact h
  · rw [unzip_of_into_not_leg hfa fun t ht v' l' hx' => hx ⟨v', l', by
        rw [hia] at ht; cases ht; exact hx'⟩,
      unzip_of_into_not_leg hfb fun t ht v' l' hx' => hx ⟨v', l', by
        rw [hib] at ht; cases ht; exact hx'⟩]
    exact h

/-- The disc unzip at an end respects the congruence without disc unzips. -/
theorem EdgeCong.discUnzip (hM : IsMoves M) (hS : SplitSteps M o) (ha : a.Valid) (hb : b.Valid)
    (hp : ParityEq a b) (h : EdgeCong M o a b) (ε : End) :
    EdgeCong M o (WFoamB.discUnzip ε a) (WFoamB.discUnzip ε b) := by
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · rw [discUnzip_of_ne fun v hv => hε ⟨v, hv⟩, discUnzip_of_ne fun v hv => hε ⟨v, hv⟩]
    exact h
  obtain ⟨v, rfl⟩ := hε
  have hF := hp.strandFrom_map ha.1 (End.leg v 0)
  have hI := hp.strandInto_map ha.1 (End.leg v 0)
  rcases hfa : a.strandFrom (End.leg v 0) with _ | sa <;>
    rcases hfb : b.strandFrom (End.leg v 0) with _ | sb
  rotate_left
  · rw [hfa, hfb] at hF; cases hF
  · rw [hfa, hfb] at hF; cases hF
  · rw [discUnzip_of_from hfa, discUnzip_of_from hfb]
    exact EdgeCong.discUnzipFrom hM hS ha hb h v
  rcases hia : a.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩ <;>
    rcases hib : b.strandInto (End.leg v 0) with _ | ⟨x', w', e'⟩
  · rw [discUnzip_of_into_not_cap hfa (fun t ht => by rw [hia] at ht; cases ht),
      discUnzip_of_into_not_cap hfb (fun t ht => by rw [hib] at ht; cases ht)]
    exact h
  · rw [hia, hib] at hI; cases hI
  · rw [hia, hib] at hI; cases hI
  rw [hia, hib] at hI
  obtain rfl : x = x' := congrArg Prod.fst (Option.some.inj hI)
  by_cases hx : ∃ c, x = End.cap c
  swap
  · rw [discUnzip_of_into_not_cap hfa fun t ht c hx' => hx ⟨c, by
        rw [hia] at ht; cases ht; exact hx'⟩,
      discUnzip_of_into_not_cap hfb fun t ht c hx' => hx ⟨c, by
        rw [hib] at ht; cases ht; exact hx'⟩]
    exact h
  obtain ⟨c, rfl⟩ := hx
  have sv : ∀ {x : Diagram Bool} (ε : End), x.Valid → (WFoamB.switchEdge ε x).Valid :=
    fun ε hx => (valid_switchEdge ε _).2 hx
  have h₁ := EdgeCong.switchEdge (sv _ (sv _ ha)) (sv _ (sv _ hb))
    (EdgeCong.switchEdge (sv _ ha) (sv _ hb) (EdgeCong.switchEdge ha hb h (End.leg v 0))
      (End.leg v 1)) (End.leg v 2)
  have p₁ := parityEq_switchEdge (sv _ (sv _ ha)).1 (sv _ (sv _ hb)).1
    (parityEq_switchEdge (sv _ ha).1 (sv _ hb).1 (parityEq_switchEdge ha.1 hb.1 hp (End.leg v 0))
      (End.leg v 1)) (End.leg v 2)
  have va₁ := sv (End.leg v 2) (sv (End.leg v 1) (sv (End.leg v 0) ha))
  have vb₁ := sv (End.leg v 2) (sv (End.leg v 1) (sv (End.leg v 0) hb))
  rw [discUnzip_of_into_cap hfa hia, discUnzip_of_into_cap hfb hib]
  have hiff := p₁.discUnzippable_iff va₁.1 vb₁.1 v c
  by_cases hc : DiscUnzippable v c (WFoamB.switchEdge (End.leg v 2)
      (WFoamB.switchEdge (End.leg v 1) (WFoamB.switchEdge (End.leg v 0) a)))
  · rw [if_pos hc, if_pos (hiff.1 hc), ← hp.2.2.1]
    have va₂ := valid_discUnzipFrom va₁ v
    have vb₂ := valid_discUnzipFrom vb₁ v
    exact EdgeCong.switchEdge (sv _ va₂) (sv _ vb₂) (EdgeCong.switchEdge va₂ vb₂
      (EdgeCong.discUnzipFrom hM hS va₁ vb₁ h₁ v) _) _
  · rw [if_neg hc, if_neg fun h' => hc (hiff.2 h')]
    exact h

/-- The unzip of either sort respects the congruence without disc unzips. -/
theorem EdgeCong.unzipAt (hM : IsMoves M) (hS : SplitSteps M o) (ha : a.Valid) (hb : b.Valid)
    (hp : ParityEq a b) (h : EdgeCong M o a b) (ε : End) :
    EdgeCong M o (WFoamB.unzipAt ε a) (WFoamB.unzipAt ε b) := by
  have hu := parityEq_unzip ha.1 hb.1 hp ε
  have key : WFoamB.unzip ε a = a ↔ WFoamB.unzip ε b = b := by
    constructor
    · intro e
      rcases unzip_eq_or_lt hb.1 ε with e' | lt
      · exact e'
      · have h1 := hu.2.1
        rw [e] at h1
        have h2 := hp.2.1
        omega
    · intro e
      rcases unzip_eq_or_lt ha.1 ε with e' | lt
      · exact e'
      · have h1 := hu.2.1
        rw [e] at h1
        have h2 := hp.2.1
        omega
  unfold WFoamB.unzipAt
  by_cases e : WFoamB.unzip ε a = a
  · rw [if_pos e, if_pos (key.1 e)]
    exact EdgeCong.discUnzip hM hS ha hb hp h ε
  · rw [if_neg e, if_neg fun e' => e (key.2 e')]
    exact EdgeCong.unzip ha hb hp h ε

/-- The operations of w-tangled foams respect the congruence without disc unzips. -/
theorem EdgeCong.foamAux (hM : IsMoves M) (hS : SplitSteps M o) (ha : a.Valid) (hb : b.Valid)
    (hp : ParityEq a b) (h : EdgeCong M o a b) (i : End ⊕ End ⊕ End) :
    EdgeCong M o (WFoamB.foamAux i a) (WFoamB.foamAux i b) := by
  rcases i with ε | ε | ε
  · exact EdgeCong.switchEdge ha hb h ε
  · exact EdgeCong.unzipAt hM hS ha hb hp h ε
  · exact Cong.aux_of_valid (u := WFoamB.edgeAux o) (Sum.inl (Sum.inr (Sum.inr ε))) ha hb
      (ha.delete ε) (hb.delete ε) h

/-- An operation that creates no cap, other than wenjugation, respects a congruence that the
operations of w-tangled foams respect. -/
theorem cong_edgeAux_inl {κ : Type} {u : κ → Diagram Bool → Diagram Bool} (f : End ⊕ End ⊕ End → κ)
    (hf : ∀ i d, u (f i) d = foamAux i d) (ha : a.Valid) (hb : b.Valid) (hp : ParityEq a b)
    (h : Cong M u a b) (j : End ⊕ ℕ ⊕ End) :
    Cong M u (edgeAux o (Sum.inl j) a) (edgeAux o (Sum.inl j) b) := by
  have go : ∀ i, Cong M u (WFoamB.foamAux i a) (WFoamB.foamAux i b) := fun i => by
    rw [← hf, ← hf]
    exact Cong.aux_of_valid (f i) ha hb (by rw [hf]; exact valid_foamAux ha i)
      (by rw [hf]; exact valid_foamAux hb i) h
  rcases j with ε | v | ε
  · exact go (Sum.inl ε)
  · change Cong M u (WFoamB.edgeUnzipFrom v a) (WFoamB.edgeUnzipFrom v b)
    by_cases hu : ∃ v', EdgeUnzippable v v' a
    · obtain ⟨v', hu⟩ := hu
      have hu' := (hp.edgeUnzippable_iff ha.1 hb.1 v v').1 hu
      have at_eq : ∀ {x : Diagram Bool}, x.Valid → EdgeUnzippable v v' x →
          WFoamB.unzipAt (End.leg v 0) x = WFoamB.edgeUnzipFrom v x := by
        intro x hx hux
        obtain ⟨hvv, -, -, -, -, w, hs, -⟩ := id hux
        obtain ⟨-, -, -, -, a5⟩ := edgeUnzipFrom_spec hx.1 hux
        have hsm := hx.ends_mem (List.mem_of_find?_eq_some hs)
        have hv := lt_of_leg_mem_skeletonEnds hsm.1
        have hv' := lt_of_leg_mem_skeletonEnds hsm.2
        have hne : WFoamB.edgeUnzipFrom v x ≠ x := fun e => by
          have := congrArg (fun d => d.vertices.length) e
          simp only [a5, eraseIdx_max_min _ hvv, List.length_eraseIdx, if_pos hv,
            if_pos (shiftDown_single_lt hv' hv hvv)] at this
          omega
        unfold WFoamB.unzipAt
        rw [unzip_of_from hs, if_neg hne]
      rw [← at_eq ha hu, ← at_eq hb hu']
      exact go (Sum.inr (Sum.inl (End.leg v 0)))
    · rw [edgeUnzipFrom_of_not fun v' h' => hu ⟨v', h'⟩, edgeUnzipFrom_of_not fun v' h' =>
        hu ⟨v', (hp.edgeUnzippable_iff ha.1 hb.1 v v').2 h'⟩]
      exact h
  · exact go (Sum.inr (Sum.inr ε))

/-- The congruence with the disc unzips is the congruence without them, for w-tangled foams. -/
theorem cong_foamAux_iff (hM : IsMoves M) (hS : SplitSteps M false) :
    Cong M foamAux a b ↔ EdgeCong M false a b := by
  refine ⟨Cong.of_respects hM (fun i _ ha => valid_foamAux ha i)
      (fun i _ _ ha hb hp => parityEq_foamAux ha hb hp i)
      (fun i _ _ ha hb hp h => EdgeCong.foamAux hM hS ha hb hp h i),
    Cong.of_respects hM (fun i _ ha => valid_edgeAux ha i)
      (fun i _ _ ha hb hp => parityEq_edgeAux ha hb hp i) ?_⟩
  intro i a b ha hb hp h
  rcases i with j | ⟨-, hf⟩
  · exact cong_edgeAux_inl id (fun _ _ => rfl) ha hb hp h j
  · exact absurd hf Bool.false_ne_true

/-- The congruence with the disc unzips is the congruence without them, for orientable w-tangled
foams. -/
theorem cong_ofoamAux_iff (hM : IsMoves M) (hS : SplitSteps M true) :
    Cong M ofoamAux a b ↔ EdgeCong M true a b := by
  refine ⟨Cong.of_respects hM ?_ ?_ ?_,
    Cong.of_respects hM (fun i _ ha => valid_edgeAux ha i)
      (fun i _ _ ha hb hp => parityEq_edgeAux ha hb hp i) ?_⟩
  · rintro (i | u) a ha
    · exact valid_foamAux ha i
    · exact (valid_wenjugate a).2 ha
  · rintro (i | u) a b ha hb hp
    · exact parityEq_foamAux ha hb hp i
    · exact parityEq_wenjugate ha.1 hb.1 hp
  · rintro (i | u) a b ha hb hp h
    · exact EdgeCong.foamAux hM hS ha hb hp h i
    · exact Cong.aux_of_valid (u := WFoamB.edgeAux true) (Sum.inr ⟨u, rfl⟩) ha hb
        ((valid_wenjugate a).2 ha) ((valid_wenjugate b).2 hb) h
  · intro i a b ha hb hp h
    rcases i with j | ⟨u, -⟩
    · exact cong_edgeAux_inl Sum.inl (fun _ _ => rfl) ha hb hp h j
    · exact Cong.aux_of_valid (u := ofoamAux) (Sum.inr u) ha hb
        ((valid_wenjugate a).2 ha) ((valid_wenjugate b).2 hb) h

/-- A permutation of the numbers of the vertices and of the caps carries congruent foams to
congruent foams. -/
theorem Cong.permute_foamAux (hM : IsMoves M) (hS : SplitSteps M false) (ha : a.Valid)
    {g k : Equiv.Perm ℕ} (hg : FixesFrom a.vertices.length g) (hk : FixesFrom a.caps k)
    (h : Cong M foamAux a b) : Cong M foamAux (a.permute g k) (b.permute g k) :=
  (cong_foamAux_iff hM hS).2 (EdgeCong.permute hM ha ((cong_foamAux_iff hM hS).1 h) hg hk)

/-- A permutation of the numbers of the vertices and of the caps carries congruent orientable
foams to congruent orientable foams. -/
theorem Cong.permute_ofoamAux (hM : IsMoves M) (hS : SplitSteps M true) (ha : a.Valid)
    {g k : Equiv.Perm ℕ} (hg : FixesFrom a.vertices.length g) (hk : FixesFrom a.caps k)
    (h : Cong M ofoamAux a b) : Cong M ofoamAux (a.permute g k) (b.permute g k) :=
  (cong_ofoamAux_iff hM hS).2 (EdgeCong.permute hM ha ((cong_ofoamAux_iff hM hS).1 h) hg hk)

/-- The unzip of either sort is carried by a permutation of the numbers to the unzip at the
renamed end, with the numbers of the vertices that remain permuted and those of the caps permuted
in the same way. -/
theorem exists_unzipAt_permute {d : Diagram Bool} (hd : d.Valid) {g h : Equiv.Perm ℕ}
    (hg : FixesFrom d.vertices.length g) (hh : FixesFrom d.caps h) (ε : End) :
    ∃ g', FixesFrom (WFoamB.unzipAt ε d).vertices.length g' ∧
      WFoamB.unzipAt (End.map id g h ε) (d.permute g h) =
        (WFoamB.unzipAt ε d).permute g' h := by
  have emap : ∀ (g g' h h' : Equiv.Perm ℕ) (ε : End),
      End.map id g h (End.map id g' h' ε) = End.map id ↑(g * g') ↑(h * h') ε := by
    rintro g g' h h' (i | ⟨v, l⟩ | c) <;> rfl
  have eone : ∀ ε : End, End.map id ↑(1 : Equiv.Perm ℕ) ↑(1 : Equiv.Perm ℕ) ε = ε := by
    rintro (i | ⟨v, l⟩ | c) <;> rfl
  have hcap : ∀ (m : ℕ) (h : Equiv.Perm ℕ), FixesFrom m h → ∀ (d : Diagram Bool) (ε : End),
      d.Valid → d.caps = m →
      WFoamB.unzipAt (End.map id ↑(1 : Equiv.Perm ℕ) h ε) (d.permute 1 h) =
        (WFoamB.unzipAt ε d).permute 1 h := by
    intro m h hh
    refine hh.induction (P := fun h => ∀ (d : Diagram Bool) (ε : End), d.Valid → d.caps = m →
      WFoamB.unzipAt (End.map id ↑(1 : Equiv.Perm ℕ) h ε) (d.permute 1 h) =
        (WFoamB.unzipAt ε d).permute 1 h) ?_ ?_ ?_
    · intro d ε _ _
      rw [eone, permute_one, permute_one]
    · intro k hk d ε hd hm
      rw [permute_eq_renumber fun _ => rfl, permute_eq_renumber fun _ => rfl]
      exact unzipAt_renumber_caps hd (by omega) (by omega) ε
    · intro x y _ hy ihx ihy d ε hd hm
      have := ihx (d.permute 1 y) (End.map id ↑(1 : Equiv.Perm ℕ) y ε)
        (hd.permute .one (hm ▸ hy)) hm
      rw [ihy d ε hd hm, emap, permute_permute .one, permute_permute .one, one_mul] at this
      exact this
  have hvert : ∀ (n : ℕ) (g : Equiv.Perm ℕ), FixesFrom n g → ∀ (d : Diagram Bool) (ε : End),
      d.Valid → d.vertices.length = n → ∃ g', FixesFrom (WFoamB.unzipAt ε d).vertices.length g' ∧
        WFoamB.unzipAt (End.map id g ↑(1 : Equiv.Perm ℕ) ε) (d.permute g 1) =
          (WFoamB.unzipAt ε d).permute g' 1 := by
    intro n g hg
    refine hg.induction (P := fun g => ∀ (d : Diagram Bool) (ε : End), d.Valid →
      d.vertices.length = n → ∃ g', FixesFrom (WFoamB.unzipAt ε d).vertices.length g' ∧
        WFoamB.unzipAt (End.map id g ↑(1 : Equiv.Perm ℕ) ε) (d.permute g 1) =
          (WFoamB.unzipAt ε d).permute g' 1) ?_ ?_ ?_
    · intro d ε _ _
      exact ⟨1, .one, by rw [eone, permute_one, permute_one]⟩
    · intro k hk d ε hd hn
      rw [permute_eq_renumber (Equiv.swap_apply_self _ _)]
      obtain ⟨g', hg', -, h2⟩ := unzipAt_renumber_adjacent (g := Equiv.swap k (k + 1)) (h := id) hd
        (Or.inr ⟨k, by omega, rfl⟩) (fun _ => rfl) rfl ε
      rcases hg' with rfl | ⟨j, hj, rfl⟩
      · exact ⟨1, .one, by rw [permute_eq_renumber fun _ => rfl]; exact h2⟩
      · exact ⟨_, .swap (a := j) (b := j + 1) (by omega) hj, by
          rw [permute_eq_renumber (Equiv.swap_apply_self _ _)]; exact h2⟩
    · intro x y _ hy ihx ihy d ε hd hn
      obtain ⟨b, hb, eb⟩ := ihy d ε hd hn
      obtain ⟨a, ha, ea⟩ := ihx (d.permute y 1) (End.map id y ↑(1 : Equiv.Perm ℕ) ε)
        (hd.permute (hn ▸ hy) .one) (by rw [length_vertices_permute, hn])
      rw [eb, length_vertices_permute] at ha
      rw [eb, emap, permute_permute (hn ▸ hy), permute_permute hb, one_mul] at ea
      exact ⟨a * b, ha.mul hb, ea⟩
  have hc := hcap _ h hh d ε hd rfl
  obtain ⟨g', hg', e⟩ := hvert _ g hg (d.permute 1 h)
    (End.map id ↑(1 : Equiv.Perm ℕ) h ε) (hd.permute .one hh) length_vertices_permute
  rw [hc, length_vertices_permute] at hg'
  rw [hc, emap, permute_permute .one, permute_permute .one, mul_one, one_mul, mul_one] at e
  exact ⟨g', hg', e⟩

end Dispatch

end WFoamB
