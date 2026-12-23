import Canon.Lemmas.WFoam.RelSpan.Frame
import Canon.Lemmas.WFoam.ArrowFlowDisc

/-!
# The span of the relations of arrow diagrams: the unzip of a capped edge that stops at a vertex

The unzip of a capped edge that runs from its cap into the stem of a vertex
(`WFoamB.ArrowOp.revDiscTerms`) reverses the three edges at the vertex, unzips the capped edge
and reverses the two new capped edges, all without signs. On a valid diagram in which it acts,
it is the composite of the orientation switches of the three edges, with their signs, the unzip
of a capped edge that starts at the stem (`WFoamB.ArrowOp.discTerms`) and the orientation
switches of the two capped edges, with their signs: the five signs multiply to `1`, because the
arrow ends of the stem are distributed over the two capped edges
(`WFoamB.ArrowSpace.opLin_revDiscTerms_single`). All diagrams of a relation are in this
configuration or none is, so the operation sends every relation of arrow diagrams into the span
of the relations as soon as the orientation switches and the unzip of the capped edges that
start at a vertex do (`WFoamB.ArrowSpace.opLin_revDiscTerms_mem_span_arrowRel_of`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- Reversing the strand `s` of a valid arrow diagram at one of its ends. -/
private theorem switch_id_eq_of_mem {d : Diagram Unit} (hd : d.Valid) {s : Strand} {ε : End}
    (hs : s ∈ d.strands) (hε : s.1 = ε ∨ s.2.2 = ε) :
    d.switch id ε = d.setStrands
      (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) := by
  rw [ArrowFlow.switch_of_some ε (ArrowFlow.strandAt_eq_some hd hs hε)]
  have h1 : (fun a : Unit × ℕ =>
      if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1) = Prod.fst := by
    funext a
    simp
  have h2 : (d.chords.zipIdx.map fun a =>
      if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1) = d.chords := by
    rw [h1]
    simp
  rw [h2]
  rfl

/-- The reversed strand is a strand of the diagram in which it is reversed. -/
private theorem rev_mem_strands_switch {d : Diagram Unit} (hd : d.Valid) {s : Strand} {ε : End}
    (hs : s ∈ d.strands) (hε : s.1 = ε ∨ s.2.2 = ε) :
    (s.2.2, s.2.1.reverse, s.1) ∈ (d.switch id ε).strands := by
  rw [switch_id_eq_of_mem hd hs hε]
  exact List.mem_map.2 ⟨s, hs, if_pos rfl⟩

/-- The other strands are strands of the diagram in which a strand is reversed. -/
private theorem mem_strands_switch_of_ne {d : Diagram Unit} (hd : d.Valid) {s t : Strand} {ε : End}
    (hs : s ∈ d.strands) (hε : s.1 = ε ∨ s.2.2 = ε) (ht : t ∈ d.strands) (hne : t ≠ s) :
    t ∈ (d.switch id ε).strands := by
  rw [switch_id_eq_of_mem hd hs hε]
  exact List.mem_map.2 ⟨t, ht, if_neg hne⟩

/-- A reversed strand of a valid diagram is not a strand of the diagram. -/
private theorem rev_ne_of_mem {d : Diagram Unit} (hd : d.Valid) {s t : Strand} (hs : s ∈ d.strands)
    (ht : t ∈ d.strands) : ((s.2.2, s.2.1.reverse, s.1) : Strand) ≠ t := fun h =>
  ArrowFlow.start_ne_stop_of_valid hd ht hs (congrArg (fun x : Strand => x.1) h).symm

/-- Reversing an edge of a valid arrow diagram twice gives the diagram back. -/
private theorem switch_id_switch_id {d : Diagram Unit} (hd : d.Valid) (ε : End) :
    (d.switch id ε).switch id ε = d := by
  cases h : d.strandAt ε with
  | none => rw [ArrowFlow.switch_of_none ε h, ArrowFlow.switch_of_none ε h]
  | some s =>
    obtain ⟨hs, hε⟩ := ArrowFlow.strandAt_some h
    have hd' : (d.switch id ε).Valid := (valid_switch _ _ _).2 hd
    rw [switch_id_eq_of_mem hd' (rev_mem_strands_switch hd hs hε) hε.symm,
      switch_id_eq_of_mem hd hs hε]
    change d.setStrands ((d.strands.map _).map _) = d
    rw [List.map_map]
    have : (d.strands.map ((fun t : Strand => if t = (s.2.2, s.2.1.reverse, s.1) then
        (s.1, s.2.1.reverse.reverse, s.2.2) else t) ∘
        fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t)) = d.strands := by
      conv_rhs => rw [← List.map_id d.strands]
      refine List.map_congr_left fun t ht => ?_
      by_cases hts : t = s
      · subst hts
        simp
      · simp only [Function.comp_apply, if_neg hts, id]
        rw [if_neg fun h' => rev_ne_of_mem hd hs ht h'.symm]
    rw [this]
    rfl

/-- Three strands of a valid arrow diagram reversed one after the other: the second and the
third are still strands when their turn comes, and at the end the three reversed strands are
strands. -/
private theorem switch_switch_switch_spec {d : Diagram Unit} (hd : d.Valid) {s₀ s₁ s₂ : Strand}
    {ε₀ ε₁ ε₂ : End} (h₀ : s₀ ∈ d.strands) (h₁ : s₁ ∈ d.strands) (h₂ : s₂ ∈ d.strands)
    (hε₀ : s₀.1 = ε₀ ∨ s₀.2.2 = ε₀) (hε₁ : s₁.1 = ε₁ ∨ s₁.2.2 = ε₁)
    (hε₂ : s₂.1 = ε₂ ∨ s₂.2.2 = ε₂) (h01 : s₁ ≠ s₀) (h02 : s₂ ≠ s₀) (h12 : s₂ ≠ s₁) :
    s₁ ∈ (d.switch id ε₀).strands ∧ s₂ ∈ ((d.switch id ε₀).switch id ε₁).strands ∧
      (s₀.2.2, s₀.2.1.reverse, s₀.1) ∈
        (((d.switch id ε₀).switch id ε₁).switch id ε₂).strands ∧
      (s₁.2.2, s₁.2.1.reverse, s₁.1) ∈
        (((d.switch id ε₀).switch id ε₁).switch id ε₂).strands ∧
      (s₂.2.2, s₂.2.1.reverse, s₂.1) ∈
        (((d.switch id ε₀).switch id ε₁).switch id ε₂).strands := by
  have hd0 : (d.switch id ε₀).Valid := (valid_switch _ _ _).2 hd
  have hd1 : ((d.switch id ε₀).switch id ε₁).Valid := (valid_switch _ _ _).2 hd0
  have a0 := rev_mem_strands_switch hd h₀ hε₀
  have a1 := mem_strands_switch_of_ne hd h₀ hε₀ h₁ h01
  have a2 := mem_strands_switch_of_ne hd h₀ hε₀ h₂ h02
  have b0 := mem_strands_switch_of_ne hd0 a1 hε₁ a0 (rev_ne_of_mem hd h₀ h₁)
  have b1 := rev_mem_strands_switch hd0 a1 hε₁
  have b2 := mem_strands_switch_of_ne hd0 a1 hε₁ a2 h12
  exact ⟨a1, b2, mem_strands_switch_of_ne hd1 b2 hε₂ b0 (rev_ne_of_mem hd h₀ h₂),
    mem_strands_switch_of_ne hd1 b2 hε₂ b1 (rev_ne_of_mem hd h₁ h₂),
    rev_mem_strands_switch hd1 b2 hε₂⟩

/-- The orientation switch of a valid arrow diagram, on formal combinations: the strand at the
end is reversed, with the sign `-1` for each of its arrow ends. -/
private theorem auxLin_switch_single {d : Diagram Unit} (hd : d.Valid) {s : Strand} {ε : End}
    (hs : s ∈ d.strands) (hε : s.1 = ε ∨ s.2.2 = ε) (a : K) :
    auxLin K (Sum.inl (Sum.inl ε)) (Finsupp.single d a) =
      Finsupp.single (d.switch id ε) (a * (-1) ^ (s.2.1.length - wenCount s.2.1)) := by
  rw [auxLin_single_of_valid K _ hd]
  change a • ArrowRel.formalSum K (ArrowOp.switch ε d) = _
  unfold ArrowOp.switch
  rw [ArrowFlow.strandAt_eq_some hd hs hε]
  simp only
  rw [formalSum_singleton, Finsupp.smul_single, smul_eq_mul]
  push_cast
  rfl

/-- The number of arrow ends of a word read backwards. -/
private theorem arrows_reverse (u : List Mark) :
    u.reverse.length - wenCount u.reverse = u.length - wenCount u := by
  unfold wenCount
  rw [List.length_reverse, List.count_reverse]

/-- The number of arrow ends of a product of two words. -/
private theorem arrows_append (u u' : List Mark) :
    (u ++ u').length - wenCount (u ++ u') =
      (u.length - wenCount u) + (u'.length - wenCount u') := by
  have h1 := ArrowFlow.wenCount_le_length u
  have h2 := ArrowFlow.wenCount_le_length u'
  have h3 : wenCount (u ++ u') = wenCount u + wenCount u' := by
    unfold wenCount
    exact List.count_append
  rw [h3, List.length_append]
  omega

section RevDisc

variable {d : Diagram Unit} {v c : ℕ} {w w₁ w₂ : List Mark} {e₁ e₂ : End}

/-- The three edges at a vertex whose stem comes from a cap and whose two other edges start at
the vertex, reversed: the diagram is valid and its strands at the vertex are the reversed
ones. -/
theorem switchLegs_spec (hd : d.Valid) (hS : (End.cap c, w, End.leg v 0) ∈ d.strands)
    (h1 : (End.leg v 1, w₁, e₁) ∈ d.strands) (h2 : (End.leg v 2, w₂, e₂) ∈ d.strands) :
    (ArrowOp.switchLegs v d).Valid ∧ (ArrowOp.switchLegs v d).caps = d.caps ∧
      (End.leg v 0, w.reverse, End.cap c) ∈ (ArrowOp.switchLegs v d).strands ∧
      (e₁, w₁.reverse, End.leg v 1) ∈ (ArrowOp.switchLegs v d).strands ∧
      (e₂, w₂.reverse, End.leg v 2) ∈ (ArrowOp.switchLegs v d).strands ∧
      ∀ a : K, auxLin K (Sum.inl (Sum.inl (End.leg v 2)))
        (auxLin K (Sum.inl (Sum.inl (End.leg v 1)))
          (auxLin K (Sum.inl (Sum.inl (End.leg v 0))) (Finsupp.single d a))) =
          Finsupp.single (ArrowOp.switchLegs v d)
            (a * (-1) ^ (w.length - wenCount w) * (-1) ^ (w₁.length - wenCount w₁) *
              (-1) ^ (w₂.length - wenCount w₂)) := by
  have l12 : End.leg v 1 ≠ End.leg v 2 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have hd0 : (d.switch id (End.leg v 0)).Valid := (valid_switch _ _ _).2 hd
  have hd1 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).Valid :=
    (valid_switch _ _ _).2 hd0
  obtain ⟨a1, b2, c0, c1, c2⟩ := switch_switch_switch_spec hd hS h1 h2 (Or.inr rfl) (Or.inl rfl)
    (Or.inl rfl) (fun h => leg_ne_cap v 1 c (congrArg (fun s : Strand => s.1) h))
    (fun h => leg_ne_cap v 2 c (congrArg (fun s : Strand => s.1) h))
    (fun h => l12 (congrArg (fun s : Strand => s.1) h).symm)
  refine ⟨(valid_switch _ _ _).2 hd1, ?_, c0, c1, c2, fun a => ?_⟩
  · unfold ArrowOp.switchLegs
    rw [ArrowFlow.caps_switch, ArrowFlow.caps_switch, ArrowFlow.caps_switch]
  · rw [auxLin_switch_single K hd hS (Or.inr rfl), auxLin_switch_single K hd0 a1 (Or.inl rfl),
      auxLin_switch_single K hd1 b2 (Or.inl rfl)]
    rfl

/-- The unzip of a capped edge that starts at the stem of a vertex at which the two other edges
stop: the terms, one for each distribution of the marks of the edge. -/
private theorem unzipFrom_eq_of_mem (hd : d.Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (e₁, w₁, End.leg v 1) ∈ d.strands) (h2 : (e₂, w₂, End.leg v 2) ∈ d.strands) :
    ArrowOp.unzipFrom v d =
        (ArrowOp.splitWord w).map (fun p => (1, discUnzipWith v c p.fst p.snd d)) ∧
      ArrowOp.discTerms v c d =
        (ArrowOp.splitWord w).map fun p => (1, discUnzipWith v c p.fst p.snd d) := by
  have hsf : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) :=
    ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd) hS rfl
  have hdu : DiscUnzippable v c d :=
    ⟨isOut_iff.2 (List.mem_map.2 ⟨_, h1, rfl⟩), isOut_iff.2 (List.mem_map.2 ⟨_, h2, rfl⟩), w, hsf⟩
  constructor
  · unfold ArrowOp.unzipFrom
    rw [hsf]
    exact if_pos hdu
  · unfold ArrowOp.discTerms
    rw [hsf]
    exact if_pos ⟨rfl, hdu⟩

/-- The two capped edges of a term of the unzip of a capped edge, reversed, on formal
combinations: the sign is `-1` for each arrow end on them. -/
theorem auxLin_switch_switch_discUnzipWith (hd : d.Valid)
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (h1 : (e₁, w₁, End.leg v 1) ∈ d.strands)
    (h2 : (e₂, w₂, End.leg v 2) ∈ d.strands) (wi wo : List Mark)
    (ht : (discUnzipWith v c wi wo d).Valid) (a : K) :
    auxLin K (Sum.inl (Sum.inl (End.cap d.caps))) (auxLin K (Sum.inl (Sum.inl (End.cap c)))
      (Finsupp.single (discUnzipWith v c wi wo d) a)) =
        Finsupp.single (((discUnzipWith v c wi wo d).switch id (End.cap c)).switch id
          (End.cap d.caps))
          (a * (-1) ^ ((w₁ ++ wi).length - wenCount (w₁ ++ wi)) *
            (-1) ^ ((w₂ ++ wo).length - wenCount (w₂ ++ wo))) := by
  have key := ArrowFlow.discUnzipWith_eq hd hS h1 h2 wi wo
  have hc : c < d.caps :=
    ArrowFlow.lt_of_cap_mem_skeletonEnds
      ((hd.1.mem_iff).1 (ArrowFlow.mem_strandEnds.2 ⟨_, hS, Or.inr rfl⟩))
  have hX : (ArrowFlow.dRho v e₁, w₁ ++ wi, End.cap c) ∈
      (discUnzipWith v c wi wo d).strands := by
    rw [key]
    exact List.mem_map.2 ⟨(e₁, w₁ ++ wi, End.cap c),
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hY : (ArrowFlow.dRho v e₂, w₂ ++ wo, End.cap d.caps) ∈
      (discUnzipWith v c wi wo d).strands := by
    rw [key]
    exact List.mem_map.2 ⟨(e₂, w₂ ++ wo, End.cap d.caps), List.mem_cons_self, rfl⟩
  have hne : ((ArrowFlow.dRho v e₂, w₂ ++ wo, End.cap d.caps) : Strand) ≠
      (ArrowFlow.dRho v e₁, w₁ ++ wi, End.cap c) := fun h => by
    have h' : d.caps = c := Sum.inr.inj (Sum.inr.inj (congrArg (fun s : Strand => s.2.2) h))
    omega
  have ht' : ((discUnzipWith v c wi wo d).switch id (End.cap c)).Valid :=
    (valid_switch _ _ _).2 ht
  rw [auxLin_switch_single K ht hX (Or.inr rfl),
    auxLin_switch_single K ht' (mem_strands_switch_of_ne ht hX (Or.inr rfl) hY hne) (Or.inr rfl)]

/-- The signs of the five reversals cancel. -/
private theorem neg_one_pow_arrows_mul {p : List Mark × List Mark}
    (hp : p ∈ ArrowOp.splitWord w.reverse) :
    ((1 : K) * (-1) ^ (w.length - wenCount w) * (-1) ^ (w₁.length - wenCount w₁) *
        (-1) ^ (w₂.length - wenCount w₂)) *
      ((1 : K) * (-1) ^ ((w₁.reverse ++ p.1).length - wenCount (w₁.reverse ++ p.1)) *
        (-1) ^ ((w₂.reverse ++ p.2).length - wenCount (w₂.reverse ++ p.2))) = 1 := by
  have h := ArrowFlow.arrows_of_mem_splitWord hp
  rw [arrows_reverse] at h
  rw [arrows_append, arrows_append, arrows_reverse, arrows_reverse, one_mul, one_mul,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact Even.neg_one_pow ⟨(w.length - wenCount w) + (w₁.length - wenCount w₁) +
    (w₂.length - wenCount w₂), by omega⟩

/-- The unzip of a capped edge that runs from its cap into the stem of a vertex, on a valid
arrow diagram in which the two other edges at the vertex start there: the three edges at the
vertex are reversed with their signs, the capped edge is unzipped and the two capped edges are
reversed with their signs. -/
theorem opLin_revDiscTerms_single (hd : d.Valid) (hS : (End.cap c, w, End.leg v 0) ∈ d.strands)
    (h1 : (End.leg v 1, w₁, e₁) ∈ d.strands) (h2 : (End.leg v 2, w₂, e₂) ∈ d.strands) :
    opLin K (ArrowOp.revDiscTerms v c) (Finsupp.single d 1) =
      auxLin K (Sum.inl (Sum.inl (End.cap d.caps))) (auxLin K (Sum.inl (Sum.inl (End.cap c)))
        (opLin K (ArrowOp.discTerms v c) (auxLin K (Sum.inl (Sum.inl (End.leg v 2)))
          (auxLin K (Sum.inl (Sum.inl (End.leg v 1)))
            (auxLin K (Sum.inl (Sum.inl (End.leg v 0))) (Finsupp.single d 1)))))) := by
  obtain ⟨hd2, hcaps, c0, c1, c2, hsw⟩ := switchLegs_spec K hd hS h1 h2
  obtain ⟨hu, hdt⟩ := unzipFrom_eq_of_mem hd2 c0 c1 c2
  have hsep := ArrowFlow.sep2_of_valid hd
  -- the terms of the reversed unzip
  have hnone : d.strandFrom (End.leg v 0) = none := by
    unfold strandFrom
    refine List.find?_eq_none.2 fun s hs => ?_
    have := ArrowFlow.start_ne_stop_of_valid hd hs hS
    simpa using this
  have hinto : d.strandInto (End.leg v 0) = some (End.cap c, w, End.leg v 0) :=
    ArrowFlow.strandInto_eq_some hsep hS rfl
  have hdu : DiscUnzippable v c (ArrowOp.switchLegs v d) :=
    ⟨isOut_iff.2 (List.mem_map.2 ⟨_, c1, rfl⟩), isOut_iff.2 (List.mem_map.2 ⟨_, c2, rfl⟩),
      w.reverse, ArrowFlow.strandFrom_eq_some (ArrowFlow.sep2_of_valid hd2) c0 rfl⟩
  have hterms : ArrowOp.revDiscTerms v c d = (ArrowOp.splitWord w.reverse).map fun p =>
      (1, ((discUnzipWith v c p.fst p.snd (ArrowOp.switchLegs v d)).switch id
        (End.cap c)).switch id (End.cap d.caps)) := by
    unfold ArrowOp.revDiscTerms
    rw [hnone, hinto]
    simp only
    rw [if_pos ⟨trivial, hdu⟩, hu, List.map_map]
    rfl
  have hvalid : ∀ p ∈ ArrowOp.splitWord w.reverse,
      (discUnzipWith v c p.fst p.snd (ArrowOp.switchLegs v d)).Valid := fun p hp =>
    ArrowOp.valid_of_mem_unzipFrom hd2 v
      (t := (1, discUnzipWith v c p.fst p.snd (ArrowOp.switchLegs v d)))
      (by rw [hu]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  -- the left-hand side
  have hL : opLin K (ArrowOp.revDiscTerms v c) (Finsupp.single d 1) =
      ((ArrowOp.splitWord w.reverse).map fun p => Finsupp.single
        (((discUnzipWith v c p.fst p.snd (ArrowOp.switchLegs v d)).switch id
          (End.cap c)).switch id (End.cap d.caps)) (1 : K)).sum := by
    rw [opLin_single, one_smul, hterms]
    unfold guard
    rw [if_pos hd, if_pos]
    · unfold ArrowRel.formalSum
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact (valid_switch _ _ _).2 ((valid_switch _ _ _).2 (hvalid p hp))
  -- the right-hand side
  have hR : opLin K (ArrowOp.discTerms v c) (Finsupp.single (ArrowOp.switchLegs v d)
      ((1 : K) * (-1) ^ (w.length - wenCount w) * (-1) ^ (w₁.length - wenCount w₁) *
        (-1) ^ (w₂.length - wenCount w₂))) =
      ((1 : K) * (-1) ^ (w.length - wenCount w) * (-1) ^ (w₁.length - wenCount w₁) *
        (-1) ^ (w₂.length - wenCount w₂)) •
        ((ArrowOp.splitWord w.reverse).map fun p => Finsupp.single
          (discUnzipWith v c p.fst p.snd (ArrowOp.switchLegs v d)) (1 : K)).sum := by
    rw [opLin_single, hdt]
    unfold guard
    rw [if_pos hd2, if_pos]
    · unfold ArrowRel.formalSum
      rw [List.map_map]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun p _ => ?_))
      simp
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact hvalid p hp
  rw [hL, hsw 1, hR, map_smul, map_smul, map_list_sum, map_list_sum, List.map_map, List.map_map,
    List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hD := auxLin_switch_switch_discUnzipWith K hd2 c0 c1 c2 p.fst p.snd (hvalid p hp) 1
  rw [hcaps] at hD
  simp only [Function.comp_apply]
  rw [hD, Finsupp.smul_single, smul_eq_mul, neg_one_pow_arrows_mul K hp]

/-- If the capped edge at the stem of a vertex can be unzipped once the three edges at the
vertex are reversed, then it runs from its cap into the stem and the two other edges start at
the vertex. -/
theorem exists_mem_strands_of_discUnzippable_switchLegs (hd : d.Valid)
    (h : DiscUnzippable v c (ArrowOp.switchLegs v d)) :
    ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ d.strands ∧
      (End.leg v 1, w₁, e₁) ∈ d.strands ∧ (End.leg v 2, w₂, e₂) ∈ d.strands := by
  have hd0 : (d.switch id (End.leg v 0)).Valid := (valid_switch _ _ _).2 hd
  have hd1 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).Valid :=
    (valid_switch _ _ _).2 hd0
  have hd2 : (ArrowOp.switchLegs v d).Valid := (valid_switch _ _ _).2 hd1
  obtain ⟨ho1, ho2, w, hw⟩ := h
  obtain ⟨t₁, ht₁, he₁⟩ := List.mem_map.1 (isOut_iff.1 ho1)
  obtain ⟨t₂, ht₂, he₂⟩ := List.mem_map.1 (isOut_iff.1 ho2)
  have hS := (ArrowFlow.strandFrom_some hw).1
  have hback : (((ArrowOp.switchLegs v d).switch id (End.leg v 2)).switch id
      (End.leg v 1)).switch id (End.leg v 0) = d := by
    unfold ArrowOp.switchLegs
    rw [switch_id_switch_id hd1, switch_id_switch_id hd0, switch_id_switch_id hd]
  obtain ⟨-, -, c2, c1, c0⟩ := switch_switch_switch_spec hd2 ht₂ ht₁ hS (Or.inr he₂) (Or.inr he₁)
    (Or.inl rfl)
    (fun h => absurd (leg_inj.1 (he₁.symm.trans
      ((congrArg (fun s : Strand => s.2.2) h).trans he₂))).2 (by decide))
    (fun h => leg_ne_cap v 2 c (he₂.symm.trans (congrArg (fun s : Strand => s.2.2) h).symm))
    (fun h => leg_ne_cap v 1 c (he₁.symm.trans (congrArg (fun s : Strand => s.2.2) h).symm))
  rw [hback] at c0 c1 c2
  rw [he₁] at c1
  rw [he₂] at c2
  exact ⟨_, _, _, _, _, c0, c1, c2⟩

/-- Outside the configuration of the reversed unzip of a capped edge, the diagram is returned
unchanged. -/
theorem revDiscTerms_eq_of_not_exists (hd : d.Valid)
    (h : ¬ ∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End), (End.cap c, w, End.leg v 0) ∈ d.strands ∧
      (End.leg v 1, w₁, e₁) ∈ d.strands ∧ (End.leg v 2, w₂, e₂) ∈ d.strands) :
    ArrowOp.revDiscTerms v c d = [(1, d)] := by
  unfold ArrowOp.revDiscTerms
  split
  · split_ifs with h'
    · exact absurd (exists_mem_strands_of_discUnzippable_switchLegs hd h'.2) h
    · rfl
  · rfl

end RevDisc

/-- Two linear maps on the formal combinations of arrow diagrams agree on a combination when
they agree on the diagrams of its support. -/
private theorem apply_eq_apply_of_forall_support
    {f g : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K)} {x : Diagram Unit →₀ K}
    (h : ∀ d ∈ x.support, f (Finsupp.single d 1) = g (Finsupp.single d 1)) : f x = g x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← mul_one (x d), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h d hd]

/-- The unzip of the capped edges that stop at the stem of a vertex sends every relation of
arrow diagrams into the span of the relations, as soon as the orientation switches and the
unzip of the capped edges that start at the stem of a vertex do: on the diagrams of a relation
it is the identity, or the composite of the reversal of the three edges at the vertex, the
unzip and the reversal of the two capped edges, in which the signs cancel. -/
theorem opLin_revDiscTerms_mem_span_arrowRel_of (v c : ℕ)
    (hS : ∀ (ε : End), ∀ r ∈ ArrowRel K o,
      auxLin K (Sum.inl (Sum.inl ε)) r ∈ Submodule.span K (ArrowRel K o))
    (hD : ∀ r ∈ ArrowRel K o,
      opLin K (ArrowOp.discTerms v c) r ∈ Submodule.span K (ArrowRel K o))
    {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    opLin K (ArrowOp.revDiscTerms v c) r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨N, F, hF⟩ := exists_frame_of_mem_arrowRel K o hr
  have hiff : ∀ d ∈ r.support, (∃ (w w₁ w₂ : List Mark) (e₁ e₂ : End),
      (End.cap c, w, End.leg v 0) ∈ d.strands ∧ (End.leg v 1, w₁, e₁) ∈ d.strands ∧
        (End.leg v 2, w₂, e₂) ∈ d.strands) ↔
      ((End.cap c, End.leg v 0) ∈ F ∧ (∃ e₁, (End.leg v 1, e₁) ∈ F) ∧
        ∃ e₂, (End.leg v 2, e₂) ∈ F) := by
    intro d hd
    have hp := (hF d hd).2.2
    constructor
    · rintro ⟨w, w₁, w₂, e₁, e₂, h0, h1, h2⟩
      exact ⟨hp.mem_iff.1 (List.mem_map.2 ⟨_, h0, rfl⟩),
        ⟨e₁, hp.mem_iff.1 (List.mem_map.2 ⟨_, h1, rfl⟩)⟩,
        ⟨e₂, hp.mem_iff.1 (List.mem_map.2 ⟨_, h2, rfl⟩)⟩⟩
    · rintro ⟨h0, ⟨e₁, h1⟩, ⟨e₂, h2⟩⟩
      obtain ⟨s₀, hs₀, he₀⟩ := List.mem_map.1 (hp.mem_iff.2 h0)
      obtain ⟨s₁, hs₁, he₁⟩ := List.mem_map.1 (hp.mem_iff.2 h1)
      obtain ⟨s₂, hs₂, he₂⟩ := List.mem_map.1 (hp.mem_iff.2 h2)
      obtain ⟨a₀, w, b₀⟩ := s₀
      obtain ⟨a₁, w₁, b₁⟩ := s₁
      obtain ⟨a₂, w₂, b₂⟩ := s₂
      simp only [Prod.mk.injEq] at he₀ he₁ he₂
      obtain ⟨rfl, rfl⟩ := he₀
      obtain ⟨rfl, rfl⟩ := he₁
      obtain ⟨rfl, rfl⟩ := he₂
      exact ⟨w, w₁, w₂, _, _, hs₀, hs₁, hs₂⟩
  by_cases hc : (End.cap c, End.leg v 0) ∈ F ∧ (∃ e₁, (End.leg v 1, e₁) ∈ F) ∧
      ∃ e₂, (End.leg v 2, e₂) ∈ F
  · have e : opLin K (ArrowOp.revDiscTerms v c) r =
        ((auxLin K (Sum.inl (Sum.inl (End.cap N)))).comp
          ((auxLin K (Sum.inl (Sum.inl (End.cap c)))).comp
            ((opLin K (ArrowOp.discTerms v c)).comp
              ((auxLin K (Sum.inl (Sum.inl (End.leg v 2)))).comp
                ((auxLin K (Sum.inl (Sum.inl (End.leg v 1)))).comp
                  (auxLin K (Sum.inl (Sum.inl (End.leg v 0))))))))) r := by
      refine apply_eq_apply_of_forall_support K fun d hd => ?_
      obtain ⟨w, w₁, w₂, e₁, e₂, h0, h1, h2⟩ := (hiff d hd).2 hc
      rw [opLin_revDiscTerms_single K (hF d hd).1 h0 h1 h2, (hF d hd).2.1]
      rfl
    rw [e]
    exact map_mem_span_arrowRel K o (hS _) (map_mem_span_arrowRel K o (hS _)
      (map_mem_span_arrowRel K o hD (map_mem_span_arrowRel K o (hS _)
        (map_mem_span_arrowRel K o (hS _) (hS _ r hr)))))
  · have e : opLin K (ArrowOp.revDiscTerms v c) r = opLin K (fun d => [(1, d)]) r :=
      opLin_congr K fun d hd hdv =>
        revDiscTerms_eq_of_not_exists hdv fun h => hc ((hiff d hd).1 h)
    rw [e, opLin_id_of_valid K fun d hd => (hF d hd).1]
    exact Submodule.subset_span hr

end ArrowSpace

end WFoamB
