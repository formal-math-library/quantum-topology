import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Cover

/-!
# Exchanges along short edges

When crossings move to the other ends of a set of disjoint edges, a flow is shifted by changing it
on these edges alone, so that every visit keeps what it adds to the net flow of its crossing. This
carries cycles to cycles. If it also keeps intersection numbers, then the complexity is kept, and
so is fitting for labels that are one on these edges. Slides of crossings past points on no
crossing are of this kind, and they keep flat labels flat.
-/

noncomputable section

open Function
open Equiv (swap)

namespace Canon.PairedPoints

variable {Q : Type*} {G G' : PairedPoints Q} {τ : Equiv.Perm Q}

namespace MovedBy

variable {s : Q → Q} (h : G.MovedBy G' s)

include h

/-- Moving back by the same involution. -/
lemma symm : G'.MovedBy G s :=
  ⟨h.involutive, fun q => by rw [h.mate_eq, h.involutive, h.involutive],
    fun q => by rw [h.over_eq, h.involutive], fun q => by rw [h.positive_eq, h.involutive]⟩

/-- The mates of moved points. -/
lemma mate_apply (q : Q) : G'.mate (s q) = s (G.mate q) := by rw [h.mate_eq, h.involutive]

/-- The directions of turning at moved points. -/
lemma flips_apply (q : Q) : G'.flips (s q) = G.flips q := by
  simp only [flips, h.positive_eq, h.over_eq, h.involutive q]

/-- The weights of moved points. -/
lemma weight_apply (q : Q) : G'.weight (s q) = G.weight q := by simp only [weight, h.flips_apply]

/-- Turning at moved points. -/
lemma turn_apply (q : Q) (o : Bool) :
    G'.turn (s q, o) = (s (G.turn (q, o)).1, (G.turn (q, o)).2) := by
  by_cases hq : G.mate q = q
  · simp [turn, h.mate_apply, hq]
  · simp [turn, h.mate_apply, h.flips_apply, hq, h.involutive.injective.eq_iff]

end MovedBy

open Classical in
/-- A flow changed on the edges that leave the points in `M`, so that the two ends of each of
them exchange their net flows. -/
def shift (τ : Equiv.Perm Q) (M : Set Q) : (Q →₀ ℚ) →ₗ[ℚ] (Q →₀ ℚ) where
  toFun c := c + (Finsupp.mapDomain τ c + Finsupp.mapDomain τ.symm c - 2 • c).filter (· ∈ M)
  map_add' a b := by
    ext q
    simp [Finsupp.filter_apply, Finsupp.mapDomain_equiv_apply]
    split_ifs <;> ring
  map_smul' r a := by
    ext q
    simp [Finsupp.filter_apply, Finsupp.mapDomain_equiv_apply]
    split_ifs <;> ring

open Classical in
/-- The values of a shifted flow. -/
lemma shift_apply (M : Set Q) (c : Q →₀ ℚ) (q : Q) :
    shift τ M c q = if q ∈ M then c (τ.symm q) + c (τ q) - c q else c q := by
  by_cases hq : q ∈ M <;>
    simp [shift, Finsupp.mapDomain_equiv_apply, hq]
  ring

variable (G G' τ) in
/-- `G'` is `G` with the crossings at the two ends of each edge that leaves a point in `M`
exchanged, these edges having no end in common. -/
structure IsExchange (M : Set Q) (s : Q → Q) : Prop where
  moved : G.MovedBy G' s
  apply_mem : ∀ m ∈ M, s m = τ m
  next_not_mem : ∀ m ∈ M, τ m ∉ M
  apply_other : ∀ q, q ∉ M → τ.symm q ∉ M → s q = q

namespace IsExchange

variable {M : Set Q} {s : Q → Q} (h : G.IsExchange G' τ M s)

include h

/-- An exchange read backwards. -/
lemma symm : G'.IsExchange G τ M s :=
  ⟨h.moved.symm, h.apply_mem, h.next_not_mem, h.apply_other⟩

/-- The far end of an exchanged edge moves back. -/
lemma apply_next {m : Q} (hm : m ∈ M) : s (τ m) = m := by
  rw [← h.apply_mem m hm, h.moved.involutive]

/-- The point before an exchanged edge is not exchanged forwards. -/
lemma symm_not_mem {m : Q} (hm : m ∈ M) : τ.symm m ∉ M := fun h' =>
  h.next_not_mem _ h' (by rwa [Equiv.apply_symm_apply])

/-- Shifting twice gives back the flow. -/
lemma shift_shift (c : Q →₀ ℚ) : shift τ M (shift τ M c) = c := by
  ext q
  by_cases hq : q ∈ M
  · simp only [shift_apply, hq, h.symm_not_mem hq, h.next_not_mem q hq, if_true, if_false]
    ring
  · simp [shift_apply, hq]

/-- The shifted flow at the near end of an exchanged edge, read at the crossing that moved. -/
lemma shift_mem {m : Q} (hm : m ∈ M) (c : Q →₀ ℚ) : shift τ M c (s m) = c (τ m) := by
  simp [h.apply_mem m hm, shift_apply, h.next_not_mem m hm]

/-- The shifted flow at the far end of an exchanged edge, read at the crossing that moved. -/
lemma shift_next {m : Q} (hm : m ∈ M) (c : Q →₀ ℚ) :
    shift τ M c (s (τ m)) = c (τ m) - (c m - c (τ.symm m)) := by
  simp [h.apply_next hm, shift_apply, hm]
  ring

/-- Every visit keeps what it adds to the net flow. -/
lemma shift_sub (c : Q →₀ ℚ) (q : Q) :
    shift τ M c (s q) - shift τ M c (τ.symm (s q)) = c q - c (τ.symm q) := by
  by_cases hq : q ∈ M
  · simp [shift_apply, h.apply_mem q hq, hq, h.next_not_mem q hq]
    ring
  by_cases hq' : τ.symm q ∈ M
  · have e : s q = τ.symm q := by
      have := h.apply_next hq'
      rwa [Equiv.apply_symm_apply] at this
    simp [e, shift_apply, hq', h.symm_not_mem hq']
    ring
  · simp [h.apply_other q hq hq', shift_apply, hq, hq']

/-- The net flow of a shifted flow at a moved crossing. -/
lemma netFlow_shift (c : Q →₀ ℚ) (q : Q) :
    G'.netFlow τ (s q) (shift τ M c) = G.netFlow τ q c := by
  have := h.shift_sub c q
  have := h.shift_sub c (G.mate q)
  rw [netFlow_apply, netFlow_apply, h.moved.mate_apply]
  linarith

/-- Shifting carries cycles to cycles. -/
lemma shift_mem_cycles {c : Q →₀ ℚ} (hc : c ∈ G.cycles τ) : shift τ M c ∈ G'.cycles τ := by
  refine (G'.mem_cycles τ).2 fun q => ?_
  rw [← h.moved.involutive q, h.netFlow_shift]
  exact (G.mem_cycles τ).1 hc _

/-- The contribution of a moved visit to the intersection number of shifted flows. -/
lemma crossTerm_shift (a b : Q →₀ ℚ) (q : Q) :
    G'.crossTerm τ (s q) (shift τ M a) (shift τ M b) = G.weight q *
      ((shift τ M a (s q) - shift τ M a (s (G.mate q)) + (a (G.mate q) - a (τ.symm (G.mate q)))) *
          (shift τ M b (s q) + shift τ M b (s (G.mate q))) -
        (shift τ M b (s q) - shift τ M b (s (G.mate q)) + (b (G.mate q) - b (τ.symm (G.mate q)))) *
          (shift τ M a (s q) + shift τ M a (s (G.mate q)))) := by
  have ha := h.shift_sub a (G.mate q)
  have hb := h.shift_sub b (G.mate q)
  simp only [crossTerm, turnFlow_apply, totalFlow_apply, h.moved.mate_apply, h.moved.weight_apply]
  rw [← ha, ← hb]
  ring

/-- A visit that does not move, with a mate that does not move, adds as much as before. -/
lemma crossTerm_shift_eq {a b : Q →₀ ℚ} {q : Q}
    (hq : shift τ M a (s q) = a q ∧ shift τ M b (s q) = b q)
    (hm : shift τ M a (s (G.mate q)) = a (G.mate q) ∧ shift τ M b (s (G.mate q)) = b (G.mate q)) :
    G'.crossTerm τ (s q) (shift τ M a) (shift τ M b) = G.crossTerm τ q a b := by
  rw [h.crossTerm_shift, hq.1, hq.2, hm.1, hm.2]
  simp only [crossTerm, turnFlow_apply, totalFlow_apply]
  ring

/-- The intersection number of shifted flows is summed over the visits before the exchange. -/
lemma inter_shift (a b : Q →₀ ℚ) :
    G'.inter τ (shift τ M a) (shift τ M b) - G.inter τ a b =
      ∑ᶠ q, (G'.crossTerm τ (s q) (shift τ M a) (shift τ M b) - G.crossTerm τ q a b) := by
  let σ : Equiv.Perm Q := h.moved.involutive.toPerm
  have hfin := G'.support_crossTerm_finite τ (shift τ M a) (shift τ M b)
  rw [finsum_sub_distrib (f := fun q => G'.crossTerm τ (s q) (shift τ M a) (shift τ M b))
    (hfin.preimage σ.injective.injOn) (G.support_crossTerm_finite τ a b),
    inter_apply, inter_apply, ← finsum_comp_equiv σ]
  rfl

/-- When the intersection numbers of cycles are kept, so is their rank. -/
lemma formRank_eq [Finite Q] (hinter : ∀ a ∈ G.cycles τ, ∀ b ∈ G.cycles τ,
    G'.inter τ (shift τ M a) (shift τ M b) = G.inter τ a b) :
    G'.formRank τ = G.formRank τ := by
  refine le_antisymm ?_ ?_
  · refine finrank_range_le_of_factor (G.inter τ) _ _ ((shift τ M).comp (G'.cycles τ).subtype)
      (G.cycles τ).subtype (fun a b => ?_) (fun _ _ => rfl) ?_
    · simp only [cycleForm, LinearMap.compl₁₂_apply, Submodule.coe_subtype, LinearMap.comp_apply]
      rw [← hinter _ (h.symm.shift_mem_cycles a.2) _ (h.symm.shift_mem_cycles b.2), h.shift_shift,
        h.shift_shift]
    · rintro _ ⟨a, rfl⟩
      exact ⟨⟨_, h.symm.shift_mem_cycles a.2⟩, rfl⟩
  · refine finrank_range_le_of_factor (G'.inter τ) _ _ ((shift τ M).comp (G.cycles τ).subtype)
      (G'.cycles τ).subtype (fun a b => (hinter _ a.2 _ b.2).symm) (fun _ _ => rfl) ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, h.shift_mem_cycles a.2⟩, rfl⟩

/-- An exchange keeps the pieces. -/
lemma pieceSetoid_eq : G'.pieceSetoid τ = G.pieceSetoid τ := by
  suffices key : ∀ {A B : PairedPoints Q}, A.IsExchange B τ M s →
      B.pieceSetoid τ ≤ A.pieceSetoid τ from le_antisymm (key h) (key h.symm)
  intro A B hAB
  have hmove : ∀ q, A.pieceSetoid τ q (s q) := fun q => by
    by_cases hq : q ∈ M
    · exact Relation.EqvGen.rel _ _ (Or.inl (hAB.apply_mem q hq).symm)
    by_cases hq' : τ.symm q ∈ M
    · have e : s q = τ.symm q := by
        have := hAB.apply_next hq'
        rwa [Equiv.apply_symm_apply] at this
      rw [e]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (τ.apply_symm_apply q)))
    · rw [hAB.apply_other q hq hq']
  refine B.pieceSetoid_le τ (fun q => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun q => ?_
  rw [hAB.moved.mate_eq]
  exact (A.pieceSetoid τ).trans (hmove q)
    ((A.pieceSetoid τ).trans (Relation.EqvGen.rel _ _ (Or.inr rfl)) (hmove _))

/-- When the intersection numbers of cycles are kept, so is the complexity. -/
lemma complexity_eq [Finite Q] (hinter : ∀ a ∈ G.cycles τ, ∀ b ∈ G.cycles τ,
    G'.inter τ (shift τ M a) (shift τ M b) = G.inter τ a b) :
    G'.complexity τ = G.complexity τ := by
  rw [complexity, complexity, h.formRank_eq hinter, numPieces, numPieces, h.pieceSetoid_eq]

variable {Γ Ω A : Type*} [Group Γ] [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A] {ℓ : Q → Γ}

/-- An exchange along edges with label one lifts to the covering. -/
lemma cover (hone : ∀ m ∈ M, ℓ m = 1) :
    (G.cover Ω).IsExchange (G'.cover Ω) (coverNext τ ℓ Ω) {x | x.1 ∈ M} (Prod.map s id) where
  moved := ⟨fun x => Prod.ext (h.moved.involutive x.1) rfl,
    fun x => Prod.ext (h.moved.mate_eq x.1) rfl, fun x => h.moved.over_eq x.1,
    fun x => h.moved.positive_eq x.1⟩
  apply_mem x hx := Prod.ext (h.apply_mem x.1 hx) (by simp [hone x.1 hx])
  next_not_mem x hx := h.next_not_mem x.1 hx
  apply_other x hx hx' := Prod.ext (h.apply_other x.1 hx hx') rfl

/-- When the intersection numbers in the covering are kept, so is fitting. -/
lemma fits_iff (hone : ∀ m ∈ M, ℓ m = 1) {Φ : Γ → Ω → A} (hΦ : IsActionCocycle Φ)
    (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ)
    (hinter : ∀ a ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω),
      ∀ b ∈ (G.cover Ω).cycles (coverNext τ ℓ Ω),
        (G'.cover Ω).inter (coverNext τ ℓ Ω) (shift (coverNext τ ℓ Ω) {x | x.1 ∈ M} a)
          (shift (coverNext τ ℓ Ω) {x | x.1 ∈ M} b) = (G.cover Ω).inter (coverNext τ ℓ Ω) a b) :
    G'.Fits τ ℓ Φ B ↔ G.Fits τ ℓ Φ B := by
  set T := coverNext τ ℓ Ω
  set N : Set (Q × Ω) := {x | x.1 ∈ M}
  have hc := h.cover (Ω := Ω) hone
  have hval : ∀ c, coverValue ℓ Φ (shift T N c) = coverValue ℓ Φ c := fun c => by
    classical
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_eq_left]
    rw [coverValue, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    simp [hone x.1 hx.2, hΦ.one]
  constructor <;> intro hf a ha b hb
  · rw [← hinter a ha b hb, hf _ (hc.shift_mem_cycles ha) _ (hc.shift_mem_cycles hb), hval, hval]
  · have ha' := hc.symm.shift_mem_cycles ha
    have hb' := hc.symm.shift_mem_cycles hb
    have := hinter _ ha' _ hb'
    rw [hc.shift_shift, hc.shift_shift, hf _ ha' _ hb'] at this
    rw [this, hval, hval]

omit [Group Γ] [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A] in
/-- Exchanges past points on no crossing keep intersection numbers. -/
lemma inter_eq_of_free (hfree : ∀ m ∈ M, G.mate (τ m) = τ m)
    {a b : Q →₀ ℚ} (ha : a ∈ G.cycles τ) (hb : b ∈ G.cycles τ) :
    G'.inter τ (shift τ M a) (shift τ M b) = G.inter τ a b := by
  rw [← sub_eq_zero, h.inter_shift]
  refine finsum_eq_zero_of_forall_eq_zero fun q => sub_eq_zero.2 ?_
  by_cases hq : G.mate q = q
  · have hq' : G'.mate (s q) = s q := by rw [h.moved.mate_apply, hq]
    rw [G.crossTerm_eq_zero τ ha hb hq,
      G'.crossTerm_eq_zero τ (h.shift_mem_cycles ha) (h.shift_mem_cycles hb) hq']
  have key : ∀ p, G.mate p ≠ p → ∀ c ∈ G.cycles τ, shift τ M c (s p) = c p := by
    intro p hp c hc
    by_cases hM : p ∈ M
    · rw [h.shift_mem hM, ← G.apply_symm_of_mem_cycles τ hc (hfree p hM), Equiv.symm_apply_apply]
    by_cases hM' : τ.symm p ∈ M
    · exact (hp (by have := hfree _ hM'; rwa [Equiv.apply_symm_apply] at this)).elim
    · simp [h.apply_other p hM hM', shift_apply, hM]
  have hq₂ : G.mate (G.mate q) ≠ G.mate q := G.mate_ne_iff.2 hq
  exact h.crossTerm_shift_eq ⟨key q hq a ha, key q hq b hb⟩
    ⟨key _ hq₂ a ha, key _ hq₂ b hb⟩

end IsExchange

section Flat

variable {Γ : Type*} [Group Γ] {ℓ : Q → Γ}

/-- To see that labels stay flat it is enough to compare the ends of the edges that are kept. -/
lemma isFlat_of_inner {H : Q × Bool → Γ}
    (hH : ∀ s, H (G.face τ s) = endLabel τ ℓ s * H s) (h' : Q × Bool → Γ) (I : Set (Q × Bool))
    (hI : ∀ e, edgeEnd τ e ∈ I ↔ e ∈ I)
    (hout : ∀ e, e ∉ I → h' e = H e ∧ h' (G'.turn e) = H (G.turn e))
    (hin : ∀ e ∈ I, endLabel τ ℓ e = 1 ∧ h' (G'.face τ e) = h' e) :
    G'.IsFlat τ ℓ := by
  refine ⟨h', fun e => ?_⟩
  by_cases he : e ∈ I
  · rw [(hin e he).1, (hin e he).2, one_mul]
  · rw [face_apply, (hout _ (mt (hI e).1 he)).2, (hout e he).1, ← face_apply, hH]

/-- Labels that are one on the edge of a slide stay flat, in whichever direction it goes. -/
private lemma isFlat_slide [DecidableEq Q] {a b : Q} {o : Bool}
    (hm : G.MovedBy G' (swap a b)) (ha : G.mate a ≠ a) (hb : G.mate b = b)
    (he : edgeEnd τ (a, o) = (b, !o)) (hl : endLabel τ ℓ (a, o) = 1)
    (hl' : endLabel τ ℓ (b, !o) = 1) (hf : G.IsFlat τ ℓ) : G'.IsFlat τ ℓ := by
  obtain ⟨H, hH⟩ := hf
  have hab : a ≠ b := fun e => ha (e ▸ hb)
  have hma : G.mate a ≠ b := fun e => hab (by rw [← G.mate_mate a, e, hb])
  have he' : edgeEnd τ (b, !o) = (a, o) := by rw [← he, edgeEnd_edgeEnd]
  have htb : ∀ o', G.turn (b, o') = (b, !o') := fun o' => by simp [turn, hb]
  have htb' : ∀ o', G'.turn (a, o') = (a, !o') := fun o' => by
    have := hm.turn_apply b o'
    rwa [Equiv.swap_apply_right, htb, Equiv.swap_apply_right] at this
  -- the two inner relations
  have r₁ : H (b, o) = H (a, o) := by
    have := hH (a, o)
    rwa [face_apply, he, htb, Bool.not_not, hl, one_mul] at this
  have r₂ : H (G.turn (a, o)) = H (b, !o) := by
    have := hH (b, !o)
    rwa [face_apply, he', hl', one_mul] at this
  let k : Q × Bool → Γ := fun e =>
    if e.1 = b then H (a, e.2) else
      if e.1 = a then (if e.2 = o then H (G.turn (a, !o)) else H (a, !o)) else H e
  have hkb : ∀ o', k (b, o') = H (a, o') := fun o' => if_pos rfl
  have hka : k (a, !o) = H (a, !o) ∧ k (a, o) = H (G.turn (a, !o)) := by
    simp [k, hab]
  have hk : ∀ q o', q ≠ a → q ≠ b → k (q, o') = H (q, o') := fun q o' h₁ h₂ => by
    simp [k, h₁, h₂]
  -- turning at the moved crossing
  have htk : ∀ o', k (G'.turn (b, o')) = H (G.turn (a, o')) := fun o' => by
    have e := hm.turn_apply a o'
    rw [Equiv.swap_apply_left] at e
    have hne : (G.turn (a, o')).1 = G.mate a := by simp [turn, ha]
    rw [e, hne, Equiv.swap_apply_of_ne_of_ne ha hma, hk _ _ ha hma]
    exact congrArg H (Prod.ext hne.symm rfl)
  refine isFlat_of_inner hH k {(a, o), (b, !o)} (fun e => ?_) (fun e hn => ?_) fun e hi => ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h)
    · exact Or.inr (by rw [← edgeEnd_edgeEnd τ e, h, he])
    · exact Or.inl (by rw [← edgeEnd_edgeEnd τ e, h, he'])
    · exact Or.inr (by rw [h, he])
    · exact Or.inl (by rw [h, he'])
  · obtain ⟨q, o'⟩ := e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hn
    by_cases hqa : q = a
    · subst hqa
      have : o' = !o := by have := hn.1 rfl; cases o <;> cases o' <;> simp_all
      subst this
      exact ⟨hka.1, by rw [htb', Bool.not_not, hka.2]⟩
    by_cases hqb : q = b
    · subst hqb
      have : o' = o := by have := hn.2 rfl; cases o <;> cases o' <;> simp_all
      subst this
      exact ⟨by rw [hkb, r₁], by rw [htk, r₂, htb]⟩
    refine ⟨hk q o' hqa hqb, ?_⟩
    have e := hm.turn_apply q o'
    rw [Equiv.swap_apply_of_ne_of_ne hqa hqb] at e
    rw [e]
    by_cases hta : (G.turn (q, o')).1 = a
    · rw [hta, Equiv.swap_apply_left, hkb]
      exact congrArg H (Prod.ext hta.symm rfl)
    · have htb₂ : (G.turn (q, o')).1 ≠ b := by
        simp only [turn]
        split
        · exact hqb
        · exact fun e => hqb ((G.mate_mate q).symm.trans ((congrArg G.mate e).trans hb))
      rw [Equiv.swap_apply_of_ne_of_ne hta htb₂, hk _ _ hta htb₂]
  · rcases hi with rfl | rfl
    · refine ⟨hl, ?_⟩
      rw [face_apply, he, htk, hka.2]
    · refine ⟨hl', ?_⟩
      rw [face_apply, he', htb', hka.1, hkb]

end Flat

namespace SlideData

variable [DecidableEq Q] {q : Q} (h : G.SlideData G' τ q)

include h

/-- A slide moves to another point. -/
lemma next_ne : τ q ≠ q := fun e => h.mate_ne (by rw [← e, h.mate_next, e])

/-- A slide is an exchange along one edge. -/
lemma isExchange : G.IsExchange G' τ {q} (swap q (τ q)) where
  moved := h.moved
  apply_mem := by simp
  next_not_mem := by simpa using h.next_ne
  apply_other x hx hx' := by
    simp only [Set.mem_singleton_iff, Equiv.symm_apply_eq] at hx hx'
    exact Equiv.swap_apply_of_ne_of_ne hx hx'

variable {Γ : Type*} [Group Γ]

/-- A gauge makes the label of a slide one and suits the crossings before it. -/
lemma exists_gauge (ℓ : Q → Γ) :
    ∃ g : Q → Γ, (∀ p, g (G.mate p) = g p) ∧ gaugeLabel τ ℓ g q = 1 := by
  refine ⟨update 1 (τ q) (ℓ q)⁻¹, fun p => ?_, ?_⟩
  · by_cases hp : p = τ q
    · rw [hp, h.mate_next]
    · have : G.mate p ≠ τ q := fun e => hp (by rw [← G.mate_mate p, e, h.mate_next])
      simp [hp, this]
  · simp [gaugeLabel, h.next_ne.symm]

/-- A gauge makes the label of a slide one and suits the crossings after it. -/
lemma exists_gauge' (ℓ : Q → Γ) :
    ∃ g : Q → Γ, (∀ p, g (G'.mate p) = g p) ∧ gaugeLabel τ ℓ g q = 1 := by
  have hq : G'.mate q = q := by
    have := h.moved.mate_apply (τ q)
    rwa [Equiv.swap_apply_right, h.mate_next, Equiv.swap_apply_right] at this
  refine ⟨update 1 q (ℓ q), fun p => ?_, ?_⟩
  · by_cases hp : p = q
    · rw [hp, hq]
    · have : G'.mate p ≠ q := fun e => hp (by rw [← G'.mate_mate p, e, hq])
      simp [hp, this]
  · simp [gaugeLabel, h.next_ne]

variable {ℓ : Q → Γ} (hone : ℓ q = 1)

include hone

/-- With label one on its edge, a slide keeps flatness. -/
lemma isFlat_iff : G'.IsFlat τ ℓ ↔ G.IsFlat τ ℓ := by
  have hm : G'.MovedBy G (swap (τ q) q) := by rw [Equiv.swap_comm]; exact h.moved.symm
  have hr := h.moved.mate_apply q
  have hq := h.moved.mate_apply (τ q)
  rw [Equiv.swap_apply_left] at hr
  rw [Equiv.swap_apply_right, h.mate_next, Equiv.swap_apply_right] at hq
  refine ⟨isFlat_slide (o := false) hm ?_ hq ?_ ?_ ?_,
    isFlat_slide (o := true) h.moved h.mate_ne h.mate_next ?_ ?_ ?_⟩
  · rw [hr]
    intro e
    exact h.mate_ne ((Equiv.injective _) (e.trans (Equiv.swap_apply_left q (τ q)).symm))
  all_goals simp [endLabel, hone]

/-- With label one on its edge, a slide keeps fitting. -/
lemma fits_iff {Ω A : Type*} [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A] {Φ : Γ → Ω → A}
    (hΦ : IsActionCocycle Φ) {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ} :
    G'.Fits τ ℓ Φ B ↔ G.Fits τ ℓ Φ B := by
  have hone' : ∀ m ∈ ({q} : Set Q), ℓ m = 1 := by simp [hone]
  refine h.isExchange.fits_iff hone' hΦ B fun a ha b hb =>
    (h.isExchange.cover hone').inter_eq_of_free (fun x hx => ?_) ha hb
  have hx : x.1 = q := hx
  simp [hx, hone, h.mate_next]

omit hone in
/-- A slide keeps the complexity. -/
lemma complexity_eq [Finite Q] : G'.complexity τ = G.complexity τ :=
  h.isExchange.complexity_eq fun _ ha _ hb => h.isExchange.inter_eq_of_free
    (by simp [h.mate_next]) ha hb

end SlideData

end Canon.PairedPoints
