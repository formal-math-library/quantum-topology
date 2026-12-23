import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Successor
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Visits
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value

/-!
# A positive letter deleted from a closed word

Smoothing the crossing of a positive letter of a closed-up word with its directions gives the
closure of the word without the letter, as long as each of the two positions of the letter keeps
another crossing.

## Main results

* `Canon.BraidWord.nextCrossing_deleteLetter`: the crossing that follows one after the deletion.
* `Canon.BraidWord.isVisitList_deleteLetter`: a list of visits of the smoothed diagram is one of
  the shorter word.
-/

noncomputable section

open Set

namespace Canon.BraidWord

open BraidGroup LinkDiagram

variable {n : ℕ} {w w' : BraidWord n} {e : Fin w'.length → Fin w.length}

theorem touches_deleteLetter (hget : ∀ d, w.get (e d) = w'.get d) (d : Fin w'.length) (p : Fin n) :
    w.Touches (e d) p ↔ w'.Touches d p := by
  unfold Touches
  rw [hget]

/-- With a letter deleted the next crossing in a position is the old one, or the one after it. -/
theorem nextCrossing_deleteLetter (he : StrictMono e) (hget : ∀ d, w.get (e d) = w'.get d)
    {c : Fin w.length} (hrange : ∀ d, d ∈ range e ↔ d ≠ c) {p : Fin n} {d : Fin w'.length}
    (hd : w'.Touches d p) :
    e (w'.nextCrossing p d) =
      if w.nextCrossing p (e d) = c then w.nextCrossing p c else w.nextCrossing p (e d) := by
  have hT := touches_deleteLetter (w := w) (w' := w') hget
  have hcne : ∀ d, e d ≠ c := fun d => (hrange _).1 ⟨d, rfl⟩
  have hd' := (hT d p).2 hd
  have hx := w.touches_nextCrossing hd'
  split_ifs with hxc
  · rw [hxc] at hx
    have hy := w.touches_nextCrossing hx
    have hyc : w.nextCrossing p c ≠ c := fun h =>
      hcne d ((w.nextCrossing p).injective (hxc.trans h.symm))
    obtain ⟨y, hy'⟩ := (hrange _).2 hyc
    rw [← hy']
    refine congrArg e (nextCrossing_eq hd ((hT y p).1 (hy' ▸ hy)) ?_)
    rcases nextCrossing_spec hd' with ⟨h₁, b₁⟩ | ⟨a₁, b₁⟩ <;> rw [hxc] at * <;>
      rcases nextCrossing_spec hx with ⟨h₂, b₂⟩ | ⟨a₂, b₂⟩ <;> rw [← hy'] at *
    · refine .inl ⟨he.lt_iff_lt.1 (h₁.trans h₂), fun j j₁ j₂ hj => ?_⟩
      rcases lt_trichotomy (e j) c with h | h | h
      exacts [b₁ _ (he j₁) h ((hT j p).2 hj), hcne j h, b₂ _ h (he j₂) ((hT j p).2 hj)]
    · refine .inr ⟨fun j j₁ hj => ?_, fun j j₂ hj => b₂ _ (he j₂) ((hT j p).2 hj)⟩
      rcases lt_trichotomy (e j) c with h | h | h
      exacts [b₁ _ (he j₁) h ((hT j p).2 hj), hcne j h, a₂ _ h ((hT j p).2 hj)]
    · refine .inr ⟨fun j j₁ hj => a₁ _ (he j₁) ((hT j p).2 hj), fun j j₂ hj => ?_⟩
      rcases lt_trichotomy (e j) c with h | h | h
      exacts [b₁ _ h ((hT j p).2 hj), hcne j h, b₂ _ h (he j₂) ((hT j p).2 hj)]
    · rcases lt_trichotomy (e d) c with h | h | h
      exacts [(b₁ _ h hd').elim, (hcne d h).elim, (a₂ _ h hd').elim]
  · obtain ⟨y, hy⟩ := (hrange _).2 hxc
    rw [← hy]
    refine congrArg e (nextCrossing_eq hd ((hT y p).1 (hy ▸ hx)) ?_)
    rcases nextCrossing_spec hd' with ⟨h, b⟩ | ⟨a', b⟩ <;> rw [← hy] at *
    · exact .inl ⟨he.lt_iff_lt.1 h, fun j j₁ j₂ hj => b _ (he j₁) (he j₂) ((hT j p).2 hj)⟩
    · exact .inr ⟨fun j j₁ hj => a' _ (he j₁) ((hT j p).2 hj),
        fun j j₂ hj => b _ (he j₂) ((hT j p).2 hj)⟩

/-- Two crossings in one position are never joined to themselves there. -/
theorem edge_fst_ne {c d : Fin w.length} (s : Fin 4) (hd : w.Touches d (w.slotPos (c, s)))
    (hne : d ≠ c) : (w.closureDiagram.edge (c, s)).1 ≠ c := by
  intro h
  have hp := w.touches_slotPos (c, s)
  have hc : w.nextCrossing (w.slotPos (c, s)) c = c := by
    change (if w.slotIsOut (c, s) then w.nextCrossing (w.slotPos (c, s)) c
      else (w.nextCrossing (w.slotPos (c, s))).symm c) = c at h
    split at h
    · exact h
    · exact ((Equiv.symm_apply_eq _).1 h).symm
  rcases nextCrossing_spec hp with ⟨hlt, -⟩ | ⟨ha, hb⟩
  · exact hlt.ne hc.symm
  · rw [hc] at hb
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [hb d hlt hd, ha d hlt hd]

variable {c : Fin w.length}

/-- Following an edge past a deleted positive letter gives the edge of the shorter word. -/
theorem bypass_deleteLetter (he : StrictMono e) (hget : ∀ d, w.get (e d) = w'.get d)
    (hrange : ∀ d, d ∈ range e ↔ d ≠ c) (hb : (w.get c).2 = true)
    (y : Fin w'.length × Fin 4) :
    w.closureDiagram.bypass c false (Prod.map e id y) =
      Prod.map e id (w'.closureDiagram.edge y) := by
  have hcne : ∀ d, e d ≠ c := fun d => (hrange _).1 ⟨d, rfl⟩
  have hmap : ∀ (d : Fin w'.length) (o : Bool) (p : Fin n),
      slotOf w (e d) o p = Prod.map e id (slotOf w' d o p) := fun d o p =>
    slotOf_map (congrArg Prod.snd (hget d)) (by rw [hget])
  refine forall_of_out (w := w') (P := fun y => w.closureDiagram.bypass c false (Prod.map e id y) =
    Prod.map e id (w'.closureDiagram.edge y)) (fun d p hd => ?_) (fun y hy => ?_) y
  · have hd' := (touches_deleteLetter (w := w) hget d p).2 hd
    have hedge : w.closureDiagram.edge (slotOf w (e d) true p) =
        slotOf w (w.nextCrossing p (e d)) false p := edge_slotOf_out hd'
    have hnext := nextCrossing_deleteLetter he hget hrange hd
    rw [edge_slotOf_out hd]
    erw [← hmap, ← hmap, hnext]
    unfold UnorientedDiagram.bypass
    by_cases hxc : w.nextCrossing p (e d) = c
    · rw [if_pos hxc]
      have hc : w.Touches c p := hxc ▸ w.touches_nextCrossing hd'
      have hpass : w.closureDiagram.arcPartner false (slotOf w c false p) = slotOf w c true p := by
        simp only [UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner, slotOf, hb]
        cases decide (p = right (w.get c).1) <;> rfl
      have hne : w.nextCrossing p c ≠ c := fun h =>
        hcne d ((w.nextCrossing p).injective (hxc.trans h.symm))
      rw [hxc] at hedge
      rw [if_neg (by erw [hedge]; exact not_not.2 rfl)]
      erw [hedge, hpass, edge_slotOf_out hc]
      exact if_pos hne
    · rw [if_neg hxc, if_pos (by erw [hedge]; exact hxc)]
      exact hedge
  · have hinv : w.closureDiagram.bypass c false
        (w.closureDiagram.bypass c false (Prod.map e id y)) = Prod.map e id y :=
      (UnorientedDiagram.bypass_spec (D := w.closureDiagram.toUnorientedDiagram) c false
        (x := Prod.map e id y) (hcne y.1)).2.1
    erw [← hy, hinv, w'.closureDiagram.edge_edge]

/-- The visits of the diagram with a positive crossing smoothed along its directions are visits
of the closure of the word without that letter, if each position of the letter keeps another
crossing. -/
theorem isVisitList_deleteLetter (he : StrictMono e) (hget : ∀ d, w.get (e d) = w'.get d)
    (hrange : ∀ d, d ∈ range e ↔ d ≠ c) (hb : (w.get c).2 = true)
    (hother : ∀ p, w.Touches c p → ∃ d, d ≠ c ∧ w.Touches d p) {L : Link}
    {M : Fin w.length × Bool → Fin L.numComponents × ℝ}
    (h : (w.closureDiagram.smooth c).IsVisitList L
      (M ∘ Prod.map (w.closureDiagram.unskip c) id)) :
    w'.closureDiagram.IsVisitList L (M ∘ Prod.map e id) := by
  set D := w.closureDiagram
  have hsm : ∀ i : Fin (D.numCrossings - 1), (D.unskip c i : Fin D.numCrossings) ≠ c := fun i =>
    ((skipEquiv c).symm i).2
  choose k hk using fun i => (hrange (D.unskip c i)).2 (hsm i)
  have hkb : Function.Bijective k := ⟨fun i j h => D.unskip_injective c (by rw [← hk, ← hk, h]),
    fun d => ⟨skipEquiv c ⟨e d, (hrange _).1 ⟨d, rfl⟩⟩, he.injective ((hk _).trans
      (congrArg Subtype.val ((skipEquiv c).symm_apply_apply _)))⟩⟩
  let K : Fin (D.smooth c).numCrossings ≃ Fin w'.closureDiagram.numCrossings :=
    Equiv.ofBijective k hkb
  have hpos : ∀ i, w'.closureDiagram.isPositive (K i) = (D.smooth c).isPositive i := fun i => by
    show (w'.get (k i)).2 = (w.get (D.unskip c i)).2
    rw [← hget]
    exact congrArg (fun x => (w.get x).2) (hk i)
  have hunskip : ∀ x : Fin (D.smooth c).numCrossings × Fin 4,
      Prod.map e id (Prod.map K id x : Fin w'.length × Fin 4) = Prod.map (D.unskip c) id x :=
    fun x => Prod.ext (hk x.1) rfl
  have hedge : ∀ x, Prod.map K id ((D.smooth c).edge x) =
      w'.closureDiagram.edge (Prod.map K id x) := fun x => by
    refine (he.injective.prodMap Function.injective_id) ?_
    erw [hunskip, ← bypass_deleteLetter he hget hrange hb, hunskip]
    obtain ⟨z, rfl⟩ := (D.slotsAway c).surjective x
    have hA : (!D.isPositive c) = false := by
      show (!(w.get c).2) = false
      rw [hb]; rfl
    show Prod.map (D.unskip c) id ((D.slotsAway c).permCongr (D.bypassPerm c (!D.isPositive c))
      (D.slotsAway c z)) = _
    rw [hA, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [UnorientedDiagram.slotsAway, LinkDiagram.unskip, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, id, Equiv.symm_apply_apply,
      Equiv.prodSubtypeFstEquivSubtypeProd]
    rfl
  have hperm : ∀ x, Prod.map K id ((D.smooth c).visitPerm x) =
      w'.closureDiagram.visitPerm (Prod.map K id x) := fun x => by
    show Prod.map K id ((D.smooth c).slotVisit ((D.smooth c).edge ((D.smooth c).visitOut x))) =
      w'.closureDiagram.slotVisit (w'.closureDiagram.edge
        (w'.closureDiagram.visitOut (Prod.map K id x)))
    have hout : w'.closureDiagram.visitOut (Prod.map K id x) =
        Prod.map K id ((D.smooth c).visitOut x) := by
      simp [visitOut, outSlot, hpos]
    rw [hout, ← hedge]
    simp [slotVisit, hpos]
  have hMK : ∀ x, (M ∘ Prod.map e id) (Prod.map K id x) =
      (M ∘ Prod.map (D.unskip c) id) x := fun x =>
    congrArg M (Prod.ext (hk x.1) rfl)
  have hsurj : Function.Surjective (Prod.map K (id : Bool → Bool)) := fun y =>
    ⟨(K.symm y.1, y.2), by simp⟩
  refine ⟨fun x y hxy => ?_, fun p => ?_, fun x => ?_, fun i => ?_, fun i => ?_, ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    exact congrArg _ (h.injective ((hMK x).symm.trans (hxy.trans (hMK y))))
  · rw [← h.mem_range p]
    exact ⟨fun ⟨y, hy⟩ => by obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, (hMK x).symm.trans hy⟩,
      fun ⟨x, hx⟩ => ⟨_, (hMK x).trans hx⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj x
    have e₁ := hMK (x.1, !x.2)
    simp only [Prod.map, id] at e₁
    erw [hMK, e₁]
    exact h.partner x
  · obtain ⟨i, rfl⟩ := K.surjective i
    have e₁ := fun b => hMK (i, b)
    simp only [Prod.map, id] at e₁
    unfold upperVisit
    erw [hpos, e₁, e₁]
    exact h.upper_lt i
  · obtain ⟨i, rfl⟩ := K.surjective i
    have e₁ := fun b => hMK (i, b)
    simp only [Prod.map, id] at e₁
    erw [e₁, e₁]
    exact h.sign i
  · have hT := touches_deleteLetter (w := w) (w' := w') hget
    have hfree : w'.closureDiagram.numFreeCircles = D.numFreeCircles := by
      show (Finset.univ.filter fun p => ∀ d, ¬ w'.Touches d p).card =
        (Finset.univ.filter fun p => ∀ d, ¬ w.Touches d p).card
      refine congrArg Finset.card (Finset.filter_congr fun p _ =>
        ⟨fun hp d hd => ?_, fun hp d hd => hp (e d) ((hT d p).2 hd)⟩)
      by_cases hdc : d = c
      · obtain ⟨d', hne, hd'⟩ := hother p (hdc ▸ hd)
        obtain ⟨y, rfl⟩ := (hrange _).2 hne
        exact hp y ((hT y p).1 hd')
      · obtain ⟨y, rfl⟩ := (hrange _).2 hdc
        exact hp y ((hT y p).1 hd)
    have hloops : D.loopsAt c (!D.isPositive c) = 0 := by
      unfold UnorientedDiagram.loopsAt
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro S hS
      simp only [Finset.mem_filter] at hS
      obtain ⟨hS, hall⟩ := hS
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      have hmem : ∀ y, generatedSetoid D.edge (D.arcPartner (!D.isPositive c)) x y → y.1 = c :=
        fun y hy => hall y ((mem_closureUnder_iff D.edge.injective
          (Function.Involutive.injective (D.arcPartner_arcPartner _))).2 hy)
      obtain ⟨a, s⟩ := x
      obtain rfl : a = c := hmem _ (Setoid.refl' _ _)
      obtain ⟨d, hne, hd⟩ := hother _ (w.touches_slotPos (a, s))
      exact edge_fst_ne s hd hne (hmem _ (.rel _ _ (.inl rfl)))
    rw [hfree, ← show (D.smooth c).numFreeCircles = D.numFreeCircles by
      show D.numFreeCircles + D.loopsAt c (!D.isPositive c) = _
      rw [hloops, add_zero], h.free]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun hi y => by obtain ⟨x, rfl⟩ := hsurj y; erw [hMK]; exact hi x,
      fun hi x => hMK x ▸ hi _⟩
  · obtain ⟨x, rfl⟩ := hsurj x
    erw [← hperm, hMK, hMK]
    refine ⟨(h.next_nearest x).1, fun z hz => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj z
    erw [hMK] at hz ⊢
    exact (h.next_nearest x).2 z hz

end Canon.BraidWord

end
