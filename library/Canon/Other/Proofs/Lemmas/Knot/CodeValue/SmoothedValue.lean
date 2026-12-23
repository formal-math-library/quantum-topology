import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothedRuns
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Split
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LoopsAtCrossing

/-!
# A value of a smoothing in the hole at the crossing

The hole of a planar code at a crossing, with the runs directed as in a smoothing and two strands
put into it, gives a value of the smoothed code.

## Main result

* `Canon.LinkDiagram.IsBypassCode.exists_hasValue_smoothing`
-/

noncomputable section

namespace Canon

namespace LinkDiagram

open SlicedTangle CodeValue

/-- The two strands of a smoothing on four ends read clockwise from the first: side by side for
the `B`-smoothing, nested for the `A`-smoothing. -/
def smoothingWord {κ : Type} (b : Bool) (u : Fin 4 → CodeValue.End κ) : Word κ :=
  if b then [⟨[], .cup (u 0), []⟩, ⟨[u 0, (u 0).flip], .cup (u 2), []⟩]
  else [⟨[], .cup (u 0), []⟩, ⟨[u 0], .cup (u 3), [(u 0).flip]⟩]

variable {κ : Type} {D E : LinkDiagram} [D.Colouring κ] [E.Colouring κ] {k₀ : κ}
  {c : Fin D.numCrossings} {b : Bool} {e : {d // d ≠ c} ≃ Fin E.numCrossings}
  {r : Fin D.numCrossings × Bool → Bool}

/-- The weight of a hole with the runs redirected is that of the crossings other than `c`. -/
theorem weight_redirect_runs {M : Type} [CommMonoid M] {l : List (Fin D.numCrossings × Fin 4)}
    (H : Hole (D.runEnd κ c) l)
    (hH : ∀ {M : Type} [CommMonoid M] (F : Slice (D.RunColour κ c) (NoCoupon _) → M),
      IsCrossingWeight F →
      H.weight F = ((D.runRest c).map fun v => (v.word.map F).prod).prod)
    (g : D.RunColour κ c → κ) (s : D.RunColour κ c → Bool) {F : Slice κ (NoCoupon κ) → M}
    (hF : IsCrossingWeight F) :
    (H.redirect g s).weight F = ∏ d : {d // d ≠ c},
      ((crossingWord (redirectEnd g s (D.runEnd κ c (d.1, 3)))
        (redirectEnd g s (D.runEnd κ c (d.1, 0))) true).map F).prod := by
  classical
  have hF' : IsCrossingWeight (F ∘ Slice.redirect g s) :=
    ⟨fun x l r => by simp [Slice.redirect_whisker, hF.whisker],
      fun l a r => hF.cup _ _ _, fun l a r => by simp [Slice.redirect_cap, hF.cap]⟩
  have h := hH _ hF'
  rw [runRest, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map,
    Multiset.prod_eq_one (s := Multiset.map _ D.circleColours) fun x hx => by
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
      simp [runCircle, Slice.redirect, Generator.redirect, hF.cup, hF.cap], mul_one] at h
  refine (show (H.redirect g s).weight F = H.weight (F ∘ Slice.redirect g s) by
    simp [Hole.weight, List.map_map]).trans (h.trans ?_)
  refine Eq.trans (b := ∏ d ∈ ({c}ᶜ : Finset _).attach, ((crossingWord
    (redirectEnd g s (D.runEnd κ c (d.1, 3))) (redirectEnd g s (D.runEnd κ c (d.1, 0))) true).map
      F).prod) (congrArg Multiset.prod (Multiset.map_congr rfl fun d _ => ?_)) ?_
  · simp [runVertex, crossingWord, cupsWord, Slice.redirect, Slice.whisker, Generator.redirect,
      redirectEnd_flip]
  · exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun d => by simp) _ _ fun d => rfl

/-- Where an edge leads once the strand from `p` across the smoothing is deleted. -/
private def pastStrand (b : Bool) (p z : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if D.edge z = p ∨ D.edge z = D.arcPartner b p then D.edge (D.arcPartner b (D.edge z))
  else D.edge z

variable {p p' : Fin D.numCrossings × Fin 4} (hp : p.1 = c) (hp' : p'.1 = c) (hne : p' ≠ p)
  (hne' : p' ≠ D.arcPartner b p)
include hp hp' hne hne'

omit [D.Colouring κ] in
private lemma pastStrand_twice {x : Fin D.numCrossings × Fin 4} (hx : x.1 ≠ c) :
    (if pastStrand b p x = p' ∨ pastStrand b p x = D.arcPartner b p' then
      pastStrand b p (D.arcPartner b (pastStrand b p x)) else pastStrand b p x) =
      D.bypass c b x := by
  have hgg : ∀ z, D.arcPartner b (D.arcPartner b z) = z := D.arcPartner_arcPartner b
  have cases4 : ∀ y, y.1 = c →
      (y = p ∨ y = D.arcPartner b p) ∨ (y = p' ∨ y = D.arcPartner b p') := fun y hy => by
    rcases D.eq_of_fst_eq b (hp'.trans hp.symm) (hy.trans hp.symm) hne hne' with h | h | h | h
    exacts [.inl (.inl h), .inl (.inr h), .inr (.inl h), .inr (.inr h)]
  have off : ∀ {y q : Fin D.numCrossings × Fin 4}, q.1 = c → y.1 ≠ c →
      ¬(y = q ∨ y = D.arcPartner b q) := by
    rintro y q hq hy (rfl | rfl)
    exacts [hy hq, hy hq]
  have pair : ∀ {y q : Fin D.numCrossings × Fin 4}, (y = q ∨ y = D.arcPartner b q) →
      ∀ {z}, (z = q ∨ z = D.arcPartner b q) → z = y ∨ z = D.arcPartner b y := by
    rintro y q (rfl | rfl) z (rfl | rfl) <;> simp [hgg]
  have hspec := (UnorientedDiagram.bypass_spec c b hx).1
  unfold UnorientedDiagram.bypass at hspec ⊢
  by_cases h₁ : (D.edge x).1 = c
  swap
  · rw [if_pos h₁, show pastStrand b p x = D.edge x from if_neg (off hp h₁), if_neg (off hp' h₁)]
  rw [if_neg (not_not.2 h₁)] at hspec ⊢
  set y := D.edge x with hy
  set z := D.edge (D.arcPartner b y) with hz
  have hyz : ∀ {q}, (y = q ∨ y = D.arcPartner b q) → ¬(z = q ∨ z = D.arcPartner b q) := by
    intro q hq hzq
    rcases pair hq hzq with e' | e'
    · exact hx (by rw [← D.edge.injective (e'.trans hy)]; exact h₁)
    · exact D.edge_ne _ e'
  rcases cases4 y h₁ with hyp | hyp
  · rw [show pastStrand b p x = z from if_pos hyp]
    by_cases h₂ : z.1 = c
    · rw [if_neg (not_not.2 h₂)] at hspec ⊢
      rw [if_pos ((cases4 z h₂).resolve_left (hyz hyp))]
      exact if_neg (off hp hspec)
    · rw [if_pos h₂, if_neg (off hp' h₂)]
  · have hne₂ : ¬(y = p ∨ y = D.arcPartner b p) := fun hy' => by
      rcases pair hy' (show p = p ∨ _ from .inl rfl) with e' | e' <;>
        rcases hyp with e'' | e'' <;> rw [e''] at e'
      · exact hne e'.symm
      · exact hne' (by rw [e', hgg])
      · exact hne' (by rw [e', hgg])
      · rw [hgg] at e'; exact hne e'.symm
    rw [show pastStrand b p x = y from if_neg hne₂, if_pos hyp]
    by_cases h₂ : z.1 = c
    · rw [if_neg (not_not.2 h₂)]
      exact if_pos ((cases4 z h₂).resolve_right (hyz hyp))
    · rw [if_pos h₂]
      exact if_neg (off hp h₂)

omit [D.Colouring κ] in
private lemma loops_pastStrand :
    (if D.edge p = D.arcPartner b p then 1 else 0) +
      (if pastStrand b p p' = D.arcPartner b p' then 1 else 0) = D.loopsAt c b := by
  have hgg : ∀ z, D.arcPartner b (D.arcPartner b z) = z := D.arcPartner_arcPartner b
  rw [UnorientedDiagram.loopsAt_eq hp hp' hne hne']
  have cases4 := fun (y : Fin D.numCrossings × Fin 4) (hy : y.1 = c) =>
    D.eq_of_fst_eq b (hp'.trans hp.symm) (hy.trans hp.symm) hne hne'
  by_cases e₁ : D.edge p = D.arcPartner b p
  · have hno : ¬ (D.edge p' = p ∨ D.edge p' = D.arcPartner b p) := by
      rintro (e' | e')
      · exact hne' (by rw [← D.edge_edge p', e', e₁])
      · exact hne (D.edge.injective (e'.trans e₁.symm))
    simp [show pastStrand b p p' = D.edge p' from if_neg hno, e₁]
  by_cases e₂ : D.edge p' = D.arcPartner b p'
  · have hno : ¬ (D.edge p' = p ∨ D.edge p' = D.arcPartner b p) := by
      rintro (e' | e')
      · exact hne' (by rw [← e', e₂, hgg])
      · exact hne (by rw [← hgg p', ← e₂, e', hgg])
    rw [show pastStrand b p p' = D.edge p' from if_neg hno, if_neg e₁, if_pos e₂,
      if_neg fun hz => absurd hz.1 (by omega)]
  have key : pastStrand b p p' = D.arcPartner b p' ↔
      ∀ x : Fin D.numCrossings × Fin 4, x.1 = c → (D.edge x).1 = c := by
    unfold pastStrand
    constructor
    · intro he
      split_ifs at he with hy
      · have hy' : (D.edge p').1 = c := by
          rcases hy with e' | e' <;> rw [e']
          exacts [hp, hp]
        intro x hx
        rcases cases4 x hx with rfl | rfl | rfl | rfl
        · rcases hy with e' | e'
          · rw [← e', D.edge_edge]; exact hp'
          · rw [e', hgg] at he; rw [he]; exact hp'
        · rcases hy with e' | e'
          · rw [e'] at he; rw [he]; exact hp'
          · rw [← e', D.edge_edge]; exact hp'
        · exact hy'
        · rw [← he, D.edge_edge]; exact hy'
      · exact absurd he e₂
    · intro hall
      have hy : D.edge p' = p ∨ D.edge p' = D.arcPartner b p := by
        rcases cases4 _ (hall p' hp') with e' | e' | e' | e'
        exacts [.inl e', .inr e', absurd e' (D.edge_ne _), absurd e' e₂]
      rw [if_pos hy]
      have hz := hall (D.arcPartner b (D.edge p'))
        (by rcases hy with e' | e' <;> rw [e'] <;> exact hp)
      rcases cases4 _ hz with e' | e' | e' | e'
      · rcases hy with e'' | e'' <;> rw [e''] at e' ⊢
        · exact absurd ((congrArg D.edge e').symm.trans (D.edge_edge _)) e₁
        · rw [hgg] at e'; exact absurd e' (D.edge_ne _)
      · rcases hy with e'' | e'' <;> rw [e''] at e' ⊢
        · exact absurd e' (D.edge_ne _)
        · rw [hgg] at e'; exact absurd e' e₁
      · exact absurd ((D.edge_edge _).symm.trans (congrArg D.edge e')) (D.arcPartner_ne b _)
      · exact e'
  rw [if_neg e₁, if_neg e₂]
  by_cases hall : ∀ x : Fin D.numCrossings × Fin 4, x.1 = c → (D.edge x).1 = c
  · rw [if_pos (key.2 hall), if_pos ⟨rfl, hall⟩]
  · rw [if_neg (mt key.1 hall), if_neg fun hz => hall hz.2]

omit hp hp' hne hne'

/-- The hole at `c`, its runs directed as in the smoothing, with the two strands in it gives a
value of the smoothed code. -/
theorem IsBypassCode.exists_hasValue_smoothing (h : IsBypassCode D E k₀ c b e r)
    (hc : ∀ k, D.colour (c, k) = k₀) (H : Hole (D.runEnd κ c) [(c, 0), (c, 3), (c, 2), (c, 1)])
    {s : D.RunColour κ c → Bool}
    (hH : ∀ (W : Vertex (redirectEnd (D.runColour c) s ∘ D.runEnd κ c))
      (hW : W.slots = [(c, 0), (c, 3), (c, 2), (c, 1)]),
      Value ((D.runEdges κ c).redirect (D.runColour c) s)
        (W.cls ::ₘ (D.runRest c).map fun v => (v.redirect (D.runColour c) s).cls)
        ((H.redirect (D.runColour c) s).plug W hW).word)
    (hsk : ∀ k, s (Sum.inr k) = false)
    (haway : ∀ x, redirectEnd (D.runColour c) s (D.runEnd κ c x.1) =
      E.slotEnd (movedSlot e r x))
    (harc : ∀ k, redirectEnd (D.runColour c) s (D.runEnd κ c (D.arcPartner b (c, k))) =
      (redirectEnd (D.runColour c) s (D.runEnd κ c (c, k))).flip) :
    ∃ w, E.HasValue w ∧ PlainIsotopic [] []
      ((H.redirect (D.runColour c) s).before ++
        ((smoothingWord b fun k => redirectEnd (D.runColour c) s (D.runEnd κ c (c, k))).map
          (Slice.whisker · (H.redirect (D.runColour c) s).left
            (H.redirect (D.runColour c) s).right) ++ (H.redirect (D.runColour c) s).after)) w := by
  classical
  let f := redirectEnd (D.runColour c) s ∘ D.runEnd κ c
  let G := (D.runEdges κ c).redirect (D.runColour c) s
  let R' : State f := (D.runRest c).map fun v => (v.redirect (D.runColour c) s).cls
  let g := D.arcPartner b
  have hgg : ∀ x, g (g x) = x := D.arcPartner_arcPartner b
  have hflip : ∀ k, f (g (c, k)) = (f (c, k)).flip := harc
  -- the slots of the state are distinct
  have hslots : (stateSlots R').Nodup ∧ ∀ x ∈ stateSlots R', x.1 ≠ c := by
    have hst : stateSlots R' = stateSlots (D.restState {c}) := by
      have := congrArg stateSlots (D.renameState_codeState c)
      rw [stateSlots_renameState, Multiset.map_id, D.codeState_eq {c}, stateSlots_cons,
        Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_add, stateSlots_cons,
        slots_runCrossing] at this
      have hperm : (↑(D.crossingVertex c).slots : Multiset (Fin D.numCrossings × Fin 4)) =
          ↑[(c, (0 : Fin 4)), (c, 3), (c, 2), (c, 1)] := by
        refine Multiset.coe_eq_coe.2 ?_
        change List.Perm (D.crossingSlots c) _
        unfold crossingSlots
        split
        · exact List.perm_append_singleton (c, (0 : Fin 4)) [(c, 3), (c, 2), (c, 1)]
        · exact List.Perm.refl _
      rw [hperm] at this
      rw [stateSlots_map_redirect, add_left_cancel this, stateSlots_map_redirect]
    have hn := D.nodup_stateSlots_codeState
    rw [D.codeState_eq {c}, Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_add,
      stateSlots_cons, Multiset.nodup_add] at hn
    exact ⟨hst ▸ hn.2.1, fun x hx => by
      simpa using D.fst_notMem_of_mem_restState {c} (hst ▸ hx)⟩
  -- the circle of a deleted strand
  let C : Vertex f := (D.runCircle c k₀).redirect (D.runColour c) s
  have hloop : ∀ {p q} (hpq : f q = (f p).flip), p.1 = c → (Vertex.loop p q hpq).cls = C.cls :=
    fun {p q} hpq hp => Vertex.cls_loop_eq hpq C rfl (by
      have hk : (f p).1 = k₀ := by
        change D.colour p = k₀
        rw [show p = (c, p.2) from Prod.ext hp rfl, hc]
      simp [C, runCircle, Slice.redirect, Generator.redirect, redirectEnd, runColour, hsk, hk])
  -- both strands deleted
  have delete : ∀ {p q p' q'} (hpq : f q = (f p).flip) (hpq' : f q' = (f p').flip),
      p.1 = c → p'.1 = c → q = g p → q' = g p' → p' ≠ p → p' ≠ q → ∀ {w},
      Value G ((Vertex.strand p q hpq).cls ::ₘ (Vertex.strand p' q' hpq').cls ::ₘ R') w →
      Value ((G.bypass p q hpq).bypass p' q' hpq')
        (Multiset.replicate (D.loopsAt c b) C.cls + R') w ∧
      ∀ x, x.1 ≠ c → ((G.bypass p q hpq).bypass p' q' hpq').partner x = D.bypass c b x := by
    intro p q p' q' hpq hpq' hp hp' hq hq' hne hne' w hw
    subst hq hq'
    have hc' : ∀ {x}, x ∈ stateSlots R' → x.1 ≠ c := fun hx => hslots.2 _ hx
    have notR : ∀ {x}, x.1 = c → x ∉ stateSlots R' := fun hx hm => hc' hm hx
    have hn' : g p' ≠ p := fun e => hne' (by rw [← e, hgg])
    have hn'' : g p' ≠ g p := fun e => hne (by rw [← hgg p', e, hgg])
    have hn₂ : (stateSlots ((Vertex.strand p' (g p') hpq').cls ::ₘ R')).Nodup :=
      nodup_cons_strand hpq' (D.arcPartner_ne b p').symm hslots.1 (notR hp') (notR hp')
    have h₁ := Value.delete_strand hpq hn₂
      (by simp [Vertex.strand, hne.symm, hn'.symm, notR hp])
      (by simp [Vertex.strand, hne'.symm, hn''.symm]; exact notR hp) hw
    set G₁ := G.bypass p (g p) hpq
    let L₁ : State f := if G.partner p = g p then {C.cls} else 0
    have h₁' : Value G₁ ((Vertex.strand p' (g p') hpq').cls ::ₘ (L₁ + R')) w := by
      simp only [L₁]
      split_ifs at h₁ ⊢ with hl
      · rw [hloop hpq hp, Multiset.cons_swap] at h₁
        simpa [Multiset.singleton_add] using h₁
      · simpa using h₁
    have hL : stateSlots L₁ = 0 := by
      simp only [L₁]
      split_ifs
      · simp [stateSlots, C, runCircle, classSlots]
      · rfl
    have hsR : stateSlots (L₁ + R') = stateSlots R' := by
      rw [stateSlots, Multiset.add_bind]
      exact (congrArg (· + _) hL).trans (zero_add _)
    have h₂ := Value.delete_strand hpq' (by rw [hsR]; exact hslots.1)
      (by rw [hsR]; exact notR hp') (by rw [hsR]; exact notR hp') h₁'
    have hG₁ : ∀ z, z ≠ p → z ≠ g p → G₁.partner z = pastStrand b p z := by
      intro z hz hz'
      rw [show G₁.partner z = _ from G.bypass_apply hpq hz hz']
      change (if D.edge z = p then D.edge (g p) else
        if D.edge z = g p then D.edge p else D.edge z) = _
      unfold pastStrand
      by_cases e₁ : D.edge z = p
      · simp [e₁, g]
      · by_cases e₂ : D.edge z = g p
        · simp only [if_neg e₁, if_pos e₂]
          rw [if_pos (.inr e₂), e₂]
          exact congrArg D.edge (hgg p).symm
        · rw [if_neg e₁, if_neg e₂, if_neg (not_or.2 ⟨e₁, e₂⟩)]
    have hcount := loops_pastStrand hp hp' hne hne'
    refine ⟨?_, fun x hx => ?_⟩
    · have hsum : (Multiset.replicate (D.loopsAt c b) C.cls : State f) =
          (if G₁.partner p' = g p' then {C.cls} else 0) + L₁ := by
        rw [← hcount, hG₁ p' hne hne']
        simp only [L₁]
        change Multiset.replicate ((if D.edge p = g p then 1 else 0) + _) _ =
          _ + (if D.edge p = g p then _ else _)
        by_cases u₁ : D.edge p = g p <;>
          by_cases u₂ : pastStrand b p p' = g p' <;>
          simp only [g] at u₁ u₂ ⊢ <;> simp [u₁, u₂]
      rw [hsum, add_assoc]
      by_cases hl : G₁.partner p' = g p'
      · rw [if_pos hl] at h₂ ⊢
        rwa [hloop hpq' hp', ← Multiset.singleton_add] at h₂
      · rw [if_neg hl] at h₂ ⊢
        rwa [zero_add]
    · have hxp : ∀ {y}, y.1 = c → x ≠ y := fun hy e => hx (e ▸ hy)
      rw [G₁.bypass_apply hpq' (hxp hp') (hxp hp'), hG₁ x (hxp hp) (hxp hp), hG₁ p' hne hne',
        hG₁ (g p') hn' hn'', ← pastStrand_twice hp hp' hne hne' hx]
      by_cases e₁ : pastStrand b p x = p'
      · rw [if_pos e₁, if_pos (.inl e₁), e₁]
      · by_cases e₂ : pastStrand b p x = g p'
        · rw [if_neg e₁, if_pos e₂, if_pos (.inr e₂), e₂]
          exact congrArg _ (hgg p').symm
        · rw [if_neg e₁, if_neg e₂, if_neg (not_or.2 ⟨e₁, e₂⟩)]
  -- the two strands, side by side or nested
  obtain ⟨P, hP, hPc, P', hP', hP'c, hne, hne', W, hW, hWw, hcls⟩ :
      ∃ (p : Fin D.numCrossings × Fin 4) (hp : f (g p) = (f p).flip) (_ : p.1 = c)
        (p' : Fin D.numCrossings × Fin 4) (hp' : f (g p') = (f p').flip) (_ : p'.1 = c)
        (_ : p' ≠ p) (_ : p' ≠ g p) (W : Vertex f),
        W.slots = [(c, 0), (c, 3), (c, 2), (c, 1)] ∧
          W.word = smoothingWord b (fun k => f (c, k)) ∧
          W.cls = ((Vertex.strand p (g p) hp).beside (Vertex.strand p' (g p') hp')).cls := by
    have h0 := hflip 0
    cases b with
    | true =>
      have h03 : f (c, (3 : Fin 4)) = (f (c, 0)).flip := by
        simpa [g, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner] using h0
      refine ⟨(c, 0), h0, rfl, (c, 2), hflip 2, rfl, by simp,
        by simp [g, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner],
        (Vertex.strand (c, 0) _ h0).beside (Vertex.strand (c, 2) _ (hflip 2)), ?_, ?_, rfl⟩
      · simp [Vertex.slots_beside, Vertex.strand, g, UnorientedDiagram.arcPartner,
          UnorientedDiagram.smoothPartner]
      · simp [Vertex.beside, Vertex.insert, Vertex.strand, smoothingWord, Slice.whisker, g,
          UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner, h03]
    | false =>
      have h01 : f (c, (1 : Fin 4)) = (f (c, 0)).flip := h0
      have h10 : f (c, (0 : Fin 4)) = (f (c, 1)).flip := by rw [h01, TangleEnd.flip_flip]
      have h32 : f (c, (2 : Fin 4)) = (f (c, 3)).flip := hflip 3
      let u := Vertex.strand (e := f) (c, 0) (c, 1) h01
      let v := Vertex.strand (e := f) (c, 3) (c, 2) h32
      let u' := Vertex.strand (e := f) (c, 1) (c, 0) h10
      refine ⟨(c, 3), hflip 3, rfl, (c, 1), hflip 1, rfl, by simp,
        by simp [g, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner],
        u.insert v [(c, 0)] [(c, 1)] rfl, rfl, ?_, ?_⟩
      · simp [Vertex.insert, u, v, Vertex.strand, smoothingWord, Slice.whisker, h01]
      · refine (Quotient.sound (Vertex.rot_turn _ [(c, 0)] [(c, 3), (c, 2), (c, 1)] rfl)).trans
          (Vertex.Iso.cls_eq ?_)
        exact (Vertex.turn_insert u v (c, 0) [] [(c, 1)] rfl rfl rfl).trans
          (((Vertex.turn_strand _ _ h01 h10).insert (.refl v) (A := []) (B := [(c, 1), (c, 0)])
            rfl rfl).trans
            (Vertex.insert_front u' v rfl (List.append_nil _).symm))
  have hval := hH W hW
  rw [hcls] at hval
  have hnd : (stateSlots (((Vertex.strand P (g P) hP).beside (Vertex.strand P' (g P') hP')).cls ::ₘ
      R')).Nodup := by
    rw [← hcls, stateSlots_cons, hW, Multiset.nodup_add]
    refine ⟨by simp, hslots.1, Multiset.disjoint_left.2 fun {a} ha hb => hslots.2 a hb ?_⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨w, hw, hiso⟩ := hval.split hnd
  obtain ⟨hdel, hedge⟩ := delete hP hP' hPc hP'c rfl rfl hne hne' hw
  -- the remaining state is that of the smoothed code
  let φ : Fin E.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun y =>
    ((e.symm y.1).1, y.2 + if r ((e.symm y.1).1, false) then 2 else 0)
  have hφmoved : ∀ x, φ (movedSlot e r x) = x.1 := fun ⟨⟨d, k⟩, hd⟩ => by
    simp only [φ, movedSlot, e.symm_apply_apply]
    cases r (d, false) <;> fin_cases k <;> rfl
  have hsurj : ∀ y, ∃ x, movedSlot e r x = y := fun y => by
    refine ⟨⟨φ y, (e.symm y.1).2⟩, ?_⟩
    simp only [φ, movedSlot]
    refine Prod.ext (e.apply_symm_apply y.1) ?_
    obtain ⟨d, k⟩ := y
    cases r ((e.symm d).1, false) <;> fin_cases k <;> rfl
  have hφ : ∀ y, f (φ y) = E.slotEnd y := fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hφmoved]
    exact haway x
  have hinj : Function.Injective φ := fun y y' hy => by
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨x', rfl⟩ := hsurj y'
    rw [hφmoved, hφmoved] at hy
    rw [Subtype.ext hy]
  refine ⟨w, Value.of_rename φ hφ hinj (fun y => ?_) hdel E.codeState ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    change ((G.bypass _ _ _).bypass _ _ _).partner _ = φ (E.edge _)
    rw [h.edge, hφmoved, hφmoved, hedge _ x.2]
    rfl
  · have hvert : ∀ d : {d // d ≠ c}, renameClass φ hφ (E.crossingVertex (e d)).cls =
        ((D.runVertex κ c d.1 d.2).redirect (D.runColour c) s).cls := fun d => by
      let k : Fin 4 := if r (d.1, false) then 2 else 0
      have hk : ∀ j : Fin 4, (e d, k + j) = movedSlot e r ⟨(d.1, j), d.2⟩ := fun j => by
        simp only [movedSlot, k, add_comm]
      have hk0 : (e d, k) = movedSlot e r ⟨(d.1, 0), d.2⟩ := by simpa using hk 0
      have ho : ((k : ℕ) % 2 == 0) = true := by simp only [k]; split <;> rfl
      rw [E.cls_crossingVertex (e d) k]
      refine Quotient.sound (.of_iso (.of_eq ?_ ?_))
      · simp [Vertex.rename, slotVertex, runVertex, hk, hk0, hφmoved]
      · simp [Vertex.rename, slotVertex, slotWord, runVertex, ho, hk, hk0, ← haway, crossingWord,
          cupsWord, Slice.whisker, Slice.redirect, Generator.redirect, redirectEnd_flip]
    have hcirc : ∀ k, renameClass φ hφ (E.circleVertex k).cls =
        ((D.runCircle c k).redirect (D.runColour c) s).cls := fun k => by
      refine Quotient.sound (.of_iso (.of_eq rfl ?_))
      simp [Vertex.rename, circleVertex, runCircle, Slice.redirect, Generator.redirect,
        redirectEnd, runColour, hsk]
    rw [codeState, renameState, Multiset.map_add, Multiset.map_map, h.circles, Multiset.map_add,
      Multiset.map_replicate, Function.comp_apply,
      show (fun k => (⟦E.circleVertex k⟧ : Quotient (rotSetoid E.slotEnd))) =
        fun k => (E.circleVertex k).cls from rfl]
    simp only [R', runRest, Multiset.map_add, Multiset.map_map, Function.comp_def, hcirc]
    rw [show (↑((List.finRange E.numCrossings).map fun i =>
        (⟦E.crossingVertex i⟧ : Quotient (rotSetoid E.slotEnd))) : Multiset _) =
      (Finset.univ : Finset (Fin E.numCrossings)).val.map fun i => (E.crossingVertex i).cls
      from rfl,
      Multiset.map_map, add_comm (Multiset.replicate _ _), add_assoc]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← Finset.map_univ_equiv ((Equiv.subtypeEquivRight fun d => by simp).trans e :
      {d // d ∈ ({c}ᶜ : Finset _)} ≃ _), Finset.map_val, Multiset.map_map, Finset.univ_eq_attach]
    exact Multiset.map_congr rfl fun d _ => hvert _
  · simpa [hWw, f, Vertex.beside] using hiso

end LinkDiagram

end Canon
