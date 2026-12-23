import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingWord
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryChain

/-!
# Fans of corners in the word covering

In the covering that records crossed edges the cusps are rows of corners, each following the one
before across an edge. A path that turns round marked points of the boundary, one after another,
runs through such fans; if it has the word of an arc of a colouring, the colouring has a strand
parallel to the boundary.

## Main definitions

* `Canon.IdealTriangulation.FanStep`: from a sheet over a corner to one over the next corner.
* `Canon.IdealTriangulation.Route`: the sides crossed on turning along the boundary.

## Main results

* `Canon.IdealTriangulation.reflTransGen_fanStep`: a cusp with a first corner is a fan from it.
* `Canon.IdealTriangulation.CrossesTo.hasBoundaryChain`: the word of a route gives a chain.
-/

noncomputable section

open Relation

namespace Canon.IdealTriangulation

open TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- From a sheet over a corner to the sheet glued to it over the next corner. -/
def FanStep (x y : (Fin T.numFaces × Fin 3) × FreeGroup (Fin T.numEdges)) : Prop :=
  T.gluing.NextCorner x.1 y.1 ∧ y.2 = FreeGroup.mk [T.exitLetter x.1] * x.2

/-- A corner is followed by one sheet. -/
lemma fanStep_rightUnique : Relator.RightUnique T.FanStep := by
  rintro ⟨c, a⟩ ⟨d, b⟩ ⟨d', b'⟩ h h'
  obtain rfl := T.gluing.nextCorner_rightUnique h.1 h'.1
  exact Prod.ext rfl (h.2.trans h'.2.symm)

/-- A corner follows one sheet. -/
lemma fanStep_leftUnique : Relator.LeftUnique T.FanStep := by
  rintro ⟨c, a⟩ ⟨c', a'⟩ ⟨d, b⟩ h h'
  obtain rfl := T.gluing.nextCorner_leftUnique h.1 h'.1
  exact Prod.ext rfl (mul_left_cancel (h.2.symm.trans h'.2))

/-- Where relations come from one element, a class is reached from any of its elements that has no
predecessor. -/
lemma reflTransGen_of_eqvGen {α : Type*} {R : α → α → Prop} (hu : Relator.LeftUnique R) {a b : α}
    (ha : ∀ z, ¬R z a) (h : EqvGen R a b) : ReflTransGen R a b := by
  suffices key : ∀ x y, EqvGen R x y → (ReflTransGen R a x ↔ ReflTransGen R a y) from
    (key a b h).1 .refl
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    refine ⟨fun hx => hx.tail hxy, fun hy => ?_⟩
    rcases hy.cases_tail with rfl | ⟨z, hz, hzy⟩
    exacts [absurd hxy (ha x), hu hzy hxy ▸ hz]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

/-- Corners joined across an edge near one of its ends follow one another or are equal. -/
lemma eqvGen_fanStep_of_cuspMk_eq {r l : Fin T.numFaces × Fin 3}
    {a b : FreeGroup (Fin T.numEdges)}
    (h : T.cuspMk T.freeSheets r.1 (r.2 + 1) a = T.cuspMk T.freeSheets l.1 (l.2 + 1) b) :
    EqvGen T.FanStep (r, a) (l, b) := by
  suffices key : ∀ p q, EqvGen (T.CuspRel T.freeSheets) p q →
      EqvGen T.FanStep ((p.1.1, p.1.2 - 1), p.2) ((q.1.1, q.1.2 - 1), q.2) by
    simpa using key _ _ (Quot.eqvGen_exact h)
  intro p q hpq
  induction hpq with
  | rel p q hpq =>
    obtain ⟨⟨f, n⟩, a⟩ := p
    obtain ⟨⟨g, m⟩, b⟩ := q
    obtain ⟨k, l, hn, hm, hside, hend, hw⟩ := hpq
    dsimp only at hn hm hside hend hw ⊢
    have hne : ∀ f' (k' : Fin 3), T.sideEnd f' k' k' ≠ T.sideEnd f' k' (k' + 1) := fun f' k' e => by
      rw [T.sideEnd_succ] at e
      rcases T.sideEnd_eq_zero_or_one f' k' k' with h' | h' <;> rw [h'] at e <;> norm_num at e
    have step : ∀ {c s : Fin T.numFaces × Fin 3} {x y : FreeGroup (Fin T.numEdges)},
        T.side s.1 s.2 = T.side c.1 c.2 → s ≠ c → T.sideWeight c * x = T.sideWeight s * y →
        T.FanStep (c, x) ((s.1, s.2 - 1), y) := fun {c s x y} he hcs hxy => by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show T.side s.1 (s.2 - 1 + 1) = T.side c.1 c.2
        rwa [sub_add_cancel]
      · show ((s.1, s.2 - 1 + 1) : Fin T.numFaces × Fin 3) ≠ c
        rwa [sub_add_cancel]
      · show y = FreeGroup.mk [T.exitLetter c] * x
        rw [← T.inv_sideWeight_mul_sideWeight hcs he, mul_assoc, hxy, inv_mul_cancel_left]
    by_cases hsame : (f, k) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
      obtain rfl := (T.freeSheets f k).injective hw
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
      exacts [.refl _, absurd hend (hne _ _), absurd hend.symm (hne _ _), .refl _]
    obtain ⟨e₀, e₁, -⟩ := T.sideEnd_opposite (p := (f, k)) (q := (g, l)) hsame hside
    dsimp only at e₀ e₁
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
    · exact absurd (e₀.symm.trans hend).symm (hne _ _)
    · rw [add_sub_cancel_right]
      exact .symm _ _ (.rel _ _ (step (c := (g, l)) (s := (f, n)) hside hsame hw.symm))
    · rw [add_sub_cancel_right]
      exact .rel _ _ (step (c := (f, k)) (s := (g, m)) hside.symm (Ne.symm hsame) hw)
    · exact absurd (hend.symm.trans e₁) (hne _ _).symm
  | refl p => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂

/-- **A cusp with a first corner is the fan from it.** -/
theorem reflTransGen_fanStep {r l : Fin T.numFaces × Fin 3} {a b : FreeGroup (Fin T.numEdges)}
    (hr : T.gluing.IsBoundarySide (nextSide r))
    (h : T.cuspMk T.freeSheets r.1 (r.2 + 1) a = T.cuspMk T.freeSheets l.1 (l.2 + 1) b) :
    ReflTransGen T.FanStep (r, a) (l, b) :=
  reflTransGen_of_eqvGen T.fanStep_leftUnique
    (fun _ hz => (not_isBoundarySide_of_nextCorner hz.1).1 hr) (T.eqvGen_fanStep_of_cuspMk_eq h)

/-- A cusp has one first corner. -/
theorem eq_of_first {r r' : Fin T.numFaces × Fin 3} {a b : FreeGroup (Fin T.numEdges)}
    (hr : T.gluing.IsBoundarySide (nextSide r)) (hr' : T.gluing.IsBoundarySide (nextSide r'))
    (h : T.cuspMk T.freeSheets r.1 (r.2 + 1) a = T.cuspMk T.freeSheets r'.1 (r'.2 + 1) b) :
    r = r' := by
  rcases (T.reflTransGen_fanStep hr h).cases_tail with e | ⟨z, -, hz⟩
  exacts [(congrArg Prod.fst e).symm, absurd hr' (not_isBoundarySide_of_nextCorner hz.1).1]

/-- A cusp has one last corner. -/
theorem eq_of_last {l l' : Fin T.numFaces × Fin 3} {a b : FreeGroup (Fin T.numEdges)}
    (hl : T.gluing.IsBoundarySide l) (hl' : T.gluing.IsBoundarySide l')
    (h : T.cuspMk T.freeSheets l.1 (l.2 + 1) a = T.cuspMk T.freeSheets l'.1 (l'.2 + 1) b) :
    l = l' := by
  have key : ∀ x y, EqvGen T.FanStep x y → EqvGen (flip T.FanStep) x y := fun x y hxy => by
    induction hxy with
    | rel x y hxy => exact .symm _ _ (.rel _ _ hxy)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
  have hu : Relator.LeftUnique (flip T.FanStep) := fun _ _ _ h h' => T.fanStep_rightUnique h h'
  rcases (reflTransGen_of_eqvGen hu
    (fun z hz => (not_isBoundarySide_of_nextCorner (show T.FanStep (l, a) z from hz).1).2 hl)
      (key _ _ (T.eqvGen_fanStep_of_cuspMk_eq h))).cases_tail with e | ⟨z, -, hz⟩
  exacts [(congrArg Prod.fst e).symm,
    absurd hl' (not_isBoundarySide_of_nextCorner (show T.FanStep (l', b) z from hz).1).2]

/-- The sides crossed on turning along the boundary from the corner `d` to the last corner `l`:
round a corner one crosses its second side, past a boundary side the side before it. -/
inductive Route : Fin T.numFaces × Fin 3 → List (Fin T.numFaces × Fin 3) →
    Fin T.numFaces × Fin 3 → Prop
  | last {d} : T.gluing.IsBoundarySide d → Route d [] d
  | turn {d d' H l} : ¬T.gluing.IsBoundarySide d → T.gluing.NextCorner d d' → Route d' H l →
      Route d (d :: H) l
  | pass {d d' H l} : T.gluing.IsBoundarySide d → T.gluing.NextCorner (prevSide d) d' →
      Route d' H l → Route d (prevSide d :: H) l

/-- The word of a longer list of sides. -/
lemma sidesWord_cons (h : Fin T.numFaces × Fin 3) (H : List (Fin T.numFaces × Fin 3)) :
    T.sidesWord (h :: H) = T.sidesWord H * FreeGroup.mk [T.exitLetter h] := by
  simp [sidesWord]

variable {T}

namespace Route

variable {d h l : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}

/-- A route is prolonged backwards through a fan. -/
lemma exists_of_fan {x : (Fin T.numFaces × Fin 3) × FreeGroup (Fin T.numEdges)}
    {b : FreeGroup (Fin T.numEdges)} (hH : T.Route h H l)
    (hx : ReflTransGen T.FanStep x (h, b)) :
    ∃ H', T.Route x.1 H' l ∧ T.sidesWord H' * x.2 = T.sidesWord H * b := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨H, hH, rfl⟩
  | @head y z hyz _ ih =>
    obtain ⟨H', hz, e⟩ := ih
    refine ⟨_, .turn (not_isBoundarySide_of_nextCorner hyz.1).2 hyz.1 hz, ?_⟩
    rw [T.sidesWord_cons, mul_assoc, ← hyz.2, e]

/-- A route is prolonged backwards through a fan and past the boundary side before it. -/
lemma exists_of_pass {h' : Fin T.numFaces × Fin 3} {a b : FreeGroup (Fin T.numEdges)}
    (hh' : T.gluing.IsBoundarySide h') (hne : prevSide h' ≠ h) (hH : T.Route h H l)
    (hx : ReflTransGen T.FanStep (prevSide h', a) (h, b)) :
    ∃ H', T.Route h' H' l ∧ T.sidesWord H' * a = T.sidesWord H * b := by
  rcases hx.cases_head with e | ⟨y, hy, hyh⟩
  · exact absurd (congrArg Prod.fst e) hne
  obtain ⟨H', hH', e⟩ := hH.exists_of_fan hyh
  exact ⟨_, .pass hh' hy.1 hH', by rw [T.sidesWord_cons, mul_assoc, ← hy.2, e]⟩

/-- A route entered across an edge is a path through the faces. -/
lemma crossesTo (hH : T.Route d H l) (hd : ¬T.gluing.IsBoundarySide (nextSide d)) :
    T.CrossesTo (fun _ => 1) (nextSide d) H l := by
  have h3 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  induction hH with
  | last => exact .last rfl (fun e => (h3 _).1 (congrArg Prod.snd e)) one_pos
  | @turn _ d' _ _ _ hn _ ih =>
    exact .cross (s' := nextSide d') rfl (fun e => (h3 _).1 (congrArg Prod.snd e)) one_pos hn.1 hn.2
      (ih (not_isBoundarySide_of_nextCorner hn).1)
  | @pass _ d' _ _ _ hn _ ih =>
    exact .cross (s' := nextSide d') rfl (fun e => (h3 _).2 (congrArg Prod.snd e)) one_pos hn.1 hn.2
      (ih (not_isBoundarySide_of_nextCorner hn).1)

/-- An arc that crosses the sides of a route and is carried to its start carries on to a chain. -/
lemma hasBoundaryChain {c : Fin T.numFaces × Fin 3 → ℕ} {t : Fin T.numFaces × Fin 3}
    (hH : T.Route d H l) (hd : ¬T.gluing.IsBoundarySide (nextSide d))
    (hcar : T.gluing.IsCarried c d) (hc : T.CrossesTo c (nextSide d) H t) (ht : t = l) :
    T.gluing.HasBoundaryChain c := by
  have h3 : ∀ k : Fin 3, k + 2 + 1 ≠ k + 1 := by decide
  induction hH with
  | @last d hb =>
    subst ht
    cases hc with
    | last _ _ hc => exact ⟨t, hb, by simpa [turnCorner, nextSide] using hc, hcar⟩
  | @turn d d' H l hb hn _ ih =>
    cases hc with
    | @cross _ _ s' _ _ _ _ hc he hne hs =>
      obtain rfl : s' = nextSide d' := T.gluing.eq_of_side_eq he hn.1 hne hn.2
      obtain ⟨r, e, hr, hcr, he, hp⟩ := hcar
      refine ih (not_isBoundarySide_of_nextCorner hn).1 ⟨r, e, hr, hcr, he, hp.tail
        ⟨⟨hd, .inr hn⟩, fun h => absurd h hb, fun _ => ?_⟩⟩ hs ht
      simpa [turnCorner, nextSide] using hc
  | @pass d d' H l hb hn _ ih =>
    by_cases h0 : 0 < c d
    · exact ⟨d, hb, h0, hcar⟩
    cases hc with
    | @cross _ _ s' _ _ _ _ hc he hne hs =>
      obtain rfl : s' = nextSide d' := T.gluing.eq_of_side_eq he hn.1 hne hn.2
      obtain ⟨r, e, hr, hcr, he, hp⟩ := hcar
      refine ih (not_isBoundarySide_of_nextCorner hn).1 ⟨r, e, hr, hcr, he, hp.tail
        ⟨⟨hd, .inl ⟨hb, hn⟩⟩, fun _ => ⟨Nat.eq_zero_of_not_pos h0, ?_⟩, fun h => absurd hb h⟩⟩
        hs ht
      simpa [turnCorner, nextSide, prevSide, h3] using hc

end Route

/-- **An arc with the word of a route from its first side to its last gives a chain.** -/
theorem CrossesTo.hasBoundaryChain {c : Fin T.numFaces × Fin 3 → ℕ}
    {s t : Fin T.numFaces × Fin 3} {H H₁ : List (Fin T.numFaces × Fin 3)}
    (hc : T.CrossesTo c s H t) (hs : T.gluing.IsBoundarySide s) (hR : T.Route s H₁ t)
    (he : T.sidesWord H = T.sidesWord H₁) : T.gluing.HasBoundaryChain c := by
  have h3 : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 + 1 = k ∧ k + 1 ≠ k := by decide
  cases hR with
  | last =>
    have hne : s ≠ nextSide s := fun e => (h3 s.2).2.2 (congrArg Prod.snd e).symm
    have hto : T.CrossesTo (fun _ => 1) s [] (nextSide s) := .last rfl hne one_pos
    obtain rfl := hc.eq_of_sidesWord_eq hto he
    cases hc with
    | last _ hne' => exact absurd rfl hne'
  | turn hb => exact absurd hs hb
  | @pass _ d' H' _ _ hn hR' =>
    have hd' := (not_isBoundarySide_of_nextCorner hn).1
    have hsp : s ≠ prevSide s := fun e => (h3 s.2).1 (congrArg Prod.snd e).symm
    have hto : T.CrossesTo (fun _ => 1) s (prevSide s :: H') t :=
      .cross (s' := nextSide d') rfl hsp one_pos hn.1 hn.2 (hR'.crossesTo hd')
    obtain rfl := hc.eq_of_sidesWord_eq hto he
    cases hc with
    | @cross _ _ s' _ _ _ _ hpos he' hne hc' =>
      obtain rfl : s' = nextSide d' := T.gluing.eq_of_side_eq he' hn.1 hne hn.2
      refine hR'.hasBoundaryChain hd' ⟨prevSide s, d', by rwa [nextSide_prevSide], ?_, hn, .refl⟩
        hc' rfl
      simpa [turnCorner, prevSide, (h3 s.2).2.1] using hpos

end Canon.IdealTriangulation

end
