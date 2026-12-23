import Canon.Lemmas.Checks.Diagram.TangleClosure
import Canon.Lemmas.Checks.TangleJoin
import Canon.Lemmas.Khovanov.Transverse.Renumber
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SmoothedCode
import Canon.Published3.VirtualTangle.Smoothing

/-!
# Smoothing a crossing of a code

A code `G` is the code `D` with a crossing smoothed when every edge of `G` runs through edges of `D`
and along the smoothing, and when `G` counts the closed curves that arise
(`Canon.UnorientedVirtualTangleDiagram.IsSmoothedAt`).  For the records of virtual tangle diagrams
the two arcs of the smoothing are put in one after the other
(`Published3.VirtualTangleDiagram.IsSmoothing`).  The two descriptions agree.

## Main results

* `Published3.Links.TwoWires.generatedSetoid_iff_detach`: the runs through two wires that join
  points of a pairing, and `Published3.Links.TwoWires.card_isClosed`: the closed ones.
* `Published3.Links.VirtualTangleCode.isSmoothing_ofCode_iff`: the two descriptions agree.
-/

namespace Published3.Links.TwoWires

open Canon (generatedSetoid)
open Checks.TangleClosure (Joined Joined.iff joined_iff_detach joined_false_iff)
open Diagram (detach detach_eq_ite detach_detach detach_ne)

variable {α : Type*} {e w : α → α} {a b : α}

/-- Four points that are joined in pairs by a map `w` with no other points to join. -/
structure IsTwoWires (w : α → α) (a b : α) : Prop where
  /-- The pairs are joined both ways. -/
  involutive : Function.Involutive w
  /-- Only the four points are moved. -/
  eq_self_iff : ∀ x, w x = x ↔ (x ≠ a ∧ x ≠ w a) ∧ x ≠ b ∧ x ≠ w b
  /-- The two pairs are different. -/
  ne : b ≠ a ∧ b ≠ w a

/-- A wire has two different ends. -/
theorem IsTwoWires.ne_left (h : IsTwoWires w a b) : a ≠ w a := fun e =>
  ((h.eq_self_iff a).1 e.symm).1.1 rfl

/-- The other wire has two different ends. -/
theorem IsTwoWires.ne_right (h : IsTwoWires w a b) : b ≠ w b := fun e =>
  ((h.eq_self_iff b).1 e.symm).2.1 rfl

/-- The far end of the second wire is not on the first one. -/
theorem IsTwoWires.ne' (h : IsTwoWires w a b) : w b ≠ a ∧ w b ≠ w a :=
  ⟨fun e => h.ne.2 (by rw [← e, h.involutive]), fun e => h.ne.1 (h.involutive.injective e)⟩

/-- Points joined by a pairing and two wires. -/
theorem generatedSetoid_iff_joined (h : IsTwoWires w a b) (x y : α) :
    generatedSetoid e w x y ↔
      Joined e (fun x y => (x = a ∧ y = w a) ∨ (x = b ∧ y = w b) ∨ False) x y := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact .rel _ _ (.inl rfl)
      · by_cases hx : w x = x
        · rw [hx]
          exact .refl _
        · rw [h.eq_self_iff] at hx
          have ha : Joined e (fun x y => (x = a ∧ y = w a) ∨ (x = b ∧ y = w b) ∨ False) a (w a) :=
            .rel _ _ (.inr (.inl ⟨rfl, rfl⟩))
          have hb : Joined e (fun x y => (x = a ∧ y = w a) ∨ (x = b ∧ y = w b) ∨ False) b (w b) :=
            .rel _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))
          obtain rfl | rfl | rfl | rfl : x = a ∨ x = w a ∨ x = b ∨ x = w b := by tauto
          · exact ha
          · rw [h.involutive]
            exact ha.symm
          · exact hb
          · rw [h.involutive]
            exact hb.symm
  · intro hxy
    induction hxy with
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
    | rel x y hxy =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      exacts [.rel _ _ (.inl rfl), .rel _ _ (.inr rfl), .rel _ _ (.inr rfl), h.elim]

variable [DecidableEq α]

/-- The ends of an arc that runs through the wires. -/
theorem generatedSetoid_iff_detach (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x)
    (h : IsTwoWires w a b) {x y : α} (hx : w x = x) (hy : w y = y) :
    generatedSetoid e w x y ↔ x = y ∨ detach (detach e a (w a)) b (w b) x = y := by
  have hx' := (h.eq_self_iff x).1 hx
  have hy' := (h.eq_self_iff y).1 hy
  rw [generatedSetoid_iff_joined h, joined_iff_detach he hne h.ne_left ?_ hx'.1 hy'.1,
    joined_iff_detach (detach_detach he a (w a)) (detach_ne hne a (w a)) h.ne_right ?_ hx'.2 hy'.2,
    joined_false_iff (detach_detach (detach_detach he a (w a)) b (w b))]
  · exact fun _ _ h => h.elim
  · rintro x y (⟨rfl, rfl⟩ | h')
    · exact ⟨h.ne, h.ne'⟩
    · exact h'.elim

/-- A class is closed when no arc runs through it to a point that is not on the wires. -/
def IsClosed (e w : α → α) (q : Quotient (generatedSetoid e w)) : Prop :=
  ∀ x, w x = x → q ≠ Quotient.mk _ x

/-- The wire `b` closes up exactly when its ends are joined once the other wire is in place. -/
theorem isClosed_right (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (h : IsTwoWires w a b) :
    IsClosed e w (Quotient.mk _ b) ↔ detach e a (w a) b = w b := by
  have hf := detach_detach he a (w a)
  have hfne := detach_ne hne a (w a)
  constructor
  · intro hq
    by_contra hb
    refine hq (detach e a (w a) b) ((h.eq_self_iff _).2 ⟨⟨fun e' => ?_, fun e' => ?_⟩, hfne b, hb⟩)
      (Quotient.sound ?_)
    · have := hf b
      rw [e', Diagram.detach_left he hne h.ne_left] at this
      exact h.ne.2 this.symm
    · have := hf b
      rw [e', Diagram.detach_right hne h.ne_left] at this
      exact h.ne.1 this.symm
    · exact Checks.TangleJoin.rel_detach he hne h.ne_left (r := generatedSetoid e w)
        (fun x => .rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)) b
  · intro hb x hx hq
    have hx' := (h.eq_self_iff x).1 hx
    have hj := (generatedSetoid_iff_joined h b x).1 (Quotient.exact hq)
    have hs : ∀ x y, (x = b ∧ y = w b) ∨ False → (x ≠ a ∧ x ≠ w a) ∧ y ≠ a ∧ y ≠ w a := by
      rintro x y (⟨rfl, rfl⟩ | h')
      exacts [⟨h.ne, h.ne'⟩, h'.elim]
    rw [joined_iff_detach he hne h.ne_left hs h.ne hx'.1] at hj
    have hp := hj.iff (p := fun z => z = b ∨ z = w b) (fun z => ?_) ?_
    · rcases hp.1 (.inl rfl) with rfl | rfl
      exacts [hx'.2.1 rfl, hx'.2.2 rfl]
    · have hb' : detach e a (w a) (w b) = b := by rw [← hb, hf]
      constructor
      · rintro (h' | h')
        · exact .inr (by rw [← hb, ← h', hf])
        · exact .inl (by rw [← hb', ← h', hf])
      · rintro (rfl | rfl)
        exacts [.inr hb, .inl hb']
    · rintro x y (⟨rfl, rfl⟩ | h')
      exacts [by simp, h'.elim]

omit [DecidableEq α] in
/-- When the wire `a` joins the two ends of one arc, it closes up with this arc alone. -/
theorem eq_or_eq_of_closed (he : ∀ x, e (e x) = x) (h : IsTwoWires w a b) (ha : e a = w a) {x : α}
    (hx : generatedSetoid e w a x) : x = a ∨ x = w a := by
  have ha' : e (w a) = a := by rw [← ha, he]
  refine (((generatedSetoid_iff_joined h a x).1 hx).iff (p := fun z => z = a ∨ z = w a)
    (fun z => ?_) ?_).1 (.inl rfl)
  · constructor
    · rintro (h' | h')
      · exact .inr (by rw [← ha, ← h', he])
      · exact .inl (by rw [← ha', ← h', he])
    · rintro (rfl | rfl)
      exacts [.inr ha, .inl ha']
  · rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h')
    exacts [by simp, by simp [h.ne, h.ne'], h'.elim]

/-- The closed classes of two wires. -/
theorem isClosed_iff (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (h : IsTwoWires w a b)
    (q : Quotient (generatedSetoid e w)) :
    IsClosed e w q ↔ e a = w a ∧ q = Quotient.mk _ a ∨
      detach e a (w a) b = w b ∧ q = Quotient.mk _ b := by
  have ha : Quotient.mk (generatedSetoid e w) (w a) = Quotient.mk _ a :=
    Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))
  have hb : Quotient.mk (generatedSetoid e w) (w b) = Quotient.mk _ b :=
    Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))
  constructor
  · intro hq
    have key : ∀ x, Quotient.mk _ x = q → x = a ∨ x = w a ∨ x = b ∨ x = w b := fun x hx => by
      have := fun hw => hq x hw hx.symm
      rw [h.eq_self_iff] at this
      tauto
    have right : q = Quotient.mk _ b → detach e a (w a) b = w b ∧ q = Quotient.mk _ b := fun h' =>
      ⟨(isClosed_right he hne h).1 (h' ▸ hq), h'⟩
    have left : q = Quotient.mk _ a → e a = w a ∧ q = Quotient.mk _ a ∨
        detach e a (w a) b = w b ∧ q = Quotient.mk _ b := fun h' => by
      have hea : Quotient.mk _ (e a) = q := by
        rw [h']
        exact Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))
      rcases key _ hea with h1 | h1 | h1 | h1
      · exact absurd h1 (hne a)
      · exact .inl ⟨h1, h'⟩
      · exact .inr (right (by rw [← hea, h1]))
      · exact .inr (right (by rw [← hea, h1, hb]))
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rcases key x rfl with rfl | rfl | rfl | rfl
    exacts [left rfl, left ha, .inr (right rfl), .inr (right hb)]
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · intro x hx hq
      have hx' := (h.eq_self_iff x).1 hx
      rcases eq_or_eq_of_closed he h h1 (Quotient.exact hq) with rfl | rfl
      exacts [hx'.1.1 rfl, hx'.1.2 rfl]
    · exact (isClosed_right he hne h).2 h1

/-- **Closed curves.** Each of the two wires closes up when its ends are joined already. -/
theorem card_isClosed (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (h : IsTwoWires w a b) :
    Nat.card {q // IsClosed e w q} = (if e a = w a then 1 else 0) +
      if detach e a (w a) b = w b then 1 else 0 := by
  have hcard : ∀ S : Set (Quotient (generatedSetoid e w)), {q | IsClosed e w q} = S →
      Nat.card {q // IsClosed e w q} = S.ncard := fun S hS => by
    rw [← hS]
    exact Nat.card_coe_set_eq _
  by_cases h1 : e a = w a <;> by_cases h2 : detach e a (w a) b = w b
  · have hab : Quotient.mk (generatedSetoid e w) a ≠ Quotient.mk _ b := fun h' => by
      rcases eq_or_eq_of_closed he h h1 (Quotient.exact h') with h' | h'
      exacts [h.ne.1 h', h.ne.2 h']
    rw [hcard {Quotient.mk _ a, Quotient.mk _ b} (Set.ext fun q => by
      simp [isClosed_iff he hne h, h1, h2]), Set.ncard_pair hab, if_pos h1, if_pos h2]
  · rw [hcard {Quotient.mk _ a} (Set.ext fun q => by simp [isClosed_iff he hne h, h1, h2]),
      Set.ncard_singleton, if_pos h1, if_neg h2]
  · rw [hcard {Quotient.mk _ b} (Set.ext fun q => by simp [isClosed_iff he hne h, h1, h2]),
      Set.ncard_singleton, if_neg h1, if_pos h2]
  · rw [hcard ∅ (Set.ext fun q => by simp [isClosed_iff he hne h, h1, h2]),
      Set.ncard_empty, if_neg h1, if_neg h2]

end Published3.Links.TwoWires

namespace Published3.Links.VirtualTangleCode

open Canon (generatedSetoid)
open Canon.UnorientedVirtualTangleDiagram (smoothPlace smoothSlot)
open Diagram (detach)
open TwoWires

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b) (c : Fin D.numCrossings) (β : Bool)

/-- The smoothing of a crossing joins its four slots in pairs. -/
theorem isTwoWires_slotWire : IsTwoWires (D.slotWire c β) (.inl (c, 0)) (.inl (c, 2)) where
  involutive := D.slotWire_involutive c β
  eq_self_iff := by
    rintro (⟨c', s⟩ | i)
    · by_cases h : c' = c
      · subst h
        have key : ∀ (β : Bool) (s : Fin 4), smoothSlot β s = s ↔
            (s ≠ 0 ∧ s ≠ smoothSlot β 0) ∧ s ≠ 2 ∧ s ≠ smoothSlot β 2 := by decide
        simpa [Canon.UnorientedVirtualTangleDiagram.slotWire] using key β s
      · simp [Canon.UnorientedVirtualTangleDiagram.slotWire, h]
    · simp [Canon.UnorientedVirtualTangleDiagram.slotWire]
  ne := by
    have key : ∀ β : Bool, (2 : Fin 4) ≠ 0 ∧ 2 ≠ smoothSlot β 0 := by decide
    simpa [Canon.UnorientedVirtualTangleDiagram.slotWire] using key β

/-- The smoothing of a crossing, in the two forms. -/
theorem smoothed_ofCode (i : Fin 4) :
    (ofCode D).smoothed c β i = slotEquiv _ b (D.slotWire c β (.inl (c, i))) := by
  have key : ∀ (β : Bool) (i : Fin 4),
      (BarNatan.crossingSmoothing true β).pair i = smoothSlot β i := by decide
  have hw : D.slotWire c β (.inl (c, i)) = .inl (c, smoothSlot β i) := by
    simp [Canon.UnorientedVirtualTangleDiagram.slotWire]
  rw [hw]
  exact congrArg (fun j => (.inr ⟨c, j⟩ : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) b))
    (key β i)

/-- The edges after one arc of the smoothing has been put in. -/
theorem firstJoin_slotEquiv (x : D.Place) :
    (ofCode D).firstJoin c β (slotEquiv _ b x) =
      slotEquiv _ b (detach D.edge (.inl (c, 0)) (D.slotWire c β (.inl (c, 0))) x) := by
  refine (congrArg (fun p => detach (ofCode D).arcs.pair ((ofCode D).dart c 0) p (slotEquiv _ b x))
    (smoothed_ofCode D c β 0)).trans ?_
  exact Diagram.detach_map_injective (slotEquiv _ b).injective (pair_slotEquiv D) (.inl (c, 0)) _ x

/-- The edges after both arcs of the smoothing have been put in. -/
theorem secondJoin_slotEquiv (x : D.Place) :
    (ofCode D).secondJoin c β (slotEquiv _ b x) = slotEquiv _ b
      (detach (detach D.edge (.inl (c, 0)) (D.slotWire c β (.inl (c, 0)))) (.inl (c, 2))
        (D.slotWire c β (.inl (c, 2))) x) := by
  refine (congrArg (fun p => detach ((ofCode D).firstJoin c β) ((ofCode D).dart c 2) p
    (slotEquiv _ b x)) (smoothed_ofCode D c β 2)).trans ?_
  exact Diagram.detach_map_injective (slotEquiv _ b).injective (firstJoin_slotEquiv D c β)
    (.inl (c, 2)) _ x

/-- The new closed curves, in the two forms. -/
theorem newCircles_ofCode : (ofCode D).newCircles c β =
    Nat.card {q // IsClosed D.edge (D.slotWire c β) q} := by
  rw [card_isClosed D.edge_edge D.edge_ne (isTwoWires_slotWire D c β)]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
  · exact (Eq.congr (pair_slotEquiv D (.inl (c, 0))) (smoothed_ofCode D c β 0)).trans
      (slotEquiv _ b).apply_eq_iff_eq
  · exact (Eq.congr (firstJoin_slotEquiv D c β (.inl (c, 2))) (smoothed_ofCode D c β 2)).trans
      (slotEquiv _ b).apply_eq_iff_eq

variable {D c β} {G : Canon.UnorientedVirtualTangleDiagram b}

/-- **A crossing smoothed**, for one numbering of the other crossings. -/
theorem isSmoothedAt_iff (e : Fin G.numCrossings ≃ {i // i ≠ c}) :
    D.IsSmoothedAt c β G e.symm ↔
      (ofCode G).arcs.loops = (ofCode D).arcs.loops + (ofCode D).newCircles c β ∧
        ∀ x, Sum.map id (fun y => ⟨(e y.1).1, y.2⟩) ((ofCode G).arcs.pair x) =
          (ofCode D).secondJoin c β (Sum.map id (fun y => ⟨(e y.1).1, y.2⟩) x) := by
  have hplace : ∀ x : G.Place, Sum.map id (fun y => ⟨(e y.1).1, y.2⟩) (slotEquiv _ b x) =
      slotEquiv D.numCrossings b (smoothPlace e.symm x) := by
    rintro (x | i) <;> rfl
  have hedge : ∀ x : G.Place, generatedSetoid D.edge (D.slotWire c β) (smoothPlace e.symm x)
      (smoothPlace e.symm (G.edge x)) ↔
      Sum.map id (fun y => ⟨(e y.1).1, y.2⟩) ((ofCode G).arcs.pair (slotEquiv _ b x)) =
        (ofCode D).secondJoin c β (Sum.map id (fun y => ⟨(e y.1).1, y.2⟩) (slotEquiv _ b x)) :=
    fun x => by
    have hw := fun y => (Canon.UnorientedVirtualTangleDiagram.slotWire_eq_self_iff (β := β)
      (e := e.symm) (smoothPlace e.symm y)).2 ⟨y, rfl⟩
    have hne : smoothPlace e.symm x ≠ smoothPlace e.symm (G.edge x) := fun h =>
      G.edge_ne x (Canon.UnorientedVirtualTangleDiagram.smoothPlace_injective h).symm
    rw [generatedSetoid_iff_detach D.edge_edge D.edge_ne (isTwoWires_slotWire D c β) (hw x) (hw _),
      or_iff_right hne, eq_comm, ← (slotEquiv D.numCrossings b).apply_eq_iff_eq]
    exact (Eq.congr ((congrArg _ (pair_slotEquiv G x)).trans (hplace (G.edge x)))
      ((congrArg _ (hplace x)).trans (secondJoin_slotEquiv D c β _))).symm
  constructor
  · refine fun H =>
      ⟨H.numFreeCircles.trans (congrArg _ (newCircles_ofCode D c β).symm), fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (slotEquiv _ b).surjective y
    exact (hedge x).1 (H.edge x)
  · exact fun ⟨hl, h⟩ => ⟨fun x => (hedge x).2 (h _),
      hl.trans (congrArg _ (newCircles_ofCode D c β))⟩

/-- **A crossing smoothed.** The code `G` is the code `D` with a crossing smoothed exactly when the
record of `G` is that of `D` with the crossing smoothed. -/
theorem isSmoothing_ofCode_iff : (ofCode D).IsSmoothing c β (ofCode G) ↔
    ∃ e, D.IsSmoothedAt c β G e := by
  constructor
  · rintro ⟨hl, e, he, -⟩
    exact ⟨_, (isSmoothedAt_iff e).2 ⟨hl, he⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨hl, h⟩ := (isSmoothedAt_iff e.symm).1 he
    exact ⟨hl, e.symm, h, fun _ => rfl⟩

end Published3.Links.VirtualTangleCode
