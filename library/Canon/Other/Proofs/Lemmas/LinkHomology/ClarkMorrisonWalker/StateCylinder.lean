import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CarriedPoints
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# Surfaces between states along a bijection of crossings

When both ends are joined point by point and the seams follow the crossings, each region is a
strand or circle of points cut where both states are disoriented. One region has one boundary
curve if it meets such a crossing, and two otherwise, so it has degree less one for each of its
slots at a crossing that only one of the states resolves in the disoriented way.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {E : Type} [Fintype E] {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}
  {slot : Fin D.numCrossings × Fin 4 → E}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- The weight of a point: minus one at a slot of a crossing that only one state resolves in the
disoriented way, four at a circle at one end only, and zero elsewhere. -/
def cylinderWeight (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram))
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) (e : E) : ℤ :=
  match p e with
  | some (.inl x) => if IsDisorientedAt D B x.1 ↔ IsDisorientedAt D' B' (σ x.1) then 0 else -1
  | some (.inr _) => if q e = none then 4 else 0
  | none => if q e = none then 0 else 4

omit [Fintype E] in
/-- Atoms on one boundary curve are equal or sides of marks. -/
theorem eq_or_sideAtom_of_eqvGen {S T : DisorientedSmoothing} {Z : Type}
    {o : S.Mark ⊕ T.Mark → Z} {u v : SurfaceAtom S T Z} (h : EqvGen (IntervalStep o) u v) :
    u = v ∨ ((∃ x, u = sideAtom o x) ∧ ∃ x, v = sideAtom o x) := by
  induction h with
  | rel u v h =>
    obtain ⟨x, rfl, rfl⟩ := h
    exact .inr ⟨⟨x, rfl⟩, ⟨_, rfl⟩⟩
  | refl u => exact .inl rfl
  | symm u v _ ih => exact ih.imp Eq.symm And.symm
  | trans u v w _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    exacts [.inr ih, .inr ⟨ih.1, ih'.2⟩]

/-- Two slots are joined exactly if edges and the arcs at the uncut crossings join them. -/
theorem cutSetoid_inl_iff {P : Fin D.numCrossings → Prop} {x y : Fin D.numCrossings × Fin 4} :
    cutSetoid D P (.inl x) (.inl y) ↔
      EqvGen (fun a b => D.edge a = b ∨ (if P a.1 then a else orientedPartner D a) = b) x y := by
  constructor
  · intro h
    suffices ∀ u v : MarkedPoint D.toUnorientedDiagram, cutSetoid D P u v → u = v ∨ ∃ x y,
        u = .inl x ∧ v = .inl y ∧ EqvGen
          (fun a b => D.edge a = b ∨ (if P a.1 then a else orientedPartner D a) = b) x y by
      rcases this _ _ h with h | ⟨_, _, hx, hy, h⟩
      · exact Sum.inl.inj h ▸ .refl x
      · exact Sum.inl.inj hx ▸ Sum.inl.inj hy ▸ h
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ := h
      exacts [.inr ⟨_, _, rfl, rfl, .rel _ _ (.inl rfl)⟩,
        .inr ⟨_, _, rfl, rfl, .rel _ _ (.inr (if_neg hx))⟩]
    | refl u => exact .inl rfl
    | symm u v _ ih =>
      exact ih.imp Eq.symm fun ⟨x, y, hx, hy, h⟩ => ⟨y, x, hy, hx, .symm _ _ h⟩
    | trans u v w _ _ ih ih' =>
      rcases ih with rfl | ⟨x, y, rfl, rfl, h⟩
      · exact ih'
      rcases ih' with rfl | ⟨y', z, hy, rfl, h'⟩
      · exact .inr ⟨_, _, rfl, rfl, h⟩
      · exact .inr ⟨_, _, rfl, rfl, .trans _ _ _ h (Sum.inl.inj hy ▸ h')⟩
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact cutSetoid_edge a
      · split
        · exact Setoid.refl' _ _
        · exact cutSetoid_orientedPartner ‹_›
    | refl a => exact Setoid.refl' _ _
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- A strand has exactly two slots at cut crossings if it has one. -/
theorem card_cut_of_mem {P : Fin D.numCrossings → Prop} {x v : Fin D.numCrossings × Fin 4}
    (hv : P v.1) (hxv : cutSetoid D P (.inl x) (.inl v)) :
    (Finset.univ.filter fun y => cutSetoid D P (.inl x) (.inl y) ∧ P y.1).card = 2 := by
  let s : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun a => if P a.1 then a else orientedPartner D a
  have hs : Involutive s := fun a => by
    by_cases ha : P a.1
    · simp [s, ha]
    · simp [s, ha, orientedPartner_involutive a]
  have hfix : ∀ a, s a = a ↔ P a.1 := fun a => by
    refine ⟨fun h => ?_, fun h => if_pos h⟩
    by_contra ha
    exact orientedPartner_ne a ((if_neg ha).symm.trans h)
  obtain ⟨u, ⟨huv, hu, hru⟩, huniq⟩ := Gluing.existsUnique_end_of_right D.edge_edge hs
    (fun z hz => absurd hz (D.edge_ne z)) ((hfix v).2 hv)
  rw [Finset.card_eq_two]
  refine ⟨v, u, huv.symm, Finset.ext fun y => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hyP⟩
    refine or_iff_not_imp_left.2 fun hne => huniq y ⟨hne, .inr ((hfix y).2 hyP), ?_⟩
    exact cutSetoid_inl_iff.1 (Setoid.trans' _ (Setoid.symm' _ hxv) hy)
  · rintro (rfl | rfl)
    · exact ⟨hxv, hv⟩
    · exact ⟨Setoid.trans' _ hxv (cutSetoid_inl_iff.2 hru),
        (hfix _).1 (hu.resolve_left (D.edge_ne _))⟩

/-- Both ends of a seam lie on it. -/
theorem IsSeamPairing.seamOf_mate {S T : DisorientedSmoothing}
    {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark} (h : IsSeamPairing mate) (m : S.Mark ⊕ T.Mark) :
    h.seamOf (mate m) = h.seamOf m := by
  refine (h.seamOf_eq_iff _ _).2 ?_
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · exact .inr (congrArg mate e)
  · exact .inl ((congrArg mate e).trans (h.1 _))

/-- Marks on one seam are equal or its two ends. -/
theorem IsSeamPairing.eq_or_eq_mate {S T : DisorientedSmoothing}
    {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark} (h : IsSeamPairing mate) {a b : S.Mark ⊕ T.Mark}
    (e : h.seamOf a = h.seamOf b) : a = b ∨ a = mate b := by
  rcases (h.seamOf_eq_iff a _).1 e with ha | ha <;>
    rcases (h.seamOf_eq_iff b _).1 rfl with hb | hb
  · exact .inl (ha.trans hb.symm)
  · exact .inr (ha.trans ((h.1 _).symm.trans (congrArg mate hb.symm)))
  · exact .inr (ha.trans (congrArg mate hb.symm))
  · exact .inl (ha.trans hb.symm)

namespace IsCarried

variable (h : IsCarried σ p q slot)
include h

omit [Fintype E] in
/-- The class of a free circle. -/
private theorem degree_free
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (H : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    {join : EndPoint D D' → EndPoint D D' → Prop} {j : Setoid E}
    {L : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) → Quotient j}
    (hL : ∀ e a, IsAtomAt (stateSurface H join) p q e a → L a = Quotient.mk j e) {e : E}
    (hslot : ∀ x, e ≠ slot x) (halone : ∀ e', j e e' → e' = e)
    (hnoside : ∀ x, L (sideAtom H.seamOf x) ≠ Quotient.mk j e) (hend : p e ≠ none ∨ q e ≠ none) :
    4 * (2 - (((Finset.univ.filter fun c => L c = Quotient.mk j e).image
        (boundaryCurve H.seamOf)).card : ℤ)) - (∅ : Finset (BoundarySide
          (disorientedSmoothing D B) (disorientedSmoothing D' B'))).card =
      cylinderWeight σ p q B B' e := by
  -- each end gives one circle atom
  have hone : ∀ c, L c = Quotient.mk j e ↔
      (∃ i, p e = some (.inr i) ∧ c = inl (inr i)) ∨
        ∃ i, q e = some (.inr i) ∧ c = inr (inl (inr i)) := by
    intro c
    constructor
    · intro hc
      have key : ∀ {z}, IsEndAt p q e z → (∃ i, z = inl (.inr i)) ∨ ∃ i, z = inr (.inr i) := by
        rintro ((x | i) | (x | i)) hz
        · exact absurd ((h.lower_eq _ _).1 hz) (hslot x)
        · exact .inl ⟨i, rfl⟩
        · obtain ⟨y, rfl⟩ := (σ.surjective.prodMap surjective_id) x
          exact absurd ((h.upper_eq _ _).1 hz) (hslot y)
        · exact .inr ⟨i, rfl⟩
      rcases c with s | t | ⟨z, b⟩
      · obtain ⟨z, hz⟩ := exists_point (inl s : _ ⊕ StateMark D B × Bool)
        obtain ⟨e', he'⟩ := (h.existsUnique_lower z).exists
        obtain rfl := halone e' (j.symm (Quotient.exact
          ((hL e' _ ⟨inl z, inl (inl s), he', hz, rfl⟩).symm.trans hc)))
        rcases key (z := inl z) he' with ⟨i, hi⟩ | ⟨i, hi⟩
        · obtain rfl := Sum.inl.inj hi
          rcases s with ⟨S, hS⟩ | i'
          · obtain ⟨_, _, hh⟩ := hz
            exact absurd hh Sum.inr_ne_inl
          · obtain rfl := Sum.inr.inj hz
            exact .inl ⟨_, he', rfl⟩
        · exact absurd hi Sum.inl_ne_inr
      · obtain ⟨z, hz⟩ := exists_point (inl t : _ ⊕ StateMark D' B' × Bool)
        obtain ⟨e', he'⟩ := (h.existsUnique_upper z).exists
        obtain rfl := halone e' (j.symm (Quotient.exact
          ((hL e' _ ⟨inr z, inr (inl t), he', hz, rfl⟩).symm.trans hc)))
        rcases key (z := inr z) he' with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact absurd hi Sum.inr_ne_inl
        · obtain rfl := Sum.inr.inj hi
          rcases t with ⟨S, hS⟩ | i'
          · obtain ⟨_, _, hh⟩ := hz
            exact absurd hh Sum.inr_ne_inl
          · obtain rfl := Sum.inr.inj hz
            exact .inr ⟨_, he', rfl⟩
      · obtain ⟨m, hm⟩ : ∃ m, H.seamOf m = z := ⟨z.1, (H.seamOf_eq_iff _ _).2 (.inl rfl)⟩
        subst hm
        exact absurd hc (hnoside (m, b))
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hL e _ ⟨inl (.inr i), inl (inl (inr i)), hi, rfl, rfl⟩
      · exact hL e _ ⟨inr (.inr i), inr (inl (inr i)), hi, rfl, rfl⟩
  have hinj : Set.InjOn (boundaryCurve H.seamOf)
      (Finset.univ.filter fun c => L c = Quotient.mk j e : Finset _) := by
    intro u hu v _ huv
    rcases eq_or_sideAtom_of_eqvGen (boundaryCurve_eq_iff.1 huv) with h' | ⟨⟨x, rfl⟩, -⟩
    · exact h'
    · exact absurd (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 (hnoside x)
  rw [Finset.card_image_of_injOn hinj, Finset.card_empty]
  rcases hp : p e with _ | (x | i)
  · rcases hq : q e with _ | (x | i)
    · exact absurd hend (by simp [hp, hq])
    · obtain ⟨y, rfl⟩ := (σ.surjective.prodMap surjective_id) x
      exact absurd ((h.upper_eq _ _).1 hq) (hslot y)
    · rw [show (Finset.univ.filter fun c => L c = Quotient.mk j e) = {inr (inl (inr i))} by
        refine Finset.ext fun c => (Finset.mem_filter.trans ?_).trans Finset.mem_singleton.symm
        simp [hone, hp, hq]]
      simp only [cylinderWeight, hp, hq]
      erw [Finset.card_singleton]
      simp
  · exact absurd ((h.lower_eq _ _).1 hp) (hslot x)
  · rcases hq : q e with _ | (x | i')
    · rw [show (Finset.univ.filter fun c => L c = Quotient.mk j e) = {inl (inr i)} by
        refine Finset.ext fun c => (Finset.mem_filter.trans ?_).trans Finset.mem_singleton.symm
        simp [hone, hp, hq]]
      simp only [cylinderWeight, hp, hq]
      erw [Finset.card_singleton]
      simp
    · obtain ⟨y, rfl⟩ := (σ.surjective.prodMap surjective_id) x
      exact absurd ((h.upper_eq _ _).1 hq) (hslot y)
    · rw [show (Finset.univ.filter fun c => L c = Quotient.mk j e).card = 2 from
        Finset.card_eq_two.2 ⟨inl (inr i), inr (inl (inr i')), inl_ne_inr, by
          refine Finset.ext fun c => Finset.mem_filter.trans (Iff.trans ?_
            (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm)
          simp [hone, hp, hq]
          exact Iff.rfl⟩]
      simp [cylinderWeight, hp, hq]

/-- The class of a slot. -/
private theorem degree_slot
    (H : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B')
      (crossingMate σ B B'))
    {L : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
        (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) →
      Quotient (carriedStrands slot
        fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c))}
    (x₀ : Fin D.numCrossings × Fin 4)
    (hLl : ∀ {e : E} {z} {c}, p e = some z → LiesOn D B z c →
      L (endAtom B B' H.seamOf (inl c)) = Quotient.mk _ e)
    (hLr : ∀ {e : E} {z} {c}, q e = some z → LiesOn D' B' z c →
      L (endAtom B B' H.seamOf (inr c)) = Quotient.mk _ e)
    (hside : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
      ∃ y, L (sideAtom H.seamOf x) = Quotient.mk _ (slot y) ∧
        sidePoint x = Sum.elim (fun _ => inl (.inl y))
          (fun _ => inr (.inl (Prod.map σ id y))) x.1) :
    4 * (2 - (((Finset.univ.filter fun c => L c = Quotient.mk _ (slot x₀)).image
        (boundaryCurve H.seamOf)).card : ℤ)) -
      (Finset.univ.filter fun x => L (sideAtom H.seamOf x) = Quotient.mk _ (slot x₀)).card =
    classWeight _ (cylinderWeight σ p q B B')
      (Quotient.mk (carriedStrands slot
        fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c)) (slot x₀)) := by
  let P := fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c)
  let j := carriedStrands slot P
  have hcls : ∀ y, Quotient.mk j (slot y) = Quotient.mk j (slot x₀) ↔
      cutSetoid D P (.inl x₀) (.inl y) := fun y => by
    rw [Quotient.eq]
    refine ⟨fun hy => ?_, fun hy => j.symm (carriedStrands_rel hy)⟩
    obtain ⟨z, hz, hxz⟩ := (carriedStrands_slot_iff h.slot_injective).1 (j.symm hy)
    exact h.slot_injective hz ▸ hxz
  have hsl := h.lower_slot
  have hsl' := h.upper_slot
  have hsurj : Surjective (Prod.map σ (id : Fin 4 → Fin 4)) :=
    σ.surjective.prodMap surjective_id
  have hmate : ∀ m, crossingMate σ B B' (inl m) = if hd : IsDisorientedAt D' B' (σ m.1.1) then
      inr (⟨σ m.1.1, hd⟩, m.2) else inl (m.1, !m.2) := fun _ => rfl
  have hmate' : ∀ m, crossingMate σ B B' (inr m) =
      if hd : IsDisorientedAt D B (σ.symm m.1.1) then inl (⟨σ.symm m.1.1, hd⟩, m.2)
      else inr (m.1, !m.2) := fun _ => rfl
  -- one curve at each end
  have lowerCurve : ∀ {u v : MarkedPoint D.toUnorientedDiagram}, cutSetoid D P u v →
      ∀ {c c'}, LiesOn D B u c → LiesOn D B v c' →
        EqvGen (IntervalStep H.seamOf) (endAtom B B' H.seamOf (inl c))
          (endAtom B B' H.seamOf (inl c')) := by
    have same : ∀ {u v c c'}, cutSetoid D (IsDisorientedAt D B) u v → LiesOn D B u c →
        LiesOn D B v c' → EqvGen (IntervalStep H.seamOf) (endAtom B B' H.seamOf (inl c))
          (endAtom B B' H.seamOf (inl c')) := by
      intro u v c c' huv hc hc'
      rcases eq_or_interval_of_cutSetoid huv hc hc' with rfl | ⟨y, rfl, rfl⟩
      · exact .refl _
      · exact .rel _ _ ⟨(inl y.1, y.2), rfl, rfl⟩
    intro u v huv
    induction huv with
    | rel u v hr =>
      intro c c' hc hc'
      obtain ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ := hr
      · exact same (cutSetoid_edge x) hc hc'
      by_cases hB : IsDisorientedAt D B x.1
      · obtain ⟨⟨⟨⟨k, hk⟩, t⟩, b⟩, rfl⟩ := exists_markSlot hB
        rw [orientedPartner_markSlot ⟨k, hk⟩ t b] at hc'
        have hseq : H.seamOf (inl (⟨k, hk⟩, t)) = H.seamOf (inl (⟨k, hk⟩, !t)) := by
          have hm : crossingMate σ B B' (inl (⟨k, hk⟩, t)) = inl (⟨k, hk⟩, !t) :=
            (hmate _).trans (dif_neg fun hd => hx ⟨hk, hd⟩)
          exact (H.seamOf_mate _).symm.trans (congrArg H.seamOf hm)
        refine .trans _ _ _ (same (Setoid.refl' _ _) hc (liesOn_markSlot ((⟨k, hk⟩, t), b))) ?_
        rw [show endAtom B B' H.seamOf (inl (inr ((⟨k, hk⟩, t), b))) =
          endAtom B B' H.seamOf (inl (inr ((⟨k, hk⟩, !t), b))) from
            congrArg (fun z => inr (inr (z, b))) hseq]
        exact same (Setoid.refl' _ _) (liesOn_markSlot ((⟨k, hk⟩, !t), b)) hc'
      · exact same (cutSetoid_orientedPartner hB) hc hc'
    | refl u => exact fun hc hc' => same (Setoid.refl' _ _) hc hc'
    | symm u v _ ih => exact fun hc hc' => .symm _ _ (ih hc' hc)
    | trans u v w _ _ ih ih' =>
      intro c c' hc hc'
      obtain ⟨d, hd⟩ := exists_liesOn B v
      exact .trans _ _ _ (ih hc hd) (ih' hd hc')
  have upperCurve : ∀ {x y : Fin D.numCrossings × Fin 4}, cutSetoid D P (.inl x) (.inl y) →
      ∀ {c c'}, LiesOn D' B' (.inl (Prod.map σ id x)) c →
        LiesOn D' B' (.inl (Prod.map σ id y)) c' →
        EqvGen (IntervalStep H.seamOf) (endAtom B B' H.seamOf (inr c))
          (endAtom B B' H.seamOf (inr c')) := by
    have same : ∀ {u v c c'}, cutSetoid D' (IsDisorientedAt D' B') u v → LiesOn D' B' u c →
        LiesOn D' B' v c' → EqvGen (IntervalStep H.seamOf) (endAtom B B' H.seamOf (inr c))
          (endAtom B B' H.seamOf (inr c')) := by
      intro u v c c' huv hc hc'
      rcases eq_or_interval_of_cutSetoid huv hc hc' with rfl | ⟨y, rfl, rfl⟩
      · exact .refl _
      · exact .rel _ _ ⟨(inr y.1, y.2), rfl, rfl⟩
    intro x y hxy
    replace hxy := cutSetoid_inl_iff.1 hxy
    induction hxy with
    | rel x y hr =>
      intro c c' hc hc'
      rcases hr with rfl | rfl
      · rw [h.edge_eq] at hc'
        exact same (cutSetoid_edge _) hc hc'
      split at hc'
      · exact same (Setoid.refl' _ _) hc hc'
      next hx =>
      rw [← h.orientedPartner_eq] at hc'
      by_cases hB : IsDisorientedAt D' B' (σ x.1)
      · obtain ⟨⟨⟨⟨k, hk⟩, t⟩, b⟩, hkx⟩ :=
          exists_markSlot (x := Prod.map σ id x) (B := B') hB
        obtain rfl : k = σ x.1 := congrArg Prod.fst hkx
        rw [← hkx] at hc hc'
        rw [orientedPartner_markSlot ⟨σ x.1, hk⟩ t b] at hc'
        have hseq : H.seamOf (inr (⟨σ x.1, hk⟩, t)) = H.seamOf (inr (⟨σ x.1, hk⟩, !t)) := by
          have hm : crossingMate σ B B' (inr (⟨σ x.1, hk⟩, t)) = inr (⟨σ x.1, hk⟩, !t) :=
            (hmate' _).trans (dif_neg fun hd => hx ⟨by simpa using hd, hk⟩)
          exact (H.seamOf_mate _).symm.trans (congrArg H.seamOf hm)
        refine .trans _ _ _ (same (Setoid.refl' _ _) hc (liesOn_markSlot ((⟨σ x.1, hk⟩, t), b))) ?_
        rw [show endAtom B B' H.seamOf (inr (inr ((⟨σ x.1, hk⟩, t), b))) =
          endAtom B B' H.seamOf (inr (inr ((⟨σ x.1, hk⟩, !t), b))) from
            congrArg (fun z => inr (inr (z, b))) hseq]
        exact same (Setoid.refl' _ _) (liesOn_markSlot ((⟨σ x.1, hk⟩, !t), b)) hc'
      · exact same (cutSetoid_orientedPartner hB) hc hc'
    | refl x => exact fun hc hc' => same (Setoid.refl' _ _) hc hc'
    | symm x y _ ih => exact fun hc hc' => .symm _ _ (ih hc' hc)
    | trans x y z _ _ ih ih' =>
      intro c c' hc hc'
      obtain ⟨d, hd⟩ := exists_liesOn B' (.inl (Prod.map σ id y))
      exact .trans _ _ _ (ih hc hd) (ih' hd hc')
  obtain ⟨c₀, hc₀⟩ := exists_liesOn B (.inl x₀)
  obtain ⟨d₀, hd₀⟩ := exists_liesOn B' (.inl (Prod.map σ id x₀))
  -- the slot of a point of the class
  have lowerSlot : ∀ {u c}, LiesOn D B u c →
      L (endAtom B B' H.seamOf (inl c)) = Quotient.mk j (slot x₀) →
      ∃ y, u = .inl y ∧ cutSetoid D P (.inl x₀) (.inl y) := by
    intro u c hu hc
    obtain ⟨e, he⟩ := (h.existsUnique_lower u).exists
    obtain ⟨y, rfl, hy⟩ := (carriedStrands_slot_iff h.slot_injective).1
      (j.symm (Quotient.exact ((hLl he hu).symm.trans hc)))
    exact ⟨y, (Option.some.inj ((hsl y).symm.trans he)).symm, hy⟩
  have upperSlot : ∀ {u c}, LiesOn D' B' u c →
      L (endAtom B B' H.seamOf (inr c)) = Quotient.mk j (slot x₀) →
      ∃ y, u = .inl (Prod.map σ id y) ∧ cutSetoid D P (.inl x₀) (.inl y) := by
    intro u c hu hc
    obtain ⟨e, he⟩ := (h.existsUnique_upper u).exists
    obtain ⟨y, rfl, hy⟩ := (carriedStrands_slot_iff h.slot_injective).1
      (j.symm (Quotient.exact ((hLr he hu).symm.trans hc)))
    exact ⟨y, (Option.some.inj ((hsl' y).symm.trans he)).symm, hy⟩
  set bot := endAtom B B' H.seamOf (inl c₀)
  set top := endAtom B B' H.seamOf (inr d₀)
  have hbot : L bot = Quotient.mk j (slot x₀) := hLl (hsl x₀) hc₀
  have htop : L top = Quotient.mk j (slot x₀) := hLr (hsl' x₀) hd₀
  have hcases : ∀ a, L a = Quotient.mk j (slot x₀) →
      boundaryCurve H.seamOf a = boundaryCurve H.seamOf bot ∨
        boundaryCurve H.seamOf a = boundaryCurve H.seamOf top := by
    intro a ha
    have hl : ∀ c, L (endAtom B B' H.seamOf (inl c)) = Quotient.mk j (slot x₀) →
        boundaryCurve H.seamOf (endAtom B B' H.seamOf (inl c)) = boundaryCurve H.seamOf bot := by
      intro c hc
      obtain ⟨u, hu⟩ := exists_point c
      obtain ⟨y, rfl, hy⟩ := lowerSlot hu hc
      exact boundaryCurve_eq_iff.2 (.symm _ _ (lowerCurve hy hc₀ hu))
    have hr : ∀ c, L (endAtom B B' H.seamOf (inr c)) = Quotient.mk j (slot x₀) →
        boundaryCurve H.seamOf (endAtom B B' H.seamOf (inr c)) = boundaryCurve H.seamOf top := by
      intro c hc
      obtain ⟨u, hu⟩ := exists_point c
      obtain ⟨y, rfl, hy⟩ := upperSlot hu hc
      exact boundaryCurve_eq_iff.2 (.symm _ _ (upperCurve hy hd₀ hu))
    rcases a with s | t | ⟨z, b⟩
    · exact .inl (hl (inl s) ha)
    · exact .inr (hr (inl t) ha)
    · obtain ⟨m | m, hm⟩ : ∃ m, H.seamOf m = z := ⟨z.1, (H.seamOf_eq_iff _ _).2 (.inl rfl)⟩
      all_goals subst hm
      exacts [.inl (hl (inr (m, b)) ha), .inr (hr (inr (m, b)) ha)]
  have himg : (Finset.univ.filter fun c => L c = Quotient.mk j (slot x₀)).image
      (boundaryCurve H.seamOf) = {boundaryCurve H.seamOf bot, boundaryCurve H.seamOf top} := by
    refine Finset.ext fun C => Iff.trans Finset.mem_image (Iff.trans ?_
      (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm)
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hcases a (Finset.mem_filter.1 ha).2
    · rintro (rfl | rfl)
      exacts [⟨bot, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbot⟩, rfl⟩,
        ⟨top, Finset.mem_filter.2 ⟨Finset.mem_univ _, htop⟩, rfl⟩]
  -- the counts of slots of the class
  let inClass : Finset (Fin D.numCrossings × Fin 4) :=
    Finset.univ.filter fun y => cutSetoid D P (.inl x₀) (.inl y)
  have hsides : (Finset.univ.filter fun x =>
      L (sideAtom H.seamOf x) = Quotient.mk j (slot x₀)).card =
      (inClass.filter fun y => IsDisorientedAt D B y.1).card +
        (inClass.filter fun y => IsDisorientedAt D' B' (σ y.1)).card := by
    rw [← Finset.card_disjSum]
    choose g hg hg' using hside
    refine Finset.card_bij
      (fun x _ => Sum.elim (fun _ => inl (g x)) (fun _ => inr (g x)) x.1) ?_ ?_ ?_
    · rintro ⟨m | m, b⟩ hx <;> have hx' := (hg _).symm.trans (Finset.mem_filter.1 hx).2
      · have hy : markSlot D B m b = g (inl m, b) := Sum.inl.inj (Sum.inl.inj (hg' (inl m, b)))
        refine Finset.inl_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcls _).1 hx'⟩, ?_⟩)
        rw [← hy]
        exact m.1.2
      · have hy : markSlot D' B' m b = Prod.map σ id (g (inr m, b)) :=
          Sum.inl.inj (Sum.inr.inj (hg' (inr m, b)))
        refine Finset.inr_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcls _).1 hx'⟩, ?_⟩)
        rw [show σ (g (inr m, b)).1 = (markSlot D' B' m b).1 from congrArg Prod.fst hy.symm]
        exact m.1.2
    · rintro ⟨m | m, b⟩ _ ⟨m' | m', b'⟩ _ he <;>
        simp only [Sum.elim_inl, Sum.elim_inr, inl.injEq, inr.injEq, reduceCtorEq] at he
      · have hs : markSlot D B m b = markSlot D B m' b' :=
          (Sum.inl.inj (Sum.inl.inj (hg' (inl m, b)))).trans
            (he.trans (Sum.inl.inj (Sum.inl.inj (hg' (inl m', b')))).symm)
        have := markSlot_injective (a₁ := (m, b)) (a₂ := (m', b')) hs
        cases this
        rfl
      · have hs : markSlot D' B' m b = markSlot D' B' m' b' :=
          (Sum.inl.inj (Sum.inr.inj (hg' (inr m, b)))).trans
            ((congrArg (Prod.map σ id) he).trans
              (Sum.inl.inj (Sum.inr.inj (hg' (inr m', b')))).symm)
        have := markSlot_injective (a₁ := (m, b)) (a₂ := (m', b')) hs
        cases this
        rfl
    · rintro (y | y) hy
      · obtain ⟨hy, hB⟩ := Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hy)
        obtain ⟨⟨m, b⟩, hmy⟩ := exists_markSlot hB
        have hgy : g (inl m, b) = y :=
          (Sum.inl.inj (Sum.inl.inj (hg' (inl m, b)))).symm.trans hmy
        exact ⟨(inl m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, (hg _).trans
          ((hcls _).2 (hgy ▸ (Finset.mem_filter.1 hy).2))⟩, congrArg inl hgy⟩
      · obtain ⟨hy, hB⟩ := Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hy)
        obtain ⟨⟨m, b⟩, hmy⟩ := exists_markSlot (x := Prod.map σ id y) (B := B') hB
        have hgy : g (inr m, b) = y := (σ.injective.prodMap injective_id)
          ((Sum.inl.inj (Sum.inr.inj (hg' (inr m, b)))).symm.trans hmy)
        exact ⟨(inr m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, (hg _).trans
          ((hcls _).2 (hgy ▸ (Finset.mem_filter.1 hy).2))⟩, congrArg inr hgy⟩
  have hweight : classWeight j (cylinderWeight σ p q B B') (Quotient.mk j (slot x₀)) =
      -((inClass.filter fun y =>
        ¬(IsDisorientedAt D B y.1 ↔ IsDisorientedAt D' B' (σ y.1))).card : ℤ) := by
    rw [classWeight]
    have himage : (Finset.univ.filter fun e => Quotient.mk j e = Quotient.mk j (slot x₀)) =
        inClass.image slot := by
      ext e
      simp only [inClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro he
        obtain ⟨y, rfl, hy⟩ := (carriedStrands_slot_iff h.slot_injective).1
          (j.symm (Quotient.exact he))
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hcls y).2 hy
    rw [himage, Finset.sum_image h.slot_injective.injOn, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [cylinderWeight, hsl y]
    split_ifs <;> simp
  have hsplit : (inClass.filter fun y => IsDisorientedAt D B y.1).card +
      (inClass.filter fun y => IsDisorientedAt D' B' (σ y.1)).card =
      (inClass.filter fun y =>
        ¬(IsDisorientedAt D B y.1 ↔ IsDisorientedAt D' B' (σ y.1))).card +
        2 * (inClass.filter fun y => P y.1).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h₁ : IsDisorientedAt D B y.1 <;> by_cases h₂ : IsDisorientedAt D' B' (σ y.1) <;>
      simp [P, h₁, h₂]
  rw [hweight, hsides, hsplit, himg]
  by_cases hv : ∃ v ∈ inClass, P v.1
  · obtain ⟨v, hv, hPv⟩ := hv
    have hxv : cutSetoid D P (.inl x₀) (.inl v) := (Finset.mem_filter.1 hv).2
    obtain ⟨⟨⟨⟨k, hk⟩, t⟩, b⟩, rfl⟩ := exists_markSlot hPv.1
    have hk' : IsDisorientedAt D' B' (σ k) := hPv.2
    have hm : crossingMate σ B B' (inl (⟨k, hk⟩, t)) = inr (⟨σ k, hk'⟩, t) :=
      (hmate _).trans (dif_pos hk')
    have hl := lowerCurve hxv hc₀ (liesOn_markSlot ((⟨k, hk⟩, t), b))
    have hr := upperCurve hxv hd₀ (c' := inr ((⟨σ k, hk'⟩, t), b)) (by
      rw [← h.markSlot_eq hk hk']
      exact liesOn_markSlot _)
    have heq : endAtom B B' H.seamOf (inl (inr ((⟨k, hk⟩, t), b))) =
        endAtom B B' H.seamOf (inr (inr ((⟨σ k, hk'⟩, t), b))) := by
      refine congrArg (fun z => inr (inr (z, b))) ?_
      exact (H.seamOf_mate _).symm.trans (congrArg H.seamOf hm)
    have hone : boundaryCurve H.seamOf bot = boundaryCurve H.seamOf top :=
      boundaryCurve_eq_iff.2 (.trans _ _ _ hl (heq ▸ .symm _ _ hr))
    have htwo : (inClass.filter fun y => P y.1).card = 2 := by
      rw [← card_cut_of_mem hPv hxv]
      exact congrArg Finset.card (by ext y; simp [inClass])
    rw [htwo, hone, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    push_cast
    ring
  · push Not at hv
    have hzero : (inClass.filter fun y => P y.1).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y hy => hv y hy)
    -- without a vertical seam no step leaves the lower end
    have hne : boundaryCurve H.seamOf bot ≠ boundaryCurve H.seamOf top := by
      intro heq
      have hinv : ∀ u w, EqvGen (IntervalStep H.seamOf) u w →
          ((∃ c, u = endAtom B B' H.seamOf (inl c) ∧ L u = Quotient.mk j (slot x₀)) ↔
            ∃ c, w = endAtom B B' H.seamOf (inl c) ∧ L w = Quotient.mk j (slot x₀)) := by
        have lower : ∀ (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')),
            (∃ c, sideAtom H.seamOf x = endAtom B B' H.seamOf (inl c)) →
            L (sideAtom H.seamOf x) = Quotient.mk j (slot x₀) → ∃ m, x.1 = inl m := by
          intro x ⟨c, hc⟩ hx
          obtain ⟨m | m, b⟩ := x
          · exact ⟨m, rfl⟩
          exfalso
          rcases c with s | ⟨m₀, b₀⟩
          · exact absurd hc Sum.inr_ne_inl
          obtain ⟨hs, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hc))
          have hms : inr m = crossingMate σ B B' (inl m₀) :=
            (H.eq_or_eq_mate hs).resolve_left inr_ne_inl
          by_cases hd : IsDisorientedAt D' B' (σ m₀.1.1)
          · obtain ⟨y, hy, hy'⟩ := lowerSlot (liesOn_markSlot (m₀, b))
              ((congrArg L hc.symm).trans hx)
            exact hv (markSlot D B m₀ b) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Sum.inl.inj hy).symm ▸ hy'⟩) ⟨m₀.1.2, hd⟩
          · rw [hmate, dif_neg hd] at hms
            exact Sum.inr_ne_inl hms
        intro u w huw
        induction huw with
        | rel u w hr =>
          obtain ⟨x, rfl, rfl⟩ := hr
          have key : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
              (∃ c, sideAtom H.seamOf x = endAtom B B' H.seamOf (inl c) ∧
                L (sideAtom H.seamOf x) = Quotient.mk j (slot x₀)) →
              ∃ c, sideAtom H.seamOf (boundaryInterval _ _ x) = endAtom B B' H.seamOf (inl c) ∧
                L (sideAtom H.seamOf (boundaryInterval _ _ x)) = Quotient.mk j (slot x₀) := by
            rintro x ⟨c, hc, hx⟩
            obtain ⟨m, hm⟩ := lower x ⟨c, hc⟩ hx
            obtain ⟨m', b⟩ := x
            obtain rfl : m' = inl m := hm
            refine ⟨inr (stateInterval (m, b)), rfl, ?_⟩
            refine (hLl (hsl _) (liesOn_markSlot (stateInterval (m, b)))).trans ?_
            refine Eq.trans ?_ hx
            refine Eq.trans ?_ (hLl (hsl _) (liesOn_markSlot (m, b))).symm
            exact Quotient.sound (j.symm (carriedStrands_rel
              (cutSetoid_mono (fun _ hc => hc.1) (cutSetoid_interval (m, b)))))
          refine ⟨key x, fun hw => ?_⟩
          have := key _ hw
          rwa [boundaryInterval_boundaryInterval] at this
        | refl u => rfl
        | symm u w _ ih => exact ih.symm
        | trans u v w _ _ ih ih' => exact ih.trans ih'
      obtain ⟨c, hc, -⟩ := (hinv _ _ (boundaryCurve_eq_iff.1 heq)).1 ⟨c₀, rfl, hbot⟩
      rcases d₀ with t | ⟨m, b⟩
      · rcases c with s | y <;> simp [top, endAtom] at hc
      · rcases c with s | ⟨m₀, b₀⟩
        · simp [top, endAtom] at hc
        · obtain ⟨hs, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hc))
          have hms : inr m = crossingMate σ B B' (inl m₀) :=
            (H.eq_or_eq_mate hs).resolve_left inr_ne_inl
          by_cases hd : IsDisorientedAt D' B' (σ m₀.1.1)
          · obtain ⟨y, hy, hy'⟩ := lowerSlot (liesOn_markSlot (m₀, b))
              ((congrArg L hc.symm).trans htop)
            exact hv (markSlot D B m₀ b) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Sum.inl.inj hy).symm ▸ hy'⟩) ⟨m₀.1.2, hd⟩
          · rw [hmate, dif_neg hd] at hms
            exact Sum.inr_ne_inl hms
    rw [hzero, Finset.card_pair hne]
    push_cast
    ring

/-- The surface between two states along carried points, with the seams at the crossings. -/
theorem isPointSurface (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q) :
    IsPointSurface (stateSurface (isSeamPairing_crossingMate σ B B') join) p q
      (carriedStrands slot fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c))
      (cylinderWeight σ p q B B') := by
  set P := fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c) with hP
  set j := carriedStrands slot P
  set H := isSeamPairing_crossingMate σ B B'
  have hsl : ∀ x, p (slot x) = some (.inl x) := h.lower_slot
  have hsl' : ∀ x, q (slot x) = some (.inl (Prod.map σ id x)) := h.upper_slot
  have hmate : ∀ m, crossingMate σ B B' (inl m) = if hd : IsDisorientedAt D' B' (σ m.1.1) then
      inr (⟨σ m.1.1, hd⟩, m.2) else inl (m.1, !m.2) := fun _ => rfl
  refine isPointSurface_stateSurface H join (fun z => (h.existsUnique_lower z).exists)
    (fun z => (h.existsUnique_upper z).exists) (h.linkedPoints_eq B B' hjoin).symm
    (fun e z z' hz hz' => (hjoin _ _).2 ⟨e, z, z', rfl, rfl, hz, hz'⟩) ?seam
    (fun e he he' => by simp [cylinderWeight, he, he']) ?deg
  case seam =>
    rintro ⟨⟨⟨c, hc⟩, t⟩ | ⟨⟨c', hc'⟩, t⟩, b⟩ e e' he he'
    · obtain rfl := (h.lower_eq _ _).1 he
      by_cases hd : IsDisorientedAt D' B' (σ c)
      · have hm : crossingMate σ B B' (inl (⟨c, hc⟩, t)) = inr (⟨σ c, hd⟩, t) :=
          (hmate _).trans (dif_pos hd)
        replace he' : q e' = some (.inl (markSlot D' B' (⟨σ c, hd⟩, t) b)) :=
          Eq.mp (congrArg (fun m => IsEndAt p q e' (sidePoint (m, b))) hm) he'
        rw [h.markSlot_eq hc hd] at he'
        rw [(h.upper_eq _ _).1 he']
      · have hm : crossingMate σ B B' (inl (⟨c, hc⟩, t)) = inl (⟨c, hc⟩, !t) :=
          (hmate _).trans (dif_neg hd)
        replace he' : p e' = some (.inl (markSlot D B (⟨c, hc⟩, !t) b)) :=
          Eq.mp (congrArg (fun m => IsEndAt p q e' (sidePoint (m, b))) hm) he'
        obtain rfl := (h.lower_eq _ _).1 he'
        exact carriedStrands_rel (orientedPartner_markSlot ⟨c, hc⟩ t b ▸
          cutSetoid_orientedPartner fun hP' => hd hP'.2)
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      change q e = some (.inl (markSlot D' B' (⟨σ c, hc'⟩, t) b)) at he
      by_cases hd : IsDisorientedAt D B c
      · have hm : crossingMate σ B B' (inr (⟨σ c, hc'⟩, t)) = inl (⟨c, hd⟩, t) := by
          simp [crossingMate, hd]
        replace he' : p e' = some (.inl (markSlot D B (⟨c, hd⟩, t) b)) :=
          Eq.mp (congrArg (fun m => IsEndAt p q e' (sidePoint (m, b))) hm) he'
        obtain rfl := (h.lower_eq _ _).1 he'
        rw [h.markSlot_eq hd hc'] at he
        rw [(h.upper_eq _ _).1 he]
      · have hm : crossingMate σ B B' (inr (⟨σ c, hc'⟩, t)) = inr (⟨σ c, hc'⟩, !t) := by
          simp [crossingMate, hd]
        replace he' : q e' = some (.inl (markSlot D' B' (⟨σ c, hc'⟩, !t) b)) :=
          Eq.mp (congrArg (fun m => IsEndAt p q e' (sidePoint (m, b))) hm) he'
        have hx : ∀ t, ∃ x : Fin D.numCrossings × Fin 4, x.1 = c ∧
            markSlot D' B' (⟨σ c, hc'⟩, t) b = Prod.map σ id x := fun t =>
          ⟨(c, (markSlot D' B' (⟨σ c, hc'⟩, t) b).2), rfl, Prod.ext rfl rfl⟩
        obtain ⟨x, hx₁, hx₂⟩ := hx t
        obtain ⟨y, -, hy₂⟩ := hx !t
        rw [hx₂] at he
        rw [hy₂] at he'
        rw [(h.upper_eq _ _).1 he, (h.upper_eq _ _).1 he']
        refine carriedStrands_rel ?_
        have : orientedPartner D x = y := (σ.injective.prodMap injective_id) (by
          rw [← h.orientedPartner_eq, ← hx₂, ← hy₂]
          exact orientedPartner_markSlot ⟨σ c, hc'⟩ t b)
        exact this ▸ cutSetoid_orientedPartner fun hP' => hd (hx₁ ▸ hP'.1)
  case deg =>
    intro L hL a
    set Y := stateSurface H join
    have hLl : ∀ {e : E} {z} {c}, p e = some z → LiesOn D B z c →
        L (endAtom B B' H.seamOf (inl c)) = Quotient.mk j e :=
      fun {e z c} hz hc => hL e _ ⟨inl z, inl c, hz, hc, rfl⟩
    have hLr : ∀ {e : E} {z} {c}, q e = some z → LiesOn D' B' z c →
        L (endAtom B B' H.seamOf (inr c)) = Quotient.mk j e :=
      fun {e z c} hz hc => hL e _ ⟨inr z, inr c, hz, hc, rfl⟩
    -- an atom with its point
    obtain ⟨e, he⟩ : ∃ e, IsAtomAt Y p q e a := by
      have hl : ∀ c, ∃ e, IsAtomAt Y p q e (endAtom B B' H.seamOf (inl c)) := fun c => by
        obtain ⟨z, hz⟩ := exists_point c
        obtain ⟨e, he⟩ := (h.existsUnique_lower z).exists
        exact ⟨e, inl z, inl c, he, hz, rfl⟩
      have hr : ∀ c, ∃ e, IsAtomAt Y p q e (endAtom B B' H.seamOf (inr c)) := fun c => by
        obtain ⟨z, hz⟩ := exists_point c
        obtain ⟨e, he⟩ := (h.existsUnique_upper z).exists
        exact ⟨e, inr z, inr c, he, hz, rfl⟩
      rcases a with a | a | ⟨z, b⟩
      · exact hl (inl a)
      · exact hr (inl a)
      · obtain ⟨m | m, hm⟩ : ∃ m, H.seamOf m = z := ⟨z.1, (H.seamOf_eq_iff _ _).2 (.inl rfl)⟩
        all_goals subst hm
        exacts [hl (inr (m, b)), hr (inr (m, b))]
    rw [hL e a he]
    -- the class of a point is read off an atom of it
    have hside : ∀ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
        ∃ y, L (sideAtom H.seamOf x) = Quotient.mk j (slot y) ∧
          sidePoint x = Sum.elim (fun _ => inl (.inl y))
            (fun _ => inr (.inl (Prod.map σ id y))) x.1 := by
      rintro ⟨m | m, b⟩
      · exact ⟨markSlot D B m b, hLl (hsl _) (liesOn_markSlot (m, b)), rfl⟩
      · obtain ⟨y, hy⟩ : ∃ y, Prod.map σ id y = markSlot D' B' m b :=
          (σ.surjective.prodMap surjective_id) _
        exact ⟨y, hLr ((hsl' y).trans (by rw [hy])) (liesOn_markSlot (m, b)), by
          simp [sidePoint, hy]⟩
    by_cases hslot : ∃ x, e = slot x
    · obtain ⟨x₀, rfl⟩ := hslot
      exact degree_slot h H x₀ hLl hLr hside
    · push Not at hslot
      have halone : ∀ e', j e e' → e' = e := fun _ => eq_of_carriedStrands hslot
      -- a free circle: its atoms at the ends are circles, each a curve of its own
      have hweight : classWeight j (cylinderWeight σ p q B B') (Quotient.mk j e) =
          cylinderWeight σ p q B B' e := by
        refine Finset.sum_eq_single_of_mem e ?_ fun e' he' hne => ?_
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        · exact absurd (halone e' (j.symm (Quotient.exact (Finset.mem_filter.1 he').2))) hne
      have hnoside : ∀ x, L (sideAtom H.seamOf x) ≠ Quotient.mk j e := fun x hx => by
        obtain ⟨y, hy, -⟩ := hside x
        exact hslot y (halone _ (j.symm (Quotient.exact (hy.symm.trans hx)))).symm
      rw [hweight, Finset.filter_eq_empty_iff.2 fun x _ => hnoside x]
      refine degree_free h H hL hslot halone hnoside ?_
      obtain ⟨z, c, hz, -, -⟩ := he
      rcases z with z | z
      · exact .inl fun hn => Option.some_ne_none z (hz.symm.trans hn)
      · exact .inr fun hn => Option.some_ne_none z (hz.symm.trans hn)

end IsCarried

end Canon.ClarkMorrisonWalker
