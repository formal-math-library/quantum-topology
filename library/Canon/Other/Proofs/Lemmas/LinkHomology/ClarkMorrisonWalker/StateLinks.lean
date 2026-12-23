import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointSurface
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionTransfer

/-!
# The surface between two states read on points

When the seams and the links of a surface between states relate only points of one class, and
generate these classes, its regions are the classes. Their degrees are then counted by boundary
curves and sides of marks.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan Function LinkHomology Sum DisorientedSurface Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {E : Type} [Fintype E]
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)}

/-- The slot of a side of a mark at either end, as a point. -/
def sidePoint : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B') →
    EndPoint D D'
  | (.inl m, b) => inl (.inl (markSlot D B m b))
  | (.inr m, b) => inr (.inl (markSlot D' B' m b))

/-- Two points lie on one strand or circle of one of the states, or their ends are joined. -/
def PointLink (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram))
    (join : EndPoint D D' → EndPoint D D' → Prop) (e e' : E) : Prop :=
  (∃ P P', p e = some P ∧ p e' = some P' ∧ cutSetoid D (IsDisorientedAt D B) P P') ∨
    (∃ P P', q e = some P ∧ q e' = some P' ∧ cutSetoid D' (IsDisorientedAt D' B') P P') ∨
      ∃ z z', IsEndAt p q e z ∧ IsEndAt p q e' z' ∧ join z z'

/-- The classes that strands, circles and links generate. -/
def linkedPoints (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram))
    (join : EndPoint D D' → EndPoint D D' → Prop) : Setoid E :=
  EqvGen.setoid (PointLink B B' p q join)

theorem sidePoint_liesOn
    (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    EndLiesOn B B' (sidePoint x) (Sum.map (fun m => inr (m, x.2)) (fun m => inr (m, x.2)) x.1) := by
  rcases x with ⟨m | m, b⟩ <;> exact liesOn_markSlot (m, b)

/-- Points on one cell are cut-related at that end. -/
theorem cutSetoid_of_liesOn {P P' : MarkedPoint D.toUnorientedDiagram}
    {a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool}
    (h : LiesOn D B P a) (h' : LiesOn D B P' a) :
    cutSetoid D (IsDisorientedAt D B) P P' := by
  rcases a with (⟨S, hS⟩ | i) | y
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', hx', rfl⟩ := h'
    obtain ⟨e, -⟩ := eq_closure_of_mem_unmarkedCircle hS hx
    exact cutSetoid_of_strandStep (strandStep_of_mem_closure (e ▸ hx'))
  · obtain rfl : P = .inr i := h
    obtain rfl : P' = .inr i := h'
    exact Setoid.refl' _ _
  · exact Setoid.trans' _ (Setoid.symm' _ (cutSetoid_markSlot_of_liesOn h))
      (cutSetoid_markSlot_of_liesOn h')

/-- The two sides of the marks at the ends of one strand are cut-related. -/
theorem cutSetoid_interval (y : StateMark D B × Bool) :
    cutSetoid D (IsDisorientedAt D B) (.inl (markSlot D B y.1 y.2))
      (.inl (markSlot D B (stateInterval y).1 (stateInterval y).2)) :=
  cutSetoid_of_strandStep (stateInterval_spec y).2

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
  (join : EndPoint D D' → EndPoint D D' → Prop) {j : Setoid E}

/-- The surface between two states has the classes as regions, of the weights that the boundary
curves and sides of marks in each give. -/
theorem isPointSurface_stateSurface {w : E → ℤ}
    (hp : ∀ P, ∃ e, p e = some P) (hq : ∀ Q, ∃ e, q e = some Q)
    (hj : j = linkedPoints B B' p q join)
    (hown : ∀ e P Q, p e = some P → q e = some Q → join (inl P) (inr Q))
    (hseam : ∀ x e e', IsEndAt p q e (sidePoint x) →
      IsEndAt p q e' (sidePoint (mate x.1, x.2)) → j e e')
    (hw : ∀ e, p e = none → q e = none → w e = 0)
    (hdeg : ∀ L : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
        (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) → Quotient j,
      (∀ e a, IsAtomAt (stateSurface h join) p q e a → L a = Quotient.mk j e) → ∀ a,
      4 * (2 - (((Finset.univ.filter fun c => L c = L a).image
          (boundaryCurve h.seamOf)).card : ℤ)) -
        (Finset.univ.filter fun x => L (sideAtom h.seamOf x) = L a).card =
      classWeight j w (L a)) :
    IsPointSurface (stateSurface h join) p q j w := by
  subst hj
  set j := linkedPoints B B' p q join
  have hend : ∀ z, ∃ e, IsEndAt p q e z := by
    rintro (P | Q)
    exacts [hp P, hq Q]
  -- points at one atom are related
  have hwell : ∀ {e e' a}, IsAtomAt (stateSurface h join) p q e a →
      IsAtomAt (stateSurface h join) p q e' a → j e e' := by
    intro e e' a ⟨z, c, hz, hc, hca⟩ ⟨z', c', hz', hc', hca'⟩
    have side : ∀ {z e} {x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')},
        IsEndAt p q e z →
        EndLiesOn B B' z (Sum.map (fun m => inr (m, x.2)) (fun m => inr (m, x.2)) x.1) →
        ∃ e₁, IsEndAt p q e₁ (sidePoint x) ∧ j e e₁ := by
      intro z e x hz hc
      obtain ⟨e₁, he₁⟩ := hend (sidePoint x)
      refine ⟨e₁, he₁, .rel _ _ ?_⟩
      obtain ⟨m | m, b⟩ := x <;> rcases z with P | P <;> try exact hc.elim
      · exact .inl ⟨P, _, hz, he₁,
          cutSetoid_of_liesOn (a := inr (m, b)) hc (liesOn_markSlot (m, b))⟩
      · exact .inr (.inl ⟨P, _, hz, he₁,
          cutSetoid_of_liesOn (a := inr (m, b)) hc (liesOn_markSlot (m, b))⟩)
    have hcell : ∀ {c : ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
        ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool)},
        (∃ x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'),
          c = Sum.map (fun m => inr (m, x.2)) (fun m => inr (m, x.2)) x.1 ∧
            endAtom B B' h.seamOf c = sideAtom h.seamOf x) ∨
          (∃ s, c = inl (inl s) ∧ endAtom B B' h.seamOf c = inl s) ∨
            ∃ t, c = inr (inl t) ∧ endAtom B B' h.seamOf c = inr (inl t) := by
      rintro ((s | ⟨m, b⟩) | (t | ⟨m, b⟩))
      · exact .inr (.inl ⟨s, rfl, rfl⟩)
      · exact .inl ⟨(inl m, b), rfl, rfl⟩
      · exact .inr (.inr ⟨t, rfl, rfl⟩)
      · exact .inl ⟨(inr m, b), rfl, rfl⟩
    change endAtom B B' h.seamOf c = a at hca
    change endAtom B B' h.seamOf c' = a at hca'
    have same : c = c' → j e e' := fun hcc => by
      subst hcc
      rcases z with P | P <;> rcases z' with P' | P' <;> rcases c with c | c <;>
        first | exact hc.elim | exact hc'.elim | skip
      · exact .rel _ _ (.inl ⟨P, P', hz, hz', cutSetoid_of_liesOn hc hc'⟩)
      · exact .rel _ _ (.inr (.inl ⟨P, P', hz, hz', cutSetoid_of_liesOn hc hc'⟩))
    rcases hcell (c := c) with ⟨x, hx, hxa⟩ | ⟨s, rfl, hxa⟩ | ⟨t, rfl, hxa⟩ <;>
      rcases hcell (c := c') with ⟨x', hx', hxa'⟩ | ⟨s', rfl, hxa'⟩ | ⟨t', rfl, hxa'⟩ <;>
      have e₀ := (hxa.symm.trans hca).trans (hxa'.symm.trans hca').symm
    · simp only [sideAtom, inr.injEq, Prod.mk.injEq] at e₀
      obtain ⟨e₀, e₁⟩ := e₀
      have hmm : x'.1 = x.1 ∨ x'.1 = mate x.1 := by
        rcases (h.seamOf_eq_iff x.1 _).1 e₀ with hm | hm <;>
          rcases (h.seamOf_eq_iff x'.1 (h.seamOf x'.1)).1 rfl with hm' | hm'
        · exact .inl (hm'.trans hm.symm)
        · exact .inr (hm'.trans (congrArg mate hm.symm))
        · exact .inr ((hm'.trans (h.1 _).symm).trans (congrArg mate hm.symm))
        · exact .inl (hm'.trans hm.symm)
      rcases hmm with hmm | hmm
      · exact same (by rw [hx, hx', hmm, e₁])
      · obtain ⟨a₁, ha₁, ha₁'⟩ := side (x := x) hz (hx ▸ hc)
        obtain ⟨a₂, ha₂, ha₂'⟩ := side (x := x') hz' (hx' ▸ hc')
        refine j.trans ha₁' (j.trans (hseam x a₁ a₂ ha₁ ?_) (j.symm ha₂'))
        rwa [show ((mate x.1, x.2) :
          BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) = x' from
          Prod.ext hmm.symm e₁]
    all_goals simp [sideAtom] at e₀
    · exact same (by rw [e₀])
    · exact same (by rw [e₀])
  have hseamOf : Surjective h.seamOf := fun z => ⟨z.1, (h.seamOf_eq_iff _ _).2 (.inl rfl)⟩
  have hall : ∀ a, ∃ e, IsAtomAt (stateSurface h join) p q e a := by
    have hl : ∀ c, ∃ e, IsAtomAt (stateSurface h join) p q e (endAtom B B' h.seamOf (inl c)) :=
      fun c => by
        obtain ⟨P, hP⟩ := exists_point c
        obtain ⟨e, he⟩ := hp P
        exact ⟨e, inl P, inl c, he, hP, rfl⟩
    have hr : ∀ c, ∃ e, IsAtomAt (stateSurface h join) p q e (endAtom B B' h.seamOf (inr c)) :=
      fun c => by
        obtain ⟨P, hP⟩ := exists_point c
        obtain ⟨e, he⟩ := hq P
        exact ⟨e, inr P, inr c, he, hP, rfl⟩
    rintro (a | a | ⟨z, b⟩)
    · exact hl (inl a)
    · exact hr (inl a)
    · obtain ⟨m | m, rfl⟩ := hseamOf z
      exacts [hl (inr (m, b)), hr (inr (m, b))]
  choose pt hpt using hall
  let L := fun a => Quotient.mk j (pt a)
  have hL : ∀ e a, IsAtomAt (stateSurface h join) p q e a → L a = Quotient.mk j e :=
    fun e a ha => Quotient.sound (hwell (hpt a) ha)
  let link := fun u v : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) =>
    ∃ z z' a b, join z z' ∧ EndLiesOn B B' z a ∧ EndLiesOn B B' z' b ∧
      endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v
  let R := fun u v => IntervalStep h.seamOf u v ∨ link u v
  -- steps keep the labels
  have hkeep : ∀ u v, EqvGen R u v → L u = L v := by
    intro u v huv
    induction huv with
    | rel u v h' =>
      rcases h' with ⟨⟨m | m, b⟩, rfl, rfl⟩ | ⟨z, z', a, b, hzz, ha, hb, rfl, rfl⟩
      · obtain ⟨e, he⟩ := hp (.inl (markSlot D B m b))
        obtain ⟨e', he'⟩ :=
          hp (.inl (markSlot D B (stateInterval (m, b)).1 (stateInterval (m, b)).2))
        refine (hL e _ ⟨inl _, inl (inr (m, b)), he, liesOn_markSlot (m, b), rfl⟩).trans
          (Eq.trans ?_
            (hL e' _ ⟨inl _, inl (inr (stateInterval (m, b))), he', liesOn_markSlot _, rfl⟩).symm)
        exact Quotient.sound (.rel _ _ (.inl ⟨_, _, he, he', cutSetoid_interval (m, b)⟩))
      · obtain ⟨e, he⟩ := hq (.inl (markSlot D' B' m b))
        obtain ⟨e', he'⟩ :=
          hq (.inl (markSlot D' B' (stateInterval (m, b)).1 (stateInterval (m, b)).2))
        refine (hL e _ ⟨inr _, inr (inr (m, b)), he, liesOn_markSlot (m, b), rfl⟩).trans
          (Eq.trans ?_
            (hL e' _ ⟨inr _, inr (inr (stateInterval (m, b))), he', liesOn_markSlot _, rfl⟩).symm)
        exact Quotient.sound (.rel _ _ (.inr (.inl ⟨_, _, he, he', cutSetoid_interval (m, b)⟩)))
      · obtain ⟨e, he⟩ := hend z
        obtain ⟨e', he'⟩ := hend z'
        refine (hL e _ ⟨z, a, he, ha, rfl⟩).trans
          (Eq.trans ?_ (hL e' _ ⟨z', b, he', hb, rfl⟩).symm)
        exact Quotient.sound (.rel _ _ (.inr (.inr ⟨z, z', he, he', hzz⟩)))
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  -- the cells of two points on one strand are joined by intervals
  have hcut : ∀ {P P' : MarkedPoint D.toUnorientedDiagram} {c c'},
      cutSetoid D (IsDisorientedAt D B) P P' → LiesOn D B P c → LiesOn D B P' c' →
      EqvGen R (endAtom B B' h.seamOf (inl c)) (endAtom B B' h.seamOf (inl c')) := by
    intro P P' c c' hPP hc hc'
    rcases eq_or_interval_of_cutSetoid hPP hc hc' with rfl | ⟨y, rfl, rfl⟩
    · exact .refl _
    · exact .rel _ _ (.inl ⟨(inl y.1, y.2), rfl, rfl⟩)
  have hcut' : ∀ {P P' : MarkedPoint D'.toUnorientedDiagram} {c c'},
      cutSetoid D' (IsDisorientedAt D' B') P P' → LiesOn D' B' P c → LiesOn D' B' P' c' →
      EqvGen R (endAtom B B' h.seamOf (inr c)) (endAtom B B' h.seamOf (inr c')) := by
    intro P P' c c' hPP hc hc'
    rcases eq_or_interval_of_cutSetoid hPP hc hc' with rfl | ⟨y, rfl, rfl⟩
    · exact .refl _
    · exact .rel _ _ (.inl ⟨(inr y.1, y.2), rfl, rfl⟩)
  -- the atoms of one point are joined
  have hone : ∀ {e a b}, IsAtomAt (stateSurface h join) p q e a →
      IsAtomAt (stateSurface h join) p q e b → EqvGen R a b := by
    intro e a b ⟨z, c, hz, hc, hca⟩ ⟨z', c', hz', hc', hcb⟩
    subst hca hcb
    rcases z with P | P <;> rcases z' with P' | P' <;> rcases c with c | c <;>
      rcases c' with c' | c' <;> first | exact hc.elim | exact hc'.elim | skip
    · obtain rfl := Option.some.inj (hz.symm.trans hz')
      exact hcut (Setoid.refl' _ _) hc hc'
    · exact .rel _ _ (.inr ⟨_, _, _, _, hown e P P' hz hz', hc, hc', rfl, rfl⟩)
    · exact .symm _ _ (.rel _ _ (.inr ⟨_, _, _, _, hown e P' P hz' hz, hc', hc, rfl, rfl⟩))
    · obtain rfl := Option.some.inj (hz.symm.trans hz')
      exact hcut' (Setoid.refl' _ _) hc hc'
  -- related points have atoms that steps join
  have hlinked : ∀ e e', j e e' → e = e' ∨ ((p e ≠ none ∨ q e ≠ none) ∧
      (p e' ≠ none ∨ q e' ≠ none)) := by
    intro e e' hee
    induction hee with
    | rel e e' h' =>
      right
      rcases h' with ⟨P, P', he, he', -⟩ | ⟨P, P', he, he', -⟩ | ⟨z, z', he, he', -⟩
      · simp [he, he']
      · simp [he, he']
      · have hne : ∀ {e z}, IsEndAt p q e z → p e ≠ none ∨ q e ≠ none := fun {e z} hz => by
          rcases z with P | P
          · exact .inl fun hn => Option.some_ne_none P (hz.symm.trans hn)
          · exact .inr fun hn => Option.some_ne_none P (hz.symm.trans hn)
        exact ⟨hne he, hne he'⟩
    | refl e => exact .inl rfl
    | symm e e' _ ih => exact ih.imp Eq.symm And.symm
    | trans e e' e'' _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      rcases ih' with rfl | ih'
      exacts [.inr ih, .inr ⟨ih.1, ih'.2⟩]
  have hjoined : ∀ {e e' a b}, j e e' → IsAtomAt (stateSurface h join) p q e a →
      IsAtomAt (stateSurface h join) p q e' b →
      (∀ {e a b}, IsAtomAt (stateSurface h join) p q e a →
        IsAtomAt (stateSurface h join) p q e b → EqvGen R a b) → EqvGen R a b := by
    intro e e' a b hee ha hb hsame
    induction hee generalizing a b with
    | rel e e' h' =>
      rcases h' with ⟨P, P', he, he', hPP⟩ | ⟨P, P', he, he', hPP⟩ | ⟨z, z', he, he', hzz⟩
      · obtain ⟨c, hc⟩ := exists_liesOn B P
        obtain ⟨c', hc'⟩ := exists_liesOn B P'
        exact .trans _ _ _ (hsame ha ⟨inl P, inl c, he, hc, rfl⟩)
          (.trans _ _ _ (hcut hPP hc hc') (hsame ⟨inl P', inl c', he', hc', rfl⟩ hb))
      · obtain ⟨c, hc⟩ := exists_liesOn B' P
        obtain ⟨c', hc'⟩ := exists_liesOn B' P'
        exact .trans _ _ _ (hsame ha ⟨inr P, inr c, he, hc, rfl⟩)
          (.trans _ _ _ (hcut' hPP hc hc') (hsame ⟨inr P', inr c', he', hc', rfl⟩ hb))
      · have hcell : ∀ z : EndPoint D D', ∃ c, EndLiesOn B B' z c := by
          rintro (P | P)
          · exact (exists_liesOn B P).elim fun c hc => ⟨inl c, hc⟩
          · exact (exists_liesOn B' P).elim fun c hc => ⟨inr c, hc⟩
        obtain ⟨c, hc⟩ := hcell z
        obtain ⟨c', hc'⟩ := hcell z'
        exact .trans _ _ _ (hsame ha ⟨z, c, he, hc, rfl⟩) (.trans _ _ _
          (.rel _ _ (.inr ⟨z, z', c, c', hzz, hc, hc', rfl, rfl⟩))
          (hsame ⟨z', c', he', hc', rfl⟩ hb))
    | refl e => exact hsame ha hb
    | symm e e' _ ih => exact .symm _ _ (ih hb ha)
    | trans e e' e'' h₁ h₂ ih ih' =>
      rcases hlinked _ _ h₁ with rfl | ⟨-, hmid⟩
      · exact ih' ha hb
      · obtain ⟨c, hc⟩ := exists_isAtomAt_of_ne_none (Y := stateSurface h join) hmid
        exact .trans _ _ _ (ih ha hc) (ih' hc hb)
  have hclass : ∀ a, linkPiece h.seamOf link a = Finset.univ.filter fun b => L b = L a := by
    intro a
    ext b
    exact ⟨fun hb => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hkeep _ _ (Finset.mem_filter.1 hb).2).symm⟩,
      fun hab => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hjoined (Quotient.exact (Finset.mem_filter.1 hab).2.symm) (hpt a) (hpt b) hone⟩⟩
  refine ⟨hseamOf, hp, hq, fun e e' hee hne => ⟨e, j.refl e, ?_⟩, fun e he => ?_, L, hL, ?_⟩
  · exact ((hlinked e e' hee).resolve_left hne).1
  · refine Finset.sum_eq_zero fun x hx => ?_
    have := he x (j.symm (Quotient.exact (Finset.mem_filter.1 hx).2))
    exact hw x this.1 this.2
  · refine (labelComponents_eq (stateSurface h join).countP_eq_one (fun x hx => ?_)
      fun a => ?_).symm
    · obtain ⟨_, hk, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    · refine Multiset.mem_map.2 ⟨linkPiece h.seamOf link a,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hiff : ∀ c, linkPiece h.seamOf link c = linkPiece h.seamOf link a ↔ L c = L a := by
        intro c
        refine Iff.trans (Eq.congr (hclass c) (hclass a)) ?_
        refine ⟨fun e => ?_, fun e => by rw [e]⟩
        have : c ∈ Finset.univ.filter fun b => L b = L c :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        rw [e] at this
        exact (Finset.mem_filter.1 this).2
      refine ComponentData.ext (Finset.filter_congr fun c _ => hiff c) ?_ rfl
      refine Eq.trans ?_ (hdeg L hL a)
      refine congrArg₂ (· - ·) (congrArg (fun n : ℕ => 4 * (2 - (n : ℤ))) ?_)
        (congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun x _ => hiff _)))
      convert congrArg (fun s => (Finset.image (boundaryCurve h.seamOf) s).card)
        (Finset.filter_congr (s := Finset.univ) fun c _ => hiff c) using 3

end Canon.ClarkMorrisonWalker
