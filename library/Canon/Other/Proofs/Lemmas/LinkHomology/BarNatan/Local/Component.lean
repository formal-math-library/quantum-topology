import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel

/-!
# The component of a smoothing through a point

A point of a code lies on one circle or one arc of the smoothing at each state, and so does a point
of an arc diagram filled with smoothings. The renaming of circles by which a state of a filled
diagram is the diagram filled with the states of the pieces carries the component through each
point to the component through that point.

## Main definitions

* `Canon.BarNatan.Smoothing.Component`: circles and arcs;
* `Canon.UnorientedVirtualTangleDiagram.stateComponent`, `Canon.ArcCode.fillComponent`: the
  component through a point.

## Main results

* `Canon.ArcCode.stateComponent_fill`.
-/

noncomputable section

namespace Canon.BarNatan.Smoothing

open Sum

variable {n : ℕ} (S : Smoothing n)

/-- The two ends of an arc are one component. -/
def ComponentStep (x y : S.Circle ⊕ Fin n) : Prop :=
  ∃ o, x = inr o ∧ y = inr (S.arc o)

/-- The circles and arcs of a smoothing. -/
def Component : Type :=
  Quot S.ComponentStep

variable {S}

/-- A circle as a component. -/
def circleComponent (C : S.Circle) : S.Component :=
  Quot.mk _ (inl C)

/-- The arc at an end as a component. -/
def endComponent (o : Fin n) : S.Component :=
  Quot.mk _ (inr o)

theorem endComponent_arc (o : Fin n) : endComponent (S.arc o) = (endComponent o : S.Component) :=
  (Quot.sound ⟨o, rfl, rfl⟩).symm

theorem circleComponent_injective : Function.Injective (circleComponent (S := S)) := by
  intro C C' h
  let f : S.Component → Option S.Circle := Quot.lift (Sum.elim some fun _ => none)
    fun _ _ ⟨_, hx, hy⟩ => by subst hx hy; rfl
  exact Option.some.inj (congrArg f h)

/-- Components are carried along a renaming of the circles. -/
def Component.map {T : Smoothing n} (θ : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    S.Component → T.Component :=
  Quot.map (Sum.map θ id) fun _ _ ⟨o, hx, hy⟩ =>
    ⟨o, by rw [hx]; rfl, by rw [hy, Cobordism.arc_eq_of_matching hm]; rfl⟩

theorem Component.map_map {T U : Smoothing n} (θ : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (η : T.Circle ≃ U.Circle) (hn : U.matching = T.matching)
    (c : S.Component) :
    Component.map η hn (Component.map θ hm c) = Component.map (θ.trans η) (hn.trans hm) c := by
  induction c using Quot.ind with
  | mk x => rcases x with x | x <;> rfl

theorem circleComponent_ne_endComponent (L : S.Circle) (o : Fin n) :
    circleComponent L ≠ (endComponent o : S.Component) := fun h => by
  let f : S.Component → Option S.Circle := Quot.lift (Sum.elim some fun _ => none)
    fun _ _ ⟨_, hx, hy⟩ => by subst hx hy; rfl
  exact Option.some_ne_none L (congrArg f h)

/-- A renaming of circles is determined by the components it carries to each circle. -/
theorem eq_of_component_map {T : Smoothing n} {θ θ' : S.Circle ≃ T.Circle}
    (hm : T.matching = S.matching) {Y : Type} {τ : Y → S.Component} {τ' : Y → T.Component}
    (h : ∀ y, Component.map θ hm (τ y) = τ' y) (h' : ∀ y, Component.map θ' hm (τ y) = τ' y)
    (hsurj : ∀ L, ∃ y, τ' y = circleComponent L) : θ = θ' := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun L => ?_)
  obtain ⟨y, hy⟩ := hsurj L
  have hL := (h y).trans hy
  have hL' := (h' y).trans hy
  rcases Quot.exists_rep (τ y) with ⟨c | o, hc⟩ <;> rw [← hc] at hL hL'
  · rw [← circleComponent_injective hL, Equiv.symm_apply_apply, Equiv.eq_symm_apply]
    exact circleComponent_injective (hL'.trans hL.symm)
  · exact absurd hL.symm (circleComponent_ne_endComponent L o)

section ReadsClass

variable {Z X : Type} {r : Setoid Z} {rim : Fin n → Z}

variable (r rim) in
/-- The classes that do not reach the rim. -/
abbrev OffRim : Type :=
  {c : Quotient r // ∀ o, Quotient.mk r (rim o) ≠ c}

/-- The component `τ` is the class of the point `z`, when the circles of a smoothing are some
further ones and the classes that do not reach the rim. -/
def ReadsClass (e : S.Circle ≃ X ⊕ OffRim r rim) (z : Z) (τ : S.Component) : Prop :=
  (∃ o, r z (rim o) ∧ τ = endComponent o) ∨
    ∃ L c, τ = circleComponent L ∧ e L = inr c ∧ c.1 = Quotient.mk r z

theorem ReadsClass.of_rel {e : S.Circle ≃ X ⊕ OffRim r rim} {z z' : Z} {τ : S.Component}
    (h : ReadsClass e z τ) (hz : r z z') : ReadsClass e z' τ :=
  h.imp (fun ⟨o, ho, hτ⟩ => ⟨o, r.trans' (r.symm' hz) ho, hτ⟩) fun ⟨L, c, h₁, h₂, h₃⟩ =>
    ⟨L, c, h₁, h₂, h₃.trans (Quotient.sound hz)⟩

/-- Components of two smoothings that are the class of one point correspond. -/
theorem ReadsClass.map_eq {T : Smoothing n} {e : S.Circle ≃ X ⊕ OffRim r rim}
    {e' : T.Circle ≃ X ⊕ OffRim r rim} {z : Z} {τ : S.Component} {τ' : T.Component}
    (h : ReadsClass e z τ) (h' : ReadsClass e' z τ') (hm : T.matching = S.matching)
    (hrim : ∀ o o', r (rim o) (rim o') → o' = o ∨ o' = S.arc o) :
    Component.map (e.trans e'.symm) hm τ = τ' := by
  rcases h with ⟨o, ho, rfl⟩ | ⟨L, c, rfl, hL, hc⟩ <;>
    rcases h' with ⟨o', ho', rfl⟩ | ⟨L', c', rfl, hL', hc'⟩
  · show endComponent o = _
    rcases hrim o o' (r.trans' (r.symm' ho) ho') with rfl | rfl
    · rfl
    · rw [← Cobordism.arc_eq_of_matching hm, endComponent_arc]
  · exact absurd (hc'.trans (Quotient.sound ho)).symm (c'.2 o)
  · exact absurd (hc.trans (Quotient.sound ho')).symm (c.2 o')
  · obtain rfl : c = c' := Subtype.ext (hc.trans hc'.symm)
    show circleComponent (e'.symm (e L)) = _
    rw [hL, ← hL', Equiv.symm_apply_apply]

end ReadsClass

end Canon.BarNatan.Smoothing

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan Sum

variable {b : ℕ} (C : UnorientedVirtualTangleDiagram b)

/-- The points of a code: its places and its free circles. -/
abbrev Spot : Type :=
  C.Place ⊕ Fin C.numFreeCircles

variable {C} (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings))

open scoped Classical in
/-- The component of the smoothing at a state through a point of the code. -/
def stateComponent : C.Spot → (stateSmoothing hC B).Component :=
  Sum.elim
    (fun x => if h : ∃ o, C.stateSetoid B x (inr o) then Smoothing.endComponent h.choose
      else Smoothing.circleComponent (inl ⟨closureUnder C.edge (C.smoothPartner B) x,
        mem_circleSet_iff.2 ⟨x, rfl, not_exists.1 h⟩⟩))
    fun f => Smoothing.circleComponent (inr f)

theorem stateSetoid_inr_inr_iff {o o' : Fin b} :
    C.stateSetoid B (inr o) (inr o') ↔ o' = o ∨ o' = (stateSmoothing hC B).arc o := by
  rw [stateSmoothing_arc]
  constructor
  · intro h
    refine (em (o' = o)).imp_right fun hne => ?_
    exact ((C.stateOtherEnd_eq_iff _).2 ((C.stateJoins_iff _).2 ⟨Ne.symm hne, h⟩)).symm
  · rintro (rfl | rfl)
    · exact .refl _
    · exact ((C.stateJoins_iff _).1 (C.stateJoins_stateOtherEnd B o)).2

theorem stateComponent_of_rim {x : C.Place} {o : Fin b} (h : C.stateSetoid B x (inr o)) :
    stateComponent hC B (inl x) = Smoothing.endComponent o := by
  have he : ∃ o, C.stateSetoid B x (inr o) := ⟨o, h⟩
  simp only [stateComponent, Sum.elim_inl, dif_pos he]
  rcases (stateSetoid_inr_inr_iff hC B).1 (.trans _ _ _ (.symm _ _ h) he.choose_spec) with e | e
  · exact congrArg _ e
  · exact (congrArg _ e).trans (Smoothing.endComponent_arc o)

theorem stateComponent_of_circle {x : C.Place} (h : ∀ o, ¬ C.stateSetoid B x (inr o)) :
    stateComponent hC B (inl x) = Smoothing.circleComponent
      (inl ⟨closureUnder C.edge (C.smoothPartner B) x, mem_circleSet_iff.2 ⟨x, rfl, h⟩⟩) := by
  simp only [stateComponent, Sum.elim_inl, dif_neg (not_exists.2 h)]

/-- Points on one path of a state lie on one component. -/
theorem stateComponent_eq_of_stateSetoid {x y : C.Place} (h : C.stateSetoid B x y) :
    stateComponent hC B (inl x) = stateComponent hC B (inl y) := by
  by_cases hx : ∃ o, C.stateSetoid B x (inr o)
  · obtain ⟨o, ho⟩ := hx
    rw [stateComponent_of_rim hC B ho,
      stateComponent_of_rim hC B (.trans _ _ _ (.symm _ _ h) ho)]
  · have hx' := not_exists.1 hx
    rw [stateComponent_of_circle hC B hx',
      stateComponent_of_circle hC B fun o ho => hx' o (.trans _ _ _ h ho)]
    simp only [closure_eq_of_stateSetoid h]

/-- Each circle of a state passes through a point. -/
theorem exists_stateComponent_eq (L : (stateSmoothing hC B).Circle) :
    ∃ y, stateComponent hC B y = Smoothing.circleComponent L := by
  rcases L with ⟨K, hK⟩ | f
  · obtain ⟨x, hx, hx'⟩ := mem_circleSet_iff.1 hK
    refine ⟨inl x, (stateComponent_of_circle hC B hx').trans ?_⟩
    subst hx
    rfl
  · exact ⟨inr f, rfl⟩

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.ArcCode

open BarNatan BarNatan.Smoothing UnorientedVirtualTangleDiagram Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

section Filling

variable (S : ∀ i, Smoothing (k i))

/-- The points of a diagram with pieces in its holes: those of the pieces, the marked points and
the closed arcs. -/
abbrev FillSpot (Q : Fin d → Type) : Type :=
  ((Σ i, Q i) ⊕ Point k l) ⊕ Fin D.numFreeCircles

open scoped Classical in
/-- The component of the diagram filled with smoothings through a marked point. -/
def pointComponent (a : Point k l) : (D.fillSmoothing S).Component :=
  if h : ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o) then endComponent h.choose
  else circleComponent (inr (inl (exists_eqvGen_loopPoint (not_exists.1 h)).choose))

theorem pointComponent_of_rim {a : Point k l} {o : Fin l}
    (h : EqvGen (Step [holePartner S, D.arc]) a (inr o)) :
    D.pointComponent S a = endComponent o := by
  have he : ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o) := ⟨o, h⟩
  rw [pointComponent, dif_pos he]
  rcases (D.eqvGen_inr_iff S).1 (.trans _ _ _ (.symm _ _ h) he.choose_spec) with e | e
  · exact congrArg _ e
  · exact (congrArg _ e).trans (endComponent_arc (S := D.fillSmoothing S) o)

theorem pointComponent_of_loop {a : Point k l} {L : D.HoleLoop S}
    (h : EqvGen (Step [holePartner S, D.arc]) (loopPoint L) a) :
    D.pointComponent S a = circleComponent (S := D.fillSmoothing S) (inr (inl L)) := by
  have he : ¬ ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o) := fun ⟨o, ho⟩ =>
    not_eqvGen_loopPoint_inr L o (.trans _ _ _ h ho)
  rw [pointComponent, dif_neg he]
  refine congrArg (fun L => circleComponent (S := D.fillSmoothing S) (inr (inl L)))
      (eq_of_eqvGen_loopPoint ?_)
  exact .trans _ _ _ (exists_eqvGen_loopPoint (not_exists.1 he)).choose_spec (.symm _ _ h)

theorem pointComponent_eq_of_eqvGen {a b : Point k l}
    (h : EqvGen (Step [holePartner S, D.arc]) a b) :
    D.pointComponent S a = D.pointComponent S b := by
  by_cases ha : ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o)
  · obtain ⟨o, ho⟩ := ha
    rw [D.pointComponent_of_rim S ho,
      D.pointComponent_of_rim S (.trans _ _ _ (.symm _ _ h) ho)]
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
    rw [D.pointComponent_of_loop S hL, D.pointComponent_of_loop S (.trans _ _ _ hL h)]

/-- A component of a smoothing in a hole as a component of the filled diagram. -/
def holeComponent (i : Fin d) : (S i).Component → (D.fillSmoothing S).Component :=
  Quot.lift
    (Sum.elim (fun c => circleComponent (inl ⟨i, c⟩)) fun o => D.pointComponent S (inl ⟨i, o⟩))
    fun _ _ ⟨_, hx, hy⟩ => by
      subst hx hy
      exact D.pointComponent_eq_of_eqvGen S (.rel _ _ ⟨holePartner S, List.mem_cons_self, rfl⟩)

/-- The component of the filled diagram through a point, from those through the points in the
holes. -/
def fillComponent {Q : Fin d → Type} (τ : ∀ i, Q i → (S i).Component) :
    D.FillSpot Q → (D.fillSmoothing S).Component :=
  Sum.elim (Sum.elim (fun p => D.holeComponent S p.1 (τ p.1 p.2)) (D.pointComponent S))
    fun c => circleComponent (inr (inr c))

end Filling

variable (C : ∀ i, UnorientedVirtualTangleDiagram (k i))

/-- A place of a piece or a marked point, as a point of the filled diagram. -/
def pieceSpot (z : FillPoint (l := l) C) : D.FillSpot fun i => (C i).Spot :=
  inl (Sum.map (fun p => ⟨p.1, inl p.2⟩) id z)

/-- A point of the filled code as a point of the diagram with the pieces. -/
def fillSpot : (D.fill C).Spot → D.FillSpot fun i => (C i).Spot :=
  Sum.elim (fun x => D.pieceSpot C (remainingIncl k ((D.fillPlace C).symm x)))
    fun f => Sum.elim (Sum.elim inr fun p => inl (inl ⟨p.1, inr p.2⟩))
      (fun L => D.pieceSpot C L.point) (D.fillFreeEquiv C f)

variable (hC : ∀ i, (C i).IsPlanar) (B : ∀ i, Finset (Fin (C i).numCrossings))

/-- The component through a point of the diagram filled with the states of the pieces. -/
abbrev pieceComponent : (D.FillSpot fun i => (C i).Spot) →
    (D.fillSmoothing (stateFamily C hC B)).Component :=
  D.fillComponent (stateFamily C hC B) fun i => stateComponent (hC i) (B i)

theorem readsClass_pieceComponent (z : FillPoint (l := l) C) :
    ReadsClass (rim := fun o => (inr (inr o) : FillPoint (l := l) C)) (D.pieceCircleEquiv C B hC)
      z (D.pieceComponent C hC B (D.pieceSpot C z)) := by
  have point : ∀ a, ReadsClass (rim := fun o => (inr (inr o) : FillPoint (l := l) C))
      (D.pieceCircleEquiv C B hC) (inr a) (D.pointComponent (stateFamily C hC B) a) := fun a => by
    by_cases ha : ∃ o, EqvGen (Step [holePartner (stateFamily C hC B), D.arc]) a (inr o)
    · obtain ⟨o, ho⟩ := ha
      exact .inl ⟨o, D.fillClasses_inr C hC B ho, D.pointComponent_of_rim _ ho⟩
    · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
      exact .inr ⟨inr (inl L), D.pieceLoopEquiv C B hC (inr L), D.pointComponent_of_loop _ hL,
        rfl, Quotient.sound (D.fillClasses_inr C hC B hL)⟩
  rcases z with ⟨i, w⟩ | a
  swap
  · exact point a
  show ReadsClass _ _ (D.holeComponent (stateFamily C hC B) i (stateComponent (hC i) (B i) (inl w)))
  by_cases hw : ∃ o, (C i).stateSetoid (B i) w (inr o)
  · obtain ⟨o, ho⟩ := hw
    rw [stateComponent_of_rim (hC i) (B i) ho]
    exact (point (inl ⟨i, o⟩)).of_rel
      (.symm _ _ (D.fillClasses_of_pointLeads C B (.inr ⟨i, w, o, rfl, rfl, ho⟩)))
  · have hw' := not_exists.1 hw
    rw [stateComponent_of_circle (hC i) (B i) hw']
    refine .inr ⟨inl ⟨i, inl _⟩, D.pieceLoopEquiv C B hC (inl ⟨i, _⟩), rfl, rfl, ?_⟩
    refine Quotient.sound (D.fillClasses_inl C (List.mem_singleton_self _) ?_)
    exact (stateSetoid_circlePoint_iff _).2 (((C i).mem_stateClass_iff _).2 (.refl _))

theorem readsClass_stateComponent_fill (hF : (D.fill C).IsPlanar) (x : (D.fill C).Place) :
    ReadsClass (rim := fun o => (inr (inr o) : FillPoint (l := l) C))
      (D.joinedCircleEquiv C B hF) (remainingIncl k ((D.fillPlace C).symm x))
      (stateComponent hF (D.joinedState C B) (inl x)) := by
  by_cases hx : ∃ o, (D.fill C).stateSetoid (D.joinedState C B) x (inr o)
  · obtain ⟨o, ho⟩ := hx
    exact .inl ⟨o, (D.stateSetoid_fill_iff C).1 ho, stateComponent_of_rim hF _ ho⟩
  · have hx' := not_exists.1 hx
    refine .inr ⟨_, D.joinedLoopEquiv C B (inl ⟨_, mem_circleSet_iff.2 ⟨x, rfl, hx'⟩⟩),
      stateComponent_of_circle hF _ hx', rfl, ?_⟩
    refine Quotient.sound ((D.stateSetoid_fill_iff C).1 ?_)
    exact (stateSetoid_circlePoint_iff _).2 (((D.fill C).mem_stateClass_iff _).2 (.refl _))

/-- The renaming by which a state of a filled diagram is the diagram filled with the states of
the pieces carries the component through each point to that through the same point. -/
theorem stateComponent_fill (hF : (D.fill C).IsPlanar) (y : (D.fill C).Spot) :
    Component.map (D.stateCircleEquiv C B hC hF) (D.fill_matching C B hC hF)
        (D.pieceComponent C hC B (D.fillSpot C y)) =
      stateComponent hF (D.joinedState C B) y := by
  have hrim : ∀ o o', D.fillClasses C [B] (inr (inr o)) (inr (inr o')) →
      o' = o ∨ o' = (D.fillSmoothing (stateFamily C hC B)).arc o := by
    intro o o' h
    rw [fillSmoothing_arc]
    rcases D.fillClasses_cases C hC B h with ⟨i, w, w', e, -⟩ | ⟨a, b, ha, hb, hab⟩
    · cases e
    rcases ha with ha | ⟨i, w, o₁, e, -⟩
    swap; · cases e
    rcases hb with hb | ⟨i, w, o₁, e, -⟩
    swap; · cases e
    rw [← inr.inj ha, ← inr.inj hb] at hab
    exact (D.eqvGen_inr_iff _).1 hab
  rcases y with x | f
  · exact (D.readsClass_pieceComponent C hC B _).map_eq (D.readsClass_stateComponent_fill C B hF x)
      (D.fill_matching C B hC hF) hrim
  have hj : ∀ q, D.fillFreeEquiv C f = q →
      D.joinedCircleEquiv C B hF (inr f) =
        Sum.elim inl (fun L => inr (D.joinedLoopEquiv C B (inr L))) q := by
    intro q hq
    show Sum.map id (D.joinedLoopEquiv C B) _ = _
    simp only [Sum.elim_inr, Sum.map_inr, Equiv.sumCongr_apply, Equiv.coe_fn_mk, hq]
    rcases q with q | q <;> rfl
  show Component.map _ _ (D.pieceComponent C hC B (Sum.elim (Sum.elim inr _)
    (fun L => D.pieceSpot C L.point) (D.fillFreeEquiv C f))) =
    circleComponent (S := stateSmoothing hF (D.joinedState C B)) (inr f)
  rcases hq : D.fillFreeEquiv C f with (c | ⟨i, a⟩) | L
  · show circleComponent ((D.joinedCircleEquiv C B hF).symm (inl (inl c))) = _
    exact congrArg circleComponent ((Equiv.symm_apply_eq _).2 (hj _ hq).symm)
  · show circleComponent ((D.joinedCircleEquiv C B hF).symm (inl (inr ⟨i, a⟩))) = _
    exact congrArg circleComponent ((Equiv.symm_apply_eq _).2 (hj _ hq).symm)
  · exact (D.readsClass_pieceComponent C hC B L.point).map_eq
      (e' := D.joinedCircleEquiv C B hF)
      (.inr ⟨inr f, D.joinedLoopEquiv C B (inr L), rfl, hj _ hq, rfl⟩)
      (D.fill_matching C B hC hF) hrim

end Canon.ArcCode

end
