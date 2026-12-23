import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledClasses

/-!
# The circles of a state of a filled arc diagram

The circles of a state of a filled arc diagram correspond to those of the arc diagram filled with
the smoothings of the pieces at their states.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan Sum

variable {b : ℕ} {C : UnorientedVirtualTangleDiagram b} {B : Finset (Fin C.numCrossings)}

theorem exists_mem_circle (K : {S // S ∈ C.circleSet B}) : ∃ x, x ∈ K.1 := by
  obtain ⟨x, hx, -⟩ := mem_circleSet_iff.1 K.2
  exact ⟨x, hx ▸ (C.mem_stateClass_iff B).2 (.refl _)⟩

/-- A place on a circle of a state. -/
noncomputable def circlePoint (K : {S // S ∈ C.circleSet B}) : C.Place :=
  (exists_mem_circle K).choose

theorem stateSetoid_circlePoint_iff (K : {S // S ∈ C.circleSet B}) {y : C.Place} :
    C.stateSetoid B (circlePoint K) y ↔ y ∈ K.1 := by
  obtain ⟨x, hx, -⟩ := mem_circleSet_iff.1 K.2
  have h : C.stateSetoid B x (circlePoint K) :=
    (C.mem_stateClass_iff B).1 (hx ▸ (exists_mem_circle K).choose_spec)
  rw [hx, C.mem_stateClass_iff B]
  exact ⟨fun h' => .trans _ _ _ h h', fun h' => .trans _ _ _ (.symm _ _ h) h'⟩

theorem not_stateSetoid_circlePoint_inr (K : {S // S ∈ C.circleSet B}) (i : Fin b) :
    ¬ C.stateSetoid B (circlePoint K) (inr i) := fun h => by
  have := (Finset.mem_filter.1 K.2).2 i
  exact this ((stateSetoid_circlePoint_iff K).1 h)

theorem eq_of_stateSetoid_circlePoint {K K' : {S // S ∈ C.circleSet B}}
    (h : C.stateSetoid B (circlePoint K) (circlePoint K')) : K = K' :=
  Subtype.ext (Finset.ext fun y => by
    rw [← stateSetoid_circlePoint_iff, ← stateSetoid_circlePoint_iff]
    exact ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩)

theorem exists_circlePoint {x : C.Place} (hx : ∀ i, ¬ C.stateSetoid B x (inr i)) :
    ∃ K : {S // S ∈ C.circleSet B}, C.stateSetoid B (circlePoint K) x := by
  refine ⟨⟨_, mem_circleSet_iff.2 ⟨x, rfl, hx⟩⟩, ?_⟩
  exact (stateSetoid_circlePoint_iff _).2 ((C.mem_stateClass_iff B).2 (.refl _))

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.ArcCode

open BarNatan UnorientedVirtualTangleDiagram Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  (C : ∀ i, UnorientedVirtualTangleDiagram (k i))

/-- The closed arcs of the diagram and the free circles of the pieces. -/
abbrev FillFree : Type :=
  Fin D.numFreeCircles ⊕ Σ i, Fin (C i).numFreeCircles

/-- The loops that the edges of the pieces form with the arcs. -/
abbrev EdgeLoop : Type :=
  {S // S ∈ D.loops fun i => (C i).edge}

variable {D C}

/-- A point on a loop of edges and arcs. -/
noncomputable def EdgeLoop.point (S : D.EdgeLoop C) : FillPoint (l := l) C :=
  (D.loops_nonempty (fun i => (C i).edge_edge) S.2).choose

theorem EdgeLoop.point_mem (S : D.EdgeLoop C) : S.point ∈ S.1 :=
  (D.loops_nonempty (fun i => (C i).edge_edge) S.2).choose_spec

theorem EdgeLoop.eq_of_fillClasses {S S' : D.EdgeLoop C}
    {Bs : List (∀ i, Finset (Fin (C i).numCrossings))}
    (h : D.fillClasses C Bs S.point S'.point) : S = S' := by
  have h' := D.glueSetoid_of_mem_loop (fun i => (C i).edge_edge) (fun i => (C i).edge_ne) S.2
    S.point_mem h
  refine Subtype.ext (Finset.ext fun z => ?_)
  rw [D.mem_loop_iff (fun i => (C i).edge_edge) S.2 S.point_mem,
    D.mem_loop_iff (fun i => (C i).edge_edge) S'.2 S'.point_mem]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ h') h, fun h => .trans _ _ _ h' h⟩

theorem EdgeLoop.not_fillClasses (S : D.EdgeLoop C)
    {Bs : List (∀ i, Finset (Fin (C i).numCrossings))}
    (a : Remaining l fun i => Fin (C i).numCrossings × Fin 4) :
    ¬ D.fillClasses C Bs S.point (remainingIncl k a) :=
  D.not_gluedClasses_loop_remainingIncl (fun i => (C i).edge_edge) (fun i => (C i).edge_ne) S.2
    S.point_mem a

variable (D C) in
/-- Every point lies on an edge path from a place of the filled diagram or on an edge loop. -/
theorem exists_place_or_edgeLoop (Bs : List (∀ i, Finset (Fin (C i).numCrossings)))
    (z : FillPoint (l := l) C) :
    (∃ x, D.fillClasses C Bs (remainingIncl k ((D.fillPlace C).symm x)) z) ∨
      ∃ S : D.EdgeLoop C, D.fillClasses C Bs S.point z := by
  rcases D.exists_glueSetoid_or_mem_loops (e := fun i => (C i).edge) (fun i => (C i).edge_edge) z
    with ⟨a, ha⟩ | h
  · exact .inl ⟨D.fillPlace C a, by
      rw [Equiv.symm_apply_apply]
      exact .symm _ _ (D.gluedClasses_of_glueSetoid ha)⟩
  · refine .inr ⟨⟨_, h⟩, D.gluedClasses_of_glueSetoid ?_⟩
    refine (D.mem_loop_iff (fun i => (C i).edge_edge) h (EdgeLoop.point_mem ⟨_, h⟩)).1 ?_
    exact (D.mem_glueClass_iff fun i => (C i).edge_edge).2 (.refl _)

variable (D C) (B : ∀ i, Finset (Fin (C i).numCrossings))

/-- The classes at a state that do not reach the rim. -/
abbrev FillLoop : Type :=
  {c : Quotient (D.fillClasses C [B]) // ∀ o, Quotient.mk _ (inr (inr o)) ≠ c}

/-- The circles of a state of the pieces in the diagram: free circles, and classes off the rim. -/
abbrev FillCircle : Type :=
  D.FillFree C ⊕ D.FillLoop C B

/-- A point on each circle of a state of the filled diagram through crossings and on each loop of
edges. -/
noncomputable def joinedLoopPoint :
    {S // S ∈ (D.fill C).circleSet (D.joinedState C B)} ⊕ D.EdgeLoop C → FillPoint (l := l) C :=
  Sum.elim (fun K => remainingIncl k ((D.fillPlace C).symm (circlePoint K))) EdgeLoop.point

/-- A point on each circle of the pieces and on each new loop. -/
noncomputable def pieceLoopPoint (hC : ∀ i, (C i).IsPlanar) :
    (Σ i, {S // S ∈ (C i).circleSet (B i)}) ⊕ D.HoleLoop (stateFamily C hC B) →
      FillPoint (l := l) C :=
  Sum.elim (fun K => inl ⟨K.1, circlePoint K.2⟩) fun L => inr (loopPoint L)

/-- A representative of each loop gives the classes off the rim. -/
private noncomputable def fillLoopEquiv {L : Type} (rep : L → FillPoint (l := l) C)
    (hrim : ∀ K o, ¬ D.fillClasses C [B] (inr (inr o)) (rep K))
    (hinj : ∀ K K', D.fillClasses C [B] (rep K) (rep K') → K = K')
    (hsurj : ∀ z, (∀ o, ¬ D.fillClasses C [B] (inr (inr o)) z) →
      ∃ K, D.fillClasses C [B] (rep K) z) :
    L ≃ D.FillLoop C B :=
  Equiv.ofBijective (fun K => ⟨Quotient.mk _ (rep K), fun o h => hrim K o (Quotient.exact h)⟩)
    ⟨fun K K' h => hinj K K' (Quotient.exact (congrArg Subtype.val h)), fun ⟨c, hc⟩ => by
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      obtain ⟨K, hK⟩ := hsurj z fun o h => hc o (Quotient.sound h)
      exact ⟨K, Subtype.ext (Quotient.sound hK)⟩⟩

/-- The circles of a state of the filled diagram and the edge loops are the classes off the rim. -/
noncomputable def joinedLoopEquiv :
    {S // S ∈ (D.fill C).circleSet (D.joinedState C B)} ⊕ D.EdgeLoop C ≃ D.FillLoop C B :=
  D.fillLoopEquiv C B (D.joinedLoopPoint C B)
    (fun K o h => by
      rcases K with K | S
      · exact not_stateSetoid_circlePoint_inr K o ((D.stateSetoid_fill_iff C).2 (.symm _ _ h))
      · exact S.not_fillClasses (inr o) (.symm _ _ h))
    (fun K K' h => by
      rcases K with K | S <;> rcases K' with K' | S'
      · exact congrArg inl (eq_of_stateSetoid_circlePoint ((D.stateSetoid_fill_iff C).2 h))
      · exact absurd (.symm _ _ h) (S'.not_fillClasses _)
      · exact absurd h (S.not_fillClasses _)
      · exact congrArg inr (EdgeLoop.eq_of_fillClasses h))
    fun z hz => by
      rcases D.exists_place_or_edgeLoop C [B] z with ⟨x, hx⟩ | ⟨S, hS⟩
      · obtain ⟨K, hK⟩ := exists_circlePoint (C := D.fill C) (B := D.joinedState C B) (x := x)
          fun o ho => hz o (.trans _ _ _ (.symm _ _ ((D.stateSetoid_fill_iff C).1 ho)) hx)
        exact ⟨inl K, .trans _ _ _ ((D.stateSetoid_fill_iff C).1 hK) hx⟩
      · exact ⟨inr S, hS⟩

variable (hC : ∀ i, (C i).IsPlanar)

/-- The circles in the pieces and the new loops are the classes off the rim. -/
noncomputable def pieceLoopEquiv :
    (Σ i, {S // S ∈ (C i).circleSet (B i)}) ⊕ D.HoleLoop (stateFamily C hC B) ≃
      D.FillLoop C B :=
  D.fillLoopEquiv C B (D.pieceLoopPoint C B hC)
    (fun K o h => by
      rcases D.fillClasses_cases C hC B h with ⟨i, w, w', e, -⟩ | ⟨a, b, ha, hb, hab⟩
      · cases e
      rcases ha with e | ⟨i, w, o', e, -⟩
      swap; · cases e
      obtain rfl := inr.inj e
      rcases K with ⟨i, K⟩ | K
      · rcases hb with e | ⟨i', w, o', e, -, hw⟩
        · cases e
        cases inl.inj e
        exact not_stateSetoid_circlePoint_inr K o' hw
      · rcases hb with e | ⟨i', w, o', e, -⟩
        · obtain rfl := inr.inj e
          exact not_eqvGen_loopPoint_inr K o (.symm _ _ hab)
        · cases e)
    (fun K K' h => by
      have hout : ∀ {i} {K : {S // S ∈ (C i).circleSet (B i)}} {a : Point k l},
          ¬ PointLeads C B (inl ⟨i, circlePoint K⟩ : FillPoint (l := l) C) a := by
        rintro i K a (e | ⟨i', w, o, e, -, hw⟩)
        · cases e
        cases inl.inj e
        exact not_stateSetoid_circlePoint_inr K o hw
      rcases D.fillClasses_cases C hC B h with ⟨i, w, w', e, e', hw⟩ | ⟨a, b, ha, hb, hab⟩
      · rcases K with ⟨i₁, K⟩ | K
        swap; · cases e
        rcases K' with ⟨i₂, K'⟩ | K'
        swap; · cases e'
        cases inl.inj e
        cases inl.inj e'
        exact congrArg inl (congrArg (Sigma.mk _) (eq_of_stateSetoid_circlePoint hw))
      · rcases K with ⟨i₁, K⟩ | K
        · exact absurd ha hout
        rcases K' with ⟨i₂, K'⟩ | K'
        · exact absurd hb hout
        rcases ha with e | ⟨i, w, o, e, -⟩
        swap; · cases e
        rcases hb with e' | ⟨i, w, o, e', -⟩
        swap; · cases e'
        obtain rfl := inr.inj e
        obtain rfl := inr.inj e'
        rw [eq_of_eqvGen_loopPoint hab])
    fun z hz => by
      have houter : ∀ a, D.fillClasses C [B] z (inr a) →
          ∃ K, D.fillClasses C [B] (D.pieceLoopPoint C B hC K) z := by
        intro a ha
        obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (D := D) (S := stateFamily C hC B) (x := a)
          fun o ho => hz o (.symm _ _ (.trans _ _ _ ha (D.fillClasses_inr C hC B ho)))
        exact ⟨inr L, .trans _ _ _ (D.fillClasses_inr C hC B hL) (.symm _ _ ha)⟩
      rcases z with ⟨i, w⟩ | x
      · by_cases h : ∃ o, (C i).stateSetoid (B i) w (inr o)
        · obtain ⟨o, ho⟩ := h
          exact houter (inl ⟨i, o⟩)
            (D.fillClasses_of_pointLeads C B (.inr ⟨i, w, o, rfl, rfl, ho⟩))
        · obtain ⟨K, hK⟩ := exists_circlePoint (C := C i) (B := B i) (x := w)
            fun o ho => h ⟨o, ho⟩
          exact ⟨inl ⟨i, K⟩, D.fillClasses_inl C (List.mem_singleton_self _) hK⟩
      · exact houter x (.refl _)

/-- The free circles of a filled diagram: those of both levels and the edge loops. -/
noncomputable def fillFreeEquiv :
    Fin (D.fill C).numFreeCircles ≃ D.FillFree C ⊕ D.EdgeLoop C :=
  finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr
    finSigmaFinEquiv.symm)).sumCongr (D.loops fun i => (C i).edge).equivFin.symm)

/-- The circles of a state of the filled diagram. -/
noncomputable def joinedCircleEquiv (hF : (D.fill C).IsPlanar) :
    (stateSmoothing hF (D.joinedState C B)).Circle ≃ D.FillCircle C B :=
  ((Equiv.refl _).sumCongr (D.fillFreeEquiv C)).trans
    (({ toFun := Sum.elim (inr ∘ inl) (Sum.elim inl (inr ∘ inr))
        invFun := Sum.elim (inr ∘ inl) (Sum.elim inl (inr ∘ inr))
        left_inv := by rintro (a | a | a) <;> rfl
        right_inv := by rintro (a | a | a) <;> rfl } :
      {S // S ∈ (D.fill C).circleSet (D.joinedState C B)} ⊕ (D.FillFree C ⊕ D.EdgeLoop C) ≃
        D.FillFree C ⊕ ({S // S ∈ (D.fill C).circleSet (D.joinedState C B)} ⊕ D.EdgeLoop C)).trans
      ((Equiv.refl _).sumCongr (D.joinedLoopEquiv C B)))

/-- The circles of the diagram filled with the smoothings of the pieces. -/
noncomputable def pieceCircleEquiv :
    (D.fillSmoothing (stateFamily C hC B)).Circle ≃ D.FillCircle C B :=
  ({  toFun := Sum.elim
        (fun c => Sum.elim (fun K => inr (inl ⟨c.1, K⟩)) (fun a => inl (inr ⟨c.1, a⟩)) c.2)
        (Sum.elim (inr ∘ inr) (inl ∘ inl))
      invFun := Sum.elim (Sum.elim (inr ∘ inr) fun a => inl ⟨a.1, inr a.2⟩)
        (Sum.elim (fun K => inl ⟨K.1, inl K.2⟩) (inr ∘ inl))
      left_inv := by rintro (⟨i, a | a⟩ | a | a) <;> rfl
      right_inv := by rintro ((a | ⟨i, a⟩) | ⟨i, a⟩ | a) <;> rfl } :
      (D.fillSmoothing (stateFamily C hC B)).Circle ≃
        D.FillFree C ⊕
          ((Σ i, {S // S ∈ (C i).circleSet (B i)}) ⊕ D.HoleLoop (stateFamily C hC B))).trans
    ((Equiv.refl _).sumCongr (D.pieceLoopEquiv C B hC))

/-- A state of a filled diagram has the circles of the diagram filled with smoothings. -/
noncomputable def stateCircleEquiv (hF : (D.fill C).IsPlanar) :
    (D.fillSmoothing (stateFamily C hC B)).Circle ≃
      (stateSmoothing hF (D.joinedState C B)).Circle :=
  (D.pieceCircleEquiv C B hC).trans (D.joinedCircleEquiv C B hF).symm

theorem fill_matching (hF : (D.fill C).IsPlanar) :
    (stateSmoothing hF (D.joinedState C B)).matching =
      (D.fillSmoothing (stateFamily C hC B)).matching := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with x | o
  · exact x.elim0
  · exact congrArg inr (D.stateOtherEnd_fill C hC B o)

end Canon.ArcCode
