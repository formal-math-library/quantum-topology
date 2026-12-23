import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedPoints

/-!
# The circles of a filling of a composite arc diagram

The circles of a composite diagram filled with smoothings, and those of the outer diagram filled
with the inner fillings, are the circles in the holes, the closed arcs and the classes of marked
points of both levels that do not reach the rim.
-/

namespace Canon.ArcCode

open BarNatan Sum Relation

section loopPoint

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {D : ArcCode k l} {S : ∀ i, Smoothing (k i)}

/-- A marked point on a loop. -/
noncomputable def loopPoint (C : D.HoleLoop S) : Point k l :=
  (loopPoints_nonempty C).choose

theorem loopPoint_mem (C : D.HoleLoop S) : loopPoint C ∈ D.loopPoints S C :=
  (loopPoints_nonempty C).choose_spec

theorem eqvGen_loopPoint {C : D.HoleLoop S} {x : Point k l} (hx : x ∈ D.loopPoints S C) :
    EqvGen (Step [holePartner S, D.arc]) (loopPoint C) x :=
  mem_orbitSet.1 (loopPoints_eq_orbitSet (loopPoint_mem C) ▸ hx)

theorem not_eqvGen_loopPoint_inr (C : D.HoleLoop S) (o : Fin l) :
    ¬ EqvGen (Step [holePartner S, D.arc]) (loopPoint C) (inr o) := fun h =>
  inr_notMem_loopPoints C o (loopPoints_eq_orbitSet (loopPoint_mem C) ▸ mem_orbitSet.2 h)

theorem eq_of_eqvGen_loopPoint {C C' : D.HoleLoop S}
    (h : EqvGen (Step [holePartner S, D.arc]) (loopPoint C) (loopPoint C')) : C = C' := by
  refine loopPoints_injective ?_
  rw [loopPoints_eq_orbitSet (loopPoint_mem C), loopPoints_eq_orbitSet (loopPoint_mem C')]
  exact orbitSet_eq_iff.2 h

theorem exists_eqvGen_loopPoint {x : Point k l}
    (hx : ∀ o, ¬ EqvGen (Step [holePartner S, D.arc]) x (inr o)) :
    ∃ C : D.HoleLoop S, EqvGen (Step [holePartner S, D.arc]) (loopPoint C) x := by
  obtain ⟨C, hC⟩ := exists_loopPoints_eq (D := D) (S := S) fun o ho => hx o (mem_orbitSet.1 ho)
  exact ⟨C, eqvGen_loopPoint (hC ▸ mem_orbitSet_self)⟩

end loopPoint

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) (S : ∀ i j, Smoothing (k' i j))

/-- The classes of the points of both levels that do not reach the rim. -/
abbrev NestLoop : Type :=
  {c : Quotient (D.nestClasses E [S]) // ∀ o, Quotient.mk _ (inr (inr o)) ≠ c}

/-- The closed arcs of both levels. -/
abbrev NestFree : Type :=
  Fin D.numFreeCircles ⊕ Σ i, Fin (E i).numFreeCircles

/-- The loops of arcs alone between the two levels. -/
abbrev ArcLoop : Type :=
  {C // C ∈ D.loops fun i => (E i).arc}

/-- The circles of smoothings filled into two levels of diagrams. -/
abbrev NestCircle : Type :=
  ((Σ i, Σ j, (S i j).Circle) ⊕ D.NestFree E) ⊕ D.NestLoop E S

variable {D E}

theorem ArcLoop.spec (C : D.ArcLoop E) : (∃ z, D.glueClass (fun i => (E i).arc) z = C.1) ∧
    ∀ a, remainingIncl k a ∉ C.1 := by
  simpa [loops] using C.2

theorem ArcLoop.nonempty (C : D.ArcLoop E) : C.1.Nonempty := by
  obtain ⟨z, hz⟩ := C.spec.1
  exact ⟨z, hz ▸ (D.mem_glueClass_iff fun i => (E i).arc_arc).2 (.refl _)⟩

/-- A point on a loop of arcs. -/
noncomputable def ArcLoop.point (C : D.ArcLoop E) : NestPoint k' k l :=
  C.nonempty.choose

theorem ArcLoop.mem_iff (C : D.ArcLoop E) {z : NestPoint k' k l} :
    z ∈ C.1 ↔ D.arcPaths E C.point z := by
  obtain ⟨w, hw⟩ := C.spec.1
  have hp : C.point ∈ C.1 := C.nonempty.choose_spec
  rw [← hw, D.mem_glueClass_iff fun i => (E i).arc_arc] at hp ⊢
  exact ⟨fun h => .trans _ _ _ (.symm _ _ hp) h, fun h => .trans _ _ _ hp h⟩

theorem ArcLoop.eq_of_arcPaths {C C' : D.ArcLoop E} (h : D.arcPaths E C.point C'.point) :
    C = C' :=
  Subtype.ext (Finset.ext fun z => by
    rw [C.mem_iff, C'.mem_iff]
    exact ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩)

theorem ArcLoop.not_arcPaths_compPoint (C : D.ArcLoop E) (a : Point (compHoles k') l) :
    ¬ D.arcPaths E C.point (compPoint k' k l a) := fun h =>
  C.spec.2 ((compPointEquiv k' l).symm a) (C.mem_iff.2 h)

variable (D E)

/-- A point of both levels lies on a path of arcs from a marked point of the composite, or on a
loop of arcs. -/
theorem exists_arcPaths (z : NestPoint k' k l) :
    (∃ a, D.arcPaths E z (compPoint k' k l a)) ∨
      ∃ C : D.ArcLoop E, D.arcPaths E C.point z := by
  by_cases h : ∃ a, D.arcPaths E z (compPoint k' k l a)
  · exact .inl h
  have hC : D.glueClass (fun i => (E i).arc) z ∈ D.loops fun i => (E i).arc := by
    simp only [loops, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨z, rfl⟩, fun a ha => h ⟨compPointEquiv k' l a, by
      rw [compPoint, Equiv.symm_apply_apply]
      exact (D.mem_glueClass_iff fun i => (E i).arc_arc).1 ha⟩⟩
  exact .inr ⟨⟨_, hC⟩, (ArcLoop.mem_iff ⟨_, hC⟩).1
    ((D.mem_glueClass_iff fun i => (E i).arc_arc).2 (.refl _))⟩

variable {D E} in
/-- A loop of arcs is a class of its own. -/
theorem ArcLoop.arcPaths_of_nestClasses {Us : List (∀ i j, Smoothing (k' i j))}
    (C : D.ArcLoop E) {z : NestPoint k' k l} (h : D.nestClasses E Us C.point z) :
    D.arcPaths E C.point z :=
  (D.nestClasses_cases_comp E Us h).resolve_right fun ⟨a, _, ha, _⟩ =>
    C.not_arcPaths_compPoint a ha

/-- A point on each loop of the filled composite and on each loop of arcs. -/
noncomputable def compLoopPoint :
    (D.comp E).HoleLoop (compFamily S) ⊕ D.ArcLoop E → NestPoint k' k l :=
  Sum.elim (fun C => compPoint k' k l (loopPoint C)) ArcLoop.point

/-- A point on each loop of the inner and of the outer filling. -/
noncomputable def innerLoopPoint :
    (Σ i, (E i).HoleLoop (S i)) ⊕ D.HoleLoop (innerFill E S) → NestPoint k' k l :=
  Sum.elim (fun C => inl ⟨C.1, loopPoint C.2⟩) fun C => inr (loopPoint C)

theorem compLoopPoint_ne_rim (C : (D.comp E).HoleLoop (compFamily S) ⊕ D.ArcLoop E) (o : Fin l) :
    ¬ D.nestClasses E [S] (inr (inr o)) (D.compLoopPoint E S C) := by
  intro h
  rcases C with C | C
  · exact not_eqvGen_loopPoint_inr C o (.symm _ _
      ((D.nestClasses_compPoint_iff E [S] (a := inr o)).1 h))
  · exact C.not_arcPaths_compPoint (inr o) (C.arcPaths_of_nestClasses (.symm _ _ h))

theorem innerLoopPoint_ne_rim (C : (Σ i, (E i).HoleLoop (S i)) ⊕ D.HoleLoop (innerFill E S))
    (o : Fin l) : ¬ D.nestClasses E [S] (inr (inr o)) (D.innerLoopPoint E S C) := by
  intro h
  rcases D.nestClasses_cases_outer E S h with ⟨i, w, w', e, -⟩ | ⟨a, b, ha, hb, hab⟩
  · cases e
  rcases ha with e | ⟨i, w, o', e, -⟩
  swap; · cases e
  obtain rfl := inr.inj e
  rcases C with ⟨i, C⟩ | C
  · rcases hb with e | ⟨i', w, o', e, -, hw⟩
    · cases e
    cases inl.inj e
    exact not_eqvGen_loopPoint_inr C o' hw
  · rcases hb with e | ⟨i', w, o', e, -⟩
    · obtain rfl := inr.inj e
      exact not_eqvGen_loopPoint_inr C o (.symm _ _ hab)
    · cases e

/-- A representative of each loop gives the classes off the rim. -/
private noncomputable def loopClassEquiv {L : Type} (rep : L → NestPoint k' k l)
    (hrim : ∀ C o, ¬ D.nestClasses E [S] (inr (inr o)) (rep C))
    (hinj : ∀ C C', D.nestClasses E [S] (rep C) (rep C') → C = C')
    (hsurj : ∀ z, (∀ o, ¬ D.nestClasses E [S] (inr (inr o)) z) →
      ∃ C, D.nestClasses E [S] (rep C) z) :
    L ≃ D.NestLoop E S :=
  Equiv.ofBijective (fun C => ⟨Quotient.mk _ (rep C), fun o h => hrim C o (Quotient.exact h)⟩)
    ⟨fun C C' h => hinj C C' (Quotient.exact (congrArg Subtype.val h)), fun ⟨c, hc⟩ => by
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      obtain ⟨C, hC⟩ := hsurj z fun o h => hc o (Quotient.sound h)
      exact ⟨C, Subtype.ext (Quotient.sound hC)⟩⟩

/-- The loops of the filled composite and the loops of arcs are the classes off the rim. -/
noncomputable def compLoopEquiv :
    (D.comp E).HoleLoop (compFamily S) ⊕ D.ArcLoop E ≃ D.NestLoop E S :=
  D.loopClassEquiv E S (D.compLoopPoint E S) (D.compLoopPoint_ne_rim E S)
    (fun C C' h => by
      rcases C with C | C <;> rcases C' with C' | C'
      · exact congrArg inl (eq_of_eqvGen_loopPoint ((D.nestClasses_compPoint_iff E [S]).1 h))
      · exact absurd (C'.arcPaths_of_nestClasses (.symm _ _ h)) (C'.not_arcPaths_compPoint _)
      · exact absurd (C.arcPaths_of_nestClasses h) (C.not_arcPaths_compPoint _)
      · exact congrArg inr (ArcLoop.eq_of_arcPaths (C.arcPaths_of_nestClasses h)))
    fun z hz => by
      rcases D.exists_arcPaths E z with ⟨a, ha⟩ | ⟨C, hC⟩
      · have ha' := D.nestClasses_of_arcPaths E [S] ha
        obtain ⟨C, hC⟩ := exists_eqvGen_loopPoint (D := D.comp E) (S := compFamily S) (x := a)
          fun o ho => hz o (.symm _ _ (.trans _ _ _ ha' (D.nestClasses_compPoint E [S] ho)))
        exact ⟨inl C, .trans _ _ _ (D.nestClasses_compPoint E [S] hC) (.symm _ _ ha')⟩
      · exact ⟨inr C, D.nestClasses_of_arcPaths E [S] hC⟩

/-- The loops of the inner and of the outer filling are the classes off the rim. -/
noncomputable def innerLoopEquiv :
    (Σ i, (E i).HoleLoop (S i)) ⊕ D.HoleLoop (innerFill E S) ≃ D.NestLoop E S :=
  D.loopClassEquiv E S (D.innerLoopPoint E S) (D.innerLoopPoint_ne_rim E S)
    (fun C C' h => by
      have hout : ∀ {i} {C : (E i).HoleLoop (S i)} {a : Point k l},
          ¬ LeadsTo E S (inl ⟨i, loopPoint C⟩ : NestPoint k' k l) a := by
        rintro i C a (e | ⟨i', w, o, e, -, hw⟩)
        · cases e
        cases inl.inj e
        exact not_eqvGen_loopPoint_inr C o hw
      rcases D.nestClasses_cases_outer E S h with ⟨i, w, w', e, e', hw⟩ | ⟨a, b, ha, hb, hab⟩
      · rcases C with ⟨i₁, C⟩ | C
        swap; · cases e
        rcases C' with ⟨i₂, C'⟩ | C'
        swap; · cases e'
        cases inl.inj e
        cases inl.inj e'
        exact congrArg inl (congrArg (Sigma.mk _) (eq_of_eqvGen_loopPoint hw))
      · rcases C with ⟨i₁, C⟩ | C
        · exact absurd ha hout
        rcases C' with ⟨i₂, C'⟩ | C'
        · exact absurd hb hout
        rcases ha with e | ⟨i, w, o, e, -⟩
        swap; · cases e
        rcases hb with e' | ⟨i, w, o, e', -⟩
        swap; · cases e'
        obtain rfl := inr.inj e
        obtain rfl := inr.inj e'
        rw [eq_of_eqvGen_loopPoint hab])
    fun z hz => by
      have houter : ∀ a, D.nestClasses E [S] z (inr a) →
          ∃ C, D.nestClasses E [S] (D.innerLoopPoint E S C) z := by
        intro a ha
        obtain ⟨C, hC⟩ := exists_eqvGen_loopPoint (D := D) (S := innerFill E S) (x := a)
          fun o ho => hz o (.symm _ _ (.trans _ _ _ ha (D.nestClasses_inr E S ho)))
        exact ⟨inr C, .trans _ _ _ (D.nestClasses_inr E S hC) (.symm _ _ ha)⟩
      rcases z with ⟨i, w⟩ | x
      · by_cases h : ∃ o, EqvGen (Step [holePartner (S i), (E i).arc]) w (inr o)
        · obtain ⟨o, ho⟩ := h
          exact houter (inl ⟨i, o⟩)
            (D.nestClasses_of_leadsTo E S (.inr ⟨i, w, o, rfl, rfl, ho⟩))
        · obtain ⟨C, hC⟩ := exists_eqvGen_loopPoint (D := E i) (S := S i) (x := w)
            fun o ho => h ⟨o, ho⟩
          exact ⟨inl ⟨i, C⟩, D.nestClasses_inl E S hC⟩
      · exact houter x (.refl _)

/-- The closed arcs of a composite are those of both levels and the loops of arcs. -/
noncomputable def compFreeEquiv :
    Fin (D.comp E).numFreeCircles ≃ D.NestFree E ⊕ D.ArcLoop E :=
  finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr
    finSigmaFinEquiv.symm)).sumCongr (D.loops fun i => (E i).arc).equivFin.symm)

/-- The circles in the holes of a composite, by level. -/
def compHoleEquiv : (Σ p, (compFamily S p).Circle) ≃ Σ i, Σ j, (S i j).Circle :=
  (Equiv.sigmaCongrLeft (β := fun q : Σ i, Fin (d' i) => (S q.1 q.2).Circle)
    finSigmaFinEquiv.symm).trans (Equiv.sigmaAssoc fun i j => (S i j).Circle)

/-- The circles of a filled composite. -/
noncomputable def compCircleEquiv :
    ((D.comp E).fillSmoothing (compFamily S)).Circle ≃ D.NestCircle E S :=
  ((compHoleEquiv S).sumCongr ((Equiv.refl _).sumCongr (D.compFreeEquiv E))).trans
    (({ toFun := Sum.elim (inl ∘ inl)
          (Sum.elim (inr ∘ inl) (Sum.elim (inl ∘ inr) (inr ∘ inr)))
        invFun := Sum.elim (Sum.elim inl (inr ∘ inr ∘ inl))
          (Sum.elim (inr ∘ inl) (inr ∘ inr ∘ inr))
        left_inv := by rintro (a | a | a | a) <;> rfl
        right_inv := by rintro ((a | a) | a | a) <;> rfl } :
      (Σ i, Σ j, (S i j).Circle) ⊕
          ((D.comp E).HoleLoop (compFamily S) ⊕ (D.NestFree E ⊕ D.ArcLoop E)) ≃
        ((Σ i, Σ j, (S i j).Circle) ⊕ D.NestFree E) ⊕
          ((D.comp E).HoleLoop (compFamily S) ⊕ D.ArcLoop E)).trans
      ((Equiv.refl _).sumCongr (D.compLoopEquiv E S)))

/-- The circles of the outer diagram filled with the inner fillings. -/
noncomputable def innerCircleEquiv :
    (D.fillSmoothing (innerFill E S)).Circle ≃ D.NestCircle E S :=
  ({  toFun := Sum.elim
        (fun c => Sum.elim (fun a => inl (inl ⟨c.1, a⟩))
          (Sum.elim (fun C => inr (inl ⟨c.1, C⟩)) fun a => inl (inr (inr ⟨c.1, a⟩))) c.2)
        (Sum.elim (inr ∘ inr) (inl ∘ inr ∘ inl))
      invFun := Sum.elim
        (Sum.elim (fun a => inl ⟨a.1, inl a.2⟩)
          (Sum.elim (inr ∘ inr) fun a => inl ⟨a.1, inr (inr a.2)⟩))
        (Sum.elim (fun C => inl ⟨C.1, inr (inl C.2)⟩) (inr ∘ inl))
      left_inv := by rintro (⟨i, a | a | a⟩ | a | a) <;> rfl
      right_inv := by rintro ((⟨i, a⟩ | a | ⟨i, a⟩) | ⟨i, a⟩ | a) <;> rfl } :
      (D.fillSmoothing (innerFill E S)).Circle ≃
        ((Σ i, Σ j, (S i j).Circle) ⊕ D.NestFree E) ⊕
          ((Σ i, (E i).HoleLoop (S i)) ⊕ D.HoleLoop (innerFill E S))).trans
    ((Equiv.refl _).sumCongr (D.innerLoopEquiv E S))

/-- A filled composite has the circles of the outer diagram filled with the inner fillings. -/
noncomputable def nestEquiv : ((D.comp E).fillSmoothing (compFamily S)).Circle ≃
    (D.fillSmoothing (innerFill E S)).Circle :=
  (D.compCircleEquiv E S).trans (D.innerCircleEquiv E S).symm

theorem nest_matching :
    (D.fillSmoothing (innerFill E S)).matching =
      ((D.comp E).fillSmoothing (compFamily S)).matching := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with x | o
  · exact x.elim0
  · exact congrArg inr (D.rimEnd_comp E S o).symm

end Canon.ArcCode
