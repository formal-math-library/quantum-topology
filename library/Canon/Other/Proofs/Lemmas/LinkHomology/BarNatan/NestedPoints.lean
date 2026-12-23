import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLoops
import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction

/-!
# Paths through two levels of arc diagrams and the smoothings in them

The marked points of a diagram and of the diagrams in its holes, joined by all arcs and by those
of smoothings in the innermost holes, have the same classes as the composite diagram filled with
the smoothings, and as the outer diagram filled with the inner fillings.
-/

namespace Canon.ArcCode

open BarNatan Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The marked points of a diagram and of diagrams in its holes. -/
abbrev NestPoint (k' : ∀ i, Fin (d' i) → ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  GluePlace k l fun i => Σ j, Fin (k' i j)

/-- Follow the arcs of smoothings in the innermost holes. -/
def nestPartner (S : ∀ i j, Smoothing (k' i j)) : Equiv.Perm (NestPoint k' k l) :=
  (Equiv.sigmaCongrRight fun i => holePartner (S i)).sumCongr (Equiv.refl _)

/-- The smoothings of the innermost holes, at the holes of the composite. -/
abbrev compFamily (S : ∀ i j, Smoothing (k' i j)) (p : Fin (∑ i, d' i)) :
    Smoothing (compHoles k' p) :=
  S (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- A marked point of the composite, as a point of the two levels. -/
def compPoint (k' : ∀ i, Fin (d' i) → ℕ) (k : Fin d → ℕ) (l : ℕ)
    (x : Point (compHoles k') l) : NestPoint k' k l :=
  remainingIncl k ((compPointEquiv k' l).symm x)

theorem compPoint_holePartner (S : ∀ i j, Smoothing (k' i j)) (x : Point (compHoles k') l) :
    compPoint k' k l (holePartner (compFamily S) x) = nestPartner S (compPoint k' k l x) := by
  rcases x with ⟨p, r⟩ | o <;> rfl

variable (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
  (Us : List (∀ i j, Smoothing (k' i j)))

/-- The relation of lying on one path of the arcs of both levels. -/
abbrev arcPaths : Setoid (NestPoint k' k l) :=
  D.glueSetoid fun i => (E i).arc

/-- One step along an arc, across a hole boundary or along one of the smoothings. -/
def NestStep (a b : NestPoint k' k l) : Prop :=
  (D.glueArc (fun i => (E i).arc) a = b ∨ glueSwap a = b) ∨ ∃ U ∈ Us, nestPartner U a = b

/-- The classes of the points of both levels. -/
abbrev nestClasses : Setoid (NestPoint k' k l) :=
  EqvGen.setoid (D.NestStep E Us)

theorem nestClasses_of_arcPaths {a b : NestPoint k' k l} (h : D.arcPaths E a b) :
    D.nestClasses E Us a b :=
  h.mono fun _ _ h => .inl h

/-- The permutations whose orbits are the classes of the composite. -/
def compSteps : List (Equiv.Perm (Point (compHoles k') l)) :=
  (Us.map fun U => holePartner (compFamily U)) ++ [(D.comp E).arc]

theorem compPoint_compArc (x : Point (compHoles k') l) :
    D.arcPaths E (compPoint k' k l x) (compPoint k' k l ((D.comp E).arc x)) := by
  obtain ⟨w, rfl⟩ := (compPointEquiv k' l).surjective x
  show D.arcPaths E (compPoint k' k l _) (compPoint k' k l (D.compArc E _))
  rw [D.compArc_apply, compPoint, compPoint, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (D.mem_glueClass_iff fun i => (E i).arc_arc).1
    (D.pathJoins_pathPartner (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) w).2

/-- One path of arcs has two ends. -/
theorem eq_or_eq_arc_of_arcPaths {a b : Point (compHoles k') l}
    (h : D.arcPaths E (compPoint k' k l a) (compPoint k' k l b)) :
    b = a ∨ b = (D.comp E).arc a := by
  refine (em (b = a)).imp_right fun hne => ?_
  obtain ⟨w, rfl⟩ := (compPointEquiv k' l).surjective a
  obtain ⟨v, rfl⟩ := (compPointEquiv k' l).surjective b
  rw [compPoint, compPoint, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  show _ = D.compArc E _
  rw [D.compArc_apply, (D.pathPartner_eq_iff _ _).2
    ⟨fun e => hne (congrArg _ e.symm), (D.mem_glueClass_iff fun i => (E i).arc_arc).2 h⟩]

theorem compSteps_arc_mem : (D.comp E).arc ∈ D.compSteps E Us := by
  simp [compSteps]

theorem compSteps_partner_mem {U : ∀ i j, Smoothing (k' i j)} (hU : U ∈ Us) :
    holePartner (compFamily U) ∈ D.compSteps E Us :=
  List.mem_append_left _ (List.mem_map_of_mem hU)

theorem compSteps_singleton (S : ∀ i j, Smoothing (k' i j)) :
    D.compSteps E [S] = [holePartner (compFamily S), (D.comp E).arc] :=
  rfl

theorem nestClasses_compPoint {a b : Point (compHoles k') l}
    (h : EqvGen (Step (D.compSteps E Us)) a b) :
    D.nestClasses E Us (compPoint k' k l a) (compPoint k' k l b) := by
  induction h with
  | rel a b h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [compSteps, List.mem_append, List.mem_map, List.mem_singleton] at hσ
    rcases hσ with ⟨U, hU, rfl⟩ | rfl
    · exact .rel _ _ (.inr ⟨U, hU, (compPoint_holePartner U a).symm⟩)
    · exact D.nestClasses_of_arcPaths E Us (D.compPoint_compArc E a)
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A class of the two levels is a path or loop of arcs, or a class of the composite. -/
theorem nestClasses_cases_comp {z z' : NestPoint k' k l} (h : D.nestClasses E Us z z') :
    D.arcPaths E z z' ∨ ∃ a b, D.arcPaths E z (compPoint k' k l a) ∧
      D.arcPaths E z' (compPoint k' k l b) ∧ EqvGen (Step (D.compSteps E Us)) a b := by
  induction h with
  | rel z z' h =>
    rcases h with h | ⟨U, hU, rfl⟩
    · exact .inl (.rel _ _ h)
    rcases z with ⟨i, ⟨j, r⟩ | o⟩ | x
    · obtain ⟨p, hp⟩ : ∃ p, finSigmaFinEquiv.symm p = ⟨i, j⟩ :=
        ⟨_, finSigmaFinEquiv.symm_apply_apply _⟩
      have key : ∀ q : Σ i, Fin (d' i), finSigmaFinEquiv.symm p = q → ∀ r : Fin (k' q.1 q.2),
          ∃ a, compPoint k' k l a = inl ⟨q.1, inl ⟨q.2, r⟩⟩ := by
        rintro _ rfl r
        exact ⟨inl ⟨p, r⟩, rfl⟩
      obtain ⟨a, ha⟩ := key _ hp r
      refine .inr ⟨a, holePartner (compFamily U) a, ?_, ?_,
        .rel _ _ ⟨_, D.compSteps_partner_mem E Us hU, rfl⟩⟩
      · rw [ha]
      · rw [compPoint_holePartner, ha]
    · exact .inl (.refl _)
    · exact .inl (.refl _)
  | refl z => exact .inl (.refl _)
  | symm z z' _ ih =>
    rcases ih with h | ⟨a, b, ha, hb, hab⟩
    · exact .inl (.symm _ _ h)
    · exact .inr ⟨b, a, hb, ha, .symm _ _ hab⟩
  | trans z z' z'' _ _ ih ih' =>
    rcases ih with h | ⟨a, b, ha, hb, hab⟩
    · rcases ih' with h' | ⟨a', b', ha', hb', hab'⟩
      · exact .inl (.trans _ _ _ h h')
      · exact .inr ⟨a', b', .trans _ _ _ h ha', hb', hab'⟩
    · rcases ih' with h' | ⟨a', b', ha', hb', hab'⟩
      · exact .inr ⟨a, b, ha, .trans _ _ _ (.symm _ _ h') hb, hab⟩
      · refine .inr ⟨a, b', ha, hb', .trans _ _ _ hab (.trans _ _ _ ?_ hab')⟩
        rcases D.eq_or_eq_arc_of_arcPaths E (.trans _ _ _ (.symm _ _ hb) ha') with e | e
        · exact e ▸ .refl _
        · exact e ▸ .rel _ _ ⟨_, D.compSteps_arc_mem E Us, rfl⟩

/-- Two points of the composite share a class exactly when they do there. -/
theorem nestClasses_compPoint_iff {a b : Point (compHoles k') l} :
    D.nestClasses E Us (compPoint k' k l a) (compPoint k' k l b) ↔
      EqvGen (Step (D.compSteps E Us)) a b := by
  refine ⟨fun h => ?_, D.nestClasses_compPoint E Us⟩
  have hend : ∀ {x y}, D.arcPaths E (compPoint k' k l x) (compPoint k' k l y) →
      EqvGen (Step (D.compSteps E Us)) x y := fun {x y} h => by
    rcases D.eq_or_eq_arc_of_arcPaths E h with e | e
    · exact e ▸ .refl _
    · exact e ▸ .rel _ _ ⟨_, D.compSteps_arc_mem E Us, rfl⟩
  rcases D.nestClasses_cases_comp E Us h with h | ⟨a', b', ha, hb, hab⟩
  · exact hend h
  · exact .trans _ _ _ (hend ha) (.trans _ _ _ hab (.symm _ _ (hend hb)))

variable (S : ∀ i j, Smoothing (k' i j))

/-- The smoothings that fill the holes of the outer diagram. -/
abbrev innerFill (i : Fin d) : Smoothing (k i) :=
  (E i).fillSmoothing (S i)

/-- A point lies on an inner path to a point of the outer diagram, or is that point. -/
def LeadsTo (z : NestPoint k' k l) (a : Point k l) : Prop :=
  z = inr a ∨ ∃ i w o, z = inl ⟨i, w⟩ ∧ a = inl ⟨i, o⟩ ∧
    EqvGen (Step [holePartner (S i), (E i).arc]) w (inr o)

theorem nestClasses_inl {i : Fin d} {w w' : Point (k' i) (k i)}
    (h : EqvGen (Step [holePartner (S i), (E i).arc]) w w') :
    D.nestClasses E [S] (inl ⟨i, w⟩) (inl ⟨i, w'⟩) := by
  induction h with
  | rel a b h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact .rel _ _ (.inr ⟨S, List.mem_singleton_self _, rfl⟩)
    · exact .rel _ _ (.inl (.inl rfl))
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem nestClasses_inr {a b : Point k l}
    (h : EqvGen (Step [holePartner (innerFill E S), D.arc]) a b) :
    D.nestClasses E [S] (inr a) (inr b) := by
  induction h with
  | rel a b h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases a with ⟨i, o⟩ | o
      · exact .trans _ (inl ⟨i, inr o⟩) _ (.rel _ _ (.inl (.inr rfl)))
          (.trans _ (inl ⟨i, inr ((E i).rimEnd (S i) o)⟩) _
            (D.nestClasses_inl E S (((E i).eqvGen_inr_iff (S i)).2 (.inr rfl)))
            (.rel _ _ (.inl (.inr rfl))))
      · exact .refl _
    · exact .rel _ _ (.inl (.inl rfl))
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem nestClasses_of_leadsTo {z : NestPoint k' k l} {a : Point k l}
    (h : LeadsTo E S z a) : D.nestClasses E [S] z (inr a) := by
  rcases h with rfl | ⟨i, w, o, rfl, rfl, h⟩
  · exact .refl _
  · exact .trans _ _ _ (D.nestClasses_inl E S h) (.rel _ _ (.inl (.inr rfl)))

theorem leadsTo_unique {z : NestPoint k' k l} {a b : Point k l} (ha : LeadsTo E S z a)
    (hb : LeadsTo E S z b) : EqvGen (Step [holePartner (innerFill E S), D.arc]) a b := by
  rcases ha with rfl | ⟨i, w, o, rfl, rfl, ha⟩
  · rcases hb with e | ⟨i, w, o, e, -, -⟩
    · exact inr.inj e ▸ .refl _
    · cases e
  · rcases hb with e | ⟨i', w', o', e, rfl, hb⟩
    · cases e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj (inl.inj e)
    obtain rfl := eq_of_heq e
    rcases ((E i).eqvGen_inr_iff (S i)).1 (.trans _ _ _ (.symm _ _ ha) hb) with rfl | rfl
    · exact .refl _
    · exact .rel _ _ ⟨holePartner (innerFill E S), List.mem_cons_self, rfl⟩

/-- A class of the two levels is an inner class or a class of the outer diagram. -/
theorem nestClasses_cases_outer {z z' : NestPoint k' k l} (h : D.nestClasses E [S] z z') :
    (∃ i w w', z = inl ⟨i, w⟩ ∧ z' = inl ⟨i, w'⟩ ∧
      EqvGen (Step [holePartner (S i), (E i).arc]) w w') ∨
    ∃ a b, LeadsTo E S z a ∧ LeadsTo E S z' b ∧
      EqvGen (Step [holePartner (innerFill E S), D.arc]) a b := by
  have hrefl : ∀ z : NestPoint k' k l, (∃ i w w', z = inl ⟨i, w⟩ ∧ z = inl ⟨i, w'⟩ ∧
      EqvGen (Step [holePartner (S i), (E i).arc]) w w') ∨
      ∃ a b, LeadsTo E S z a ∧ LeadsTo E S z b ∧
        EqvGen (Step [holePartner (innerFill E S), D.arc]) a b := by
    rintro (⟨i, w⟩ | x)
    · exact .inl ⟨i, w, w, rfl, rfl, .refl _⟩
    · exact .inr ⟨x, x, .inl rfl, .inl rfl, .refl _⟩
  induction h with
  | rel z z' h =>
    rcases h with (rfl | rfl) | ⟨U, hU, rfl⟩
    · rcases z with ⟨i, w⟩ | x
      · exact .inl ⟨i, w, (E i).arc w, rfl, rfl, .rel _ _ ⟨_, by simp, rfl⟩⟩
      · exact .inr ⟨x, D.arc x, .inl rfl, .inl rfl, .rel _ _ ⟨_, by simp, rfl⟩⟩
    · rcases z with ⟨i, w | o⟩ | ⟨i, o⟩ | o
      · exact hrefl _
      · exact .inr ⟨_, _, .inr ⟨i, inr o, o, rfl, rfl, .refl _⟩, .inl rfl, .refl _⟩
      · exact .inr ⟨_, _, .inl rfl, .inr ⟨i, inr o, o, rfl, rfl, .refl _⟩, .refl _⟩
      · exact hrefl _
    · obtain rfl := List.mem_singleton.1 hU
      rcases z with ⟨i, w⟩ | x
      · exact .inl ⟨i, w, _, rfl, rfl, .rel _ _ ⟨_, List.mem_cons_self, rfl⟩⟩
      · exact hrefl _
  | refl z => exact hrefl z
  | symm z z' _ ih =>
    rcases ih with ⟨i, w, w', rfl, rfl, h⟩ | ⟨a, b, ha, hb, hab⟩
    · exact .inl ⟨i, w', w, rfl, rfl, .symm _ _ h⟩
    · exact .inr ⟨b, a, hb, ha, .symm _ _ hab⟩
  | trans z z' z'' _ _ ih ih' =>
    have hlift : ∀ {i w w' a}, EqvGen (Step [holePartner (S i), (E i).arc]) w w' →
        LeadsTo E S (inl ⟨i, w'⟩ : NestPoint k' k l) a → LeadsTo E S (inl ⟨i, w⟩) a := by
      rintro i w w' a h (e | ⟨i', w'', o, e, rfl, h'⟩)
      · cases e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (inl.inj e)
      obtain rfl := eq_of_heq e
      exact .inr ⟨i, w, o, rfl, rfl, .trans _ _ _ h h'⟩
    rcases ih with ⟨i, w, w', rfl, rfl, h⟩ | ⟨a, b, ha, hb, hab⟩
    · rcases ih' with ⟨i', v, v', e, rfl, h'⟩ | ⟨a', b', ha', hb', hab'⟩
      · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inl.inj e)
        obtain rfl := eq_of_heq e
        exact .inl ⟨i, w, v', rfl, rfl, .trans _ _ _ h h'⟩
      · exact .inr ⟨a', b', hlift h ha', hb', hab'⟩
    · rcases ih' with ⟨i', v, v', rfl, rfl, h'⟩ | ⟨a', b', ha', hb', hab'⟩
      · exact .inr ⟨a, b, ha, hlift (.symm _ _ h') hb, hab⟩
      · exact .inr ⟨a, b', ha, hb',
          .trans _ _ _ hab (.trans _ _ _ (D.leadsTo_unique E S hb ha') hab')⟩

/-- The composite, filled, and the diagram filled with inner fillings join the same ends. -/
theorem rimEnd_comp (o : Fin l) :
    (D.comp E).rimEnd (compFamily S) o = D.rimEnd (innerFill E S) o := by
  have h : D.nestClasses E [S] (inr (inr o)) (inr (inr ((D.comp E).rimEnd (compFamily S) o))) :=
    D.nestClasses_compPoint E [S] (a := inr o) (b := inr _) (by
      rw [compSteps_singleton]
      exact ((D.comp E).eqvGen_inr_iff _).2 (.inr rfl))
  rcases D.nestClasses_cases_outer E S h with ⟨i, w, w', e, -⟩ | ⟨a, b, ha, hb, hab⟩
  · cases e
  rcases ha with ha | ⟨i, w, o', e, -⟩
  swap; · cases e
  rcases hb with hb | ⟨i, w, o', e, -⟩
  swap; · cases e
  rw [← inr.inj ha, ← inr.inj hb, D.eqvGen_inr_iff] at hab
  exact hab.resolve_left ((D.comp E).rimEnd_ne _ o)

end Canon.ArcCode
