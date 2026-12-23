import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Component
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledRenaming
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFunctor

/-!
# Filling and renaming circles

Renamings of the circles in the holes of an arc diagram, filled in, carry components along, and so
does the renaming that identifies the two fillings of a composite diagram.

## Main results

* `Canon.ArcCode.fillComponent_relabel`, `Canon.ArcCode.cobFunctor_map_relabel`;
* `Canon.ArcCode.fillComponent_nest`.
-/

noncomputable section

namespace Canon.ArcCode

open BarNatan BarNatan.Smoothing CategoryTheory Sum Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

section Relabel

variable {S T : ∀ i, Smoothing (k i)} (θ : ∀ i, (S i).Circle ≃ (T i).Circle)
  (hm : ∀ i, (T i).matching = (S i).matching)

include hm in
theorem holePartner_congr :
    (holePartner T : Equiv.Perm (Point k l)) = holePartner S :=
  Equiv.ext fun x => by
    rcases x with ⟨i, x⟩ | x
    · show inl (⟨i, (T i).arc x⟩ : Σ i, Fin (k i)) = inl ⟨i, (S i).arc x⟩
      rw [Cobordism.arc_eq_of_matching (hm i)]
    · rfl

theorem circleEquiv_loop (L : D.HoleLoop S) :
    D.circleEquiv θ hm (inr (inl L)) = inr (inl (D.holeLoopEquiv hm L)) := by
  simp only [circleEquiv, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]

theorem mem_loopPoints_holeLoopEquiv (L : D.HoleLoop S) (a : Point k l) :
    a ∈ D.loopPoints T (D.holeLoopEquiv hm L) ↔ a ∈ D.loopPoints S L := by
  simp only [loopPoints, Finset.mem_filter, Finset.mem_univ, true_and, D.holeLoopEquiv_val hm]

theorem map_circleEquiv_end (o : Fin l) :
    Component.map (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)
      (endComponent o : (D.fillSmoothing S).Component) = endComponent o :=
  rfl

theorem map_circleEquiv_loop (L : D.HoleLoop S) :
    Component.map (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)
      (circleComponent (S := D.fillSmoothing S) (inr (inl L))) =
      circleComponent (S := D.fillSmoothing T) (inr (inl (D.holeLoopEquiv hm L))) :=
  congrArg (circleComponent (S := D.fillSmoothing T)) (D.circleEquiv_loop θ hm L)

/-- A filled renaming carries the component through a marked point to that through it. -/
theorem pointComponent_relabel (a : Point k l) :
    Component.map (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)
      (D.pointComponent S a) = D.pointComponent T a := by
  by_cases ha : ∃ o, EqvGen (Step [holePartner S, D.arc]) a (inr o)
  · obtain ⟨o, ho⟩ := ha
    have ho' : EqvGen (Step [holePartner T, D.arc]) a (inr o) := by
      rw [holePartner_congr hm]
      exact ho
    rw [D.pointComponent_of_rim S ho, D.pointComponent_of_rim T ho', map_circleEquiv_end]
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
    rw [D.pointComponent_of_loop S hL, map_circleEquiv_loop]
    refine (D.pointComponent_of_loop T (eqvGen_loopPoint ?_)).symm
    rw [D.mem_loopPoints_holeLoopEquiv hm, loopPoints_eq_orbitSet (loopPoint_mem L)]
    exact mem_orbitSet.2 hL

/-- A filled renaming carries components in the holes along. -/
theorem holeComponent_relabel (i : Fin d) (c : (S i).Component) :
    Component.map (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)
      (D.holeComponent S i c) = D.holeComponent T i (Component.map (θ i) (hm i) c) := by
  induction c using Quot.ind with
  | mk x =>
    rcases x with c | o
    · rfl
    · exact D.pointComponent_relabel θ hm _

/-- A filled renaming carries the component through each point to that through the same point. -/
theorem fillComponent_relabel {Q Q' : Fin d → Type} (τ : ∀ i, Q i → (S i).Component)
    (τ' : ∀ i, Q' i → (T i).Component) (π : ∀ i, Q' i → Q i)
    (h : ∀ i q, Component.map (θ i) (hm i) (τ i (π i q)) = τ' i q) (s : D.FillSpot Q') :
    Component.map (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)
      (D.fillComponent S τ
        (Sum.map (Sum.map (fun p : Σ i, Q' i => (⟨p.1, π p.1 p.2⟩ : Σ i, Q i)) id) id s)) =
      D.fillComponent T τ' s := by
  rcases s with (⟨i, q⟩ | a) | c
  · exact (D.holeComponent_relabel θ hm i _).trans (congrArg (D.holeComponent T i) (h i q))
  · exact D.pointComponent_relabel θ hm a
  · rfl

/-- An arc diagram applied to renaming isomorphisms. -/
theorem cobFunctor_map_relabel (R : Type*) [CommRing R] :
    (D.cobFunctor R).map (fun i => (UndottedCob.relabelIso (θ i) (hm i)).hom :
        (fun i => (⟨S i⟩ : UndottedCob R (k i))) ⟶ fun i => ⟨T i⟩) =
      (UndottedCob.relabelIso (D.circleEquiv θ hm) (D.fillSmoothing_matching_eq hm)).hom := by
  refine (D.cobFunctor_map_ofCobordism (X := fun i => (⟨S i⟩ : UndottedCob R (k i)))
    (Y := fun i => ⟨T i⟩) (fun i => Cobordism.relabel (θ i) (hm i))
    fun i => UndottedCob.isUndotted_relabel _ _).trans ?_
  exact Subtype.ext (congrArg (localClass _) (D.fillCobordism_relabel θ hm))

end Relabel

section Nest

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} (E : ∀ i, ArcCode (k' i) (k i))
  (S : ∀ i j, Smoothing (k' i j)) {Q : ∀ i, Fin (d' i) → Type}

/-- A point of both levels among the points of the diagram with the inner diagrams. -/
def nestPointSpot : NestPoint k' k l → D.FillSpot fun i => (E i).FillSpot (Q i) :=
  Sum.elim (fun z => inl (inl ⟨z.1, inl (inr z.2)⟩)) fun a => inl (inr a)

/-- A point of the composite among the points of the diagram with the inner diagrams. -/
def nestSpot :
    (D.comp E).FillSpot (fun p => Q (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) →
      D.FillSpot fun i => (E i).FillSpot (Q i) :=
  Sum.elim
    (Sum.elim
      (fun x => inl (inl ⟨(finSigmaFinEquiv.symm x.1).1,
        inl (inl ⟨(finSigmaFinEquiv.symm x.1).2, x.2⟩)⟩))
      fun a => D.nestPointSpot E (compPoint k' k l a))
    fun f => Sum.elim (Sum.elim inr fun p => inl (inl ⟨p.1, inr p.2⟩))
      (fun A => D.nestPointSpot E A.point) (D.compFreeEquiv E f)

variable (τ : ∀ i j, Q i j → (S i j).Component)

/-- The component through a point of two levels of diagrams filled with smoothings. -/
abbrev innerComponent : (D.FillSpot fun i => (E i).FillSpot (Q i)) →
    (D.fillSmoothing (innerFill E S)).Component :=
  D.fillComponent (innerFill E S) fun i => (E i).fillComponent (S i) (τ i)

theorem readsClass_pointComponent_comp (a : Point (compHoles k') l) :
    ReadsClass (rim := fun o => (inr (inr o) : NestPoint k' k l)) (D.compCircleEquiv E S)
      (compPoint k' k l a) ((D.comp E).pointComponent (compFamily S) a) := by
  by_cases ha : ∃ o, EqvGen (Step [holePartner (compFamily S), (D.comp E).arc]) a (inr o)
  · obtain ⟨o, ho⟩ := ha
    exact .inl ⟨o, D.nestClasses_compPoint E [S] (b := inr o) ho,
      (D.comp E).pointComponent_of_rim _ ho⟩
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
    exact .inr ⟨inr (inl L), D.compLoopEquiv E S (inl L),
      (D.comp E).pointComponent_of_loop _ hL, rfl,
      Quotient.sound (D.nestClasses_compPoint E [S] hL)⟩

theorem readsClass_innerComponent (z : NestPoint k' k l) :
    ReadsClass (rim := fun o => (inr (inr o) : NestPoint k' k l)) (D.innerCircleEquiv E S) z
      (D.innerComponent E S τ (D.nestPointSpot E z)) := by
  have point : ∀ a, ReadsClass (rim := fun o => (inr (inr o) : NestPoint k' k l))
      (D.innerCircleEquiv E S) (inr a) (D.pointComponent (innerFill E S) a) := fun a => by
    by_cases ha : ∃ o, EqvGen (Step [holePartner (innerFill E S), D.arc]) a (inr o)
    · obtain ⟨o, ho⟩ := ha
      exact .inl ⟨o, D.nestClasses_inr E S ho, D.pointComponent_of_rim _ ho⟩
    · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
      exact .inr ⟨inr (inl L), D.innerLoopEquiv E S (inr L), D.pointComponent_of_loop _ hL,
        rfl, Quotient.sound (D.nestClasses_inr E S hL)⟩
  rcases z with ⟨i, x⟩ | a
  swap
  · exact point a
  show ReadsClass _ _ (D.holeComponent (innerFill E S) i ((E i).pointComponent (S i) x))
  by_cases hx : ∃ o, EqvGen (Step [holePartner (S i), (E i).arc]) x (inr o)
  · obtain ⟨o, ho⟩ := hx
    rw [(E i).pointComponent_of_rim (S i) ho]
    exact (point (inl ⟨i, o⟩)).of_rel
      (.symm _ _ (D.nestClasses_of_leadsTo E S (.inr ⟨i, x, o, rfl, rfl, ho⟩)))
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 hx)
    rw [(E i).pointComponent_of_loop (S i) hL]
    exact .inr ⟨inl ⟨i, inr (inl L)⟩, D.innerLoopEquiv E S (inl ⟨i, L⟩), rfl, rfl,
      Quotient.sound (D.nestClasses_inl E S hL)⟩

/-- The renaming between the two fillings of a composite carries the component through each point
to that through the same point. -/
theorem fillComponent_nest
    (s : (D.comp E).FillSpot fun p =>
      Q (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    Component.map (D.nestEquiv E S) (D.nest_matching E S)
        ((D.comp E).fillComponent (compFamily S)
          (fun p => τ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) s) =
      D.innerComponent E S τ (D.nestSpot E s) := by
  have hrim : ∀ o o', D.nestClasses E [S] (inr (inr o)) (inr (inr o')) →
      o' = o ∨ o' = ((D.comp E).fillSmoothing (compFamily S)).arc o := by
    intro o o' h
    have h' := (D.nestClasses_compPoint_iff E [S] (a := inr o) (b := inr o')).1 h
    exact ((D.comp E).eqvGen_inr_iff _).1 h'
  rcases s with (⟨p, q⟩ | a) | f
  · show Component.map _ _ ((D.comp E).holeComponent (compFamily S) p (τ _ _ q)) =
      D.holeComponent (innerFill E S) _ ((E _).holeComponent (S _) _ (τ _ _ q))
    generalize τ _ _ q = c
    induction c using Quot.ind with
    | mk x =>
      rcases x with c | o
      · refine congrArg circleComponent ?_
        apply (D.innerCircleEquiv E S).injective
        simp only [nestEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      · exact (D.readsClass_pointComponent_comp E S (inl ⟨p, o⟩)).map_eq
          (D.readsClass_innerComponent E S τ (compPoint k' k l (inl ⟨p, o⟩)))
          (D.nest_matching E S) hrim
  · exact (D.readsClass_pointComponent_comp E S a).map_eq
      (D.readsClass_innerComponent E S τ _) (D.nest_matching E S) hrim
  have hf : ∀ q, D.compFreeEquiv E f = q →
      D.compCircleEquiv E S (inr (inr f)) =
        Sum.elim (inl ∘ inr) (fun A => inr (D.compLoopEquiv E S (inr A))) q := by
    intro q hq
    show Sum.map id (D.compLoopEquiv E S) _ = _
    simp only [Sum.elim_inr, Sum.map_inr, Equiv.sumCongr_apply, Equiv.coe_fn_mk, hq]
    rcases q with q | q <;> rfl
  show Component.map _ _ (circleComponent (S := (D.comp E).fillSmoothing (compFamily S))
    (inr (inr f))) = D.innerComponent E S τ
    (Sum.elim (Sum.elim inr fun p => inl (inl ⟨p.1, inr p.2⟩))
      (fun A => D.nestPointSpot E A.point) (D.compFreeEquiv E f))
  rcases hq : D.compFreeEquiv E f with (c | ⟨i, c⟩) | A
  · show circleComponent ((D.innerCircleEquiv E S).symm (D.compCircleEquiv E S (inr (inr f)))) = _
    rw [hf _ hq]
    rfl
  · show circleComponent ((D.innerCircleEquiv E S).symm (D.compCircleEquiv E S (inr (inr f)))) = _
    rw [hf _ hq]
    rfl
  · exact ReadsClass.map_eq (e := D.compCircleEquiv E S)
      (.inr ⟨inr (inr f), D.compLoopEquiv E S (inr A), rfl, hf _ hq, rfl⟩)
      (D.readsClass_innerComponent E S τ A.point) (D.nest_matching E S) hrim

end Nest

end Canon.ArcCode

end
