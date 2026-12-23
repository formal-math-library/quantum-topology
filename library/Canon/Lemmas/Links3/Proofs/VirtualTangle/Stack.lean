import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StackedCode
import Canon.Published3.VirtualTangle.Stack

/-!
# Codes of two tangles in strips, one above the other

The code `G` is that of `E` stacked on `D` (`Canon.UnorientedVirtualTangleDiagram.IsStack`) when it
has the crossings of both, when each of its edges runs through edges of the two codes and across the
line between them, and when it counts the closed curves that arise there. The record of `G` then is
the composite `Published3.VirtualTangleDiagram.stack` of the records of `E` and `D`.

## Main results

* `Published3.Links.VirtualTangleCode.isStack_iff`: the statement for one numbering of the
  crossings.
* `Published3.Links.VirtualTangleCode.isIso_stack_iff`: the statement for diagrams.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.ArcDiagram BarNatan.TangleDiagram
open Canon (generatedSetoid stripBoundaryEquiv)
open Canon.UnorientedVirtualTangleDiagram (IsStack StackPlace endPlace endWire numMiddleCircles
  stackPlace stackWire stackWire_endPlace)

variable {n m k : ℕ} (D : Canon.UnorientedVirtualTangleDiagram (n + m))
  (E : Canon.UnorientedVirtualTangleDiagram (m + k))

/-- The record of `E` put on top of that of `D`. -/
abbrev stacked : VirtualTangleDiagram (n + k) :=
  VirtualTangleDiagram.stack (ofCode E) (ofCode D)

/-- The two records, the upper one first. -/
abbrev layers : ∀ i, VirtualTangleDiagram (stackSizes n m k i) :=
  Fin.cons (ofCode E) (Fin.cons (ofCode D) finZeroElim)

/-- The marked points of the two records and of the arcs that join them to one another and to the
outer ends. -/
abbrev StackEnd : Type :=
  SubstEnd (Fin 2) (stackSizes n m k) (n + k) (fun i => Fin (layers D E i).numCrossings)
    fun _ _ => 4

/-! ### The curves of the composite -/

/-- The place of the two codes at a marked point. -/
def placeOf : StackEnd D E → StackPlace D E
  | .inl (.inl q) => endPlace D E (((stripBoundaryEquiv n k).symm q).map
      (fun a => stripBoundaryEquiv n m (.inl a)) fun l => stripBoundaryEquiv m k (.inr l))
  | .inl (.inr ⟨⟨0, _⟩, p⟩) => .inr (.inr p)
  | .inl (.inr ⟨⟨1, _⟩, p⟩) => .inl (.inr p)
  | .inr ⟨⟨0, _⟩, x⟩ => .inr ((slotEquiv _ _).symm x)
  | .inr ⟨⟨1, _⟩, x⟩ => .inl ((slotEquiv _ _).symm x)

/-- Marked points that are put on one another are one place. -/
theorem placeOf_substSeam (z : StackEnd D E) : placeOf D E (substSeam z) = placeOf D E z := by
  rcases z with (q | ⟨⟨_ | _ | i, hi⟩, p⟩) | ⟨⟨_ | _ | i, hi⟩, (p | x)⟩
  all_goals first | rfl | omega

/-- The arcs between the two records lead across the middle line. -/
theorem placeOf_inl (x : ArcEnd (Fin 2) (stackSizes n m k) (n + k)) :
    placeOf D E (.inl ((stackArcs n m k).pair x)) = stackWire D E (placeOf D E (.inl x)) := by
  have hl (i : Fin (n + m)) : placeOf D E (.inl (.inr ⟨1, i⟩)) = endPlace D E (.inl i) := rfl
  have hu (i : Fin (m + k)) : placeOf D E (.inl (.inr ⟨0, i⟩)) = endPlace D E (.inr i) := rfl
  have ho (q : Fin n ⊕ Fin k) : placeOf D E (.inl (.inl (stripBoundaryEquiv n k q))) =
      endPlace D E (q.map (fun a => stripBoundaryEquiv n m (.inl a))
        fun l => stripBoundaryEquiv m k (.inr l)) :=
    congrArg (fun q => endPlace D E (Sum.map _ _ q)) ((stripBoundaryEquiv n k).symm_apply_apply q)
  have key {x y} (h : (stackArcs n m k).pair x = y) {z z' : Fin (n + m) ⊕ Fin (m + k)}
      (hx : placeOf D E (.inl x) = endPlace D E z) (hy : placeOf D E (.inl y) = endPlace D E z')
      (hz : endWire n m k z = z') :
      placeOf D E (.inl ((stackArcs n m k).pair x)) = stackWire D E (placeOf D E (.inl x)) := by
    rw [h, hx, hy, stackWire_endPlace, hz]
  rcases x with q | ⟨⟨_ | _ | i, hi⟩, p⟩
  · obtain ⟨a | l, rfl⟩ := (stripBoundaryEquiv n k).surjective q
    · exact key (stackArcs_pair_outer_bottom n m k a) (ho _) (hl _) (by simp [endWire]; rfl)
    · exact key (stackArcs_pair_outer_top n m k l) (ho _) (hu _) (by simp [endWire]; rfl)
  · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective p
    · exact key (stackArcs_pair_upper_bottom n m k j) (hu _) (hl _) (by simp [endWire]; rfl)
    · exact key (stackArcs_pair_upper_top n m k l) (hu _) (ho _) (by simp [endWire])
  · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective p
    · exact key (stackArcs_pair_lower_bottom n m k a) (hl _) (ho _) (by simp [endWire])
    · exact key (stackArcs_pair_lower_top n m k j) (hl _) (hu _) (by simp [endWire]; rfl)
  · omega

/-- The arcs of the two records are the edges of the codes. -/
theorem placeOf_inr (i : Fin 2)
    (x : ArcEnd (Fin (layers D E i).numCrossings) (fun _ => 4) (stackSizes n m k i)) :
    placeOf D E (.inr ⟨i, (layers D E i).arcs.pair x⟩) =
      Sum.map D.edge E.edge (placeOf D E (.inr ⟨i, x⟩)) := by
  obtain ⟨_ | _ | i, hi⟩ := i
  · exact congrArg Sum.inr ((slotEquiv _ _).symm_apply_apply _)
  · exact congrArg Sum.inl ((slotEquiv _ _).symm_apply_apply _)
  · omega

/-- The marked point of the two records at a place. -/
def endOf : StackPlace D E → StackEnd D E
  | .inl x => .inr ⟨1, slotEquiv _ _ x⟩
  | .inr x => .inr ⟨0, slotEquiv _ _ x⟩

theorem placeOf_endOf (x : StackPlace D E) : placeOf D E (endOf D E x) = x := by
  rcases x with x | x
  · exact congrArg Sum.inl ((slotEquiv _ _).symm_apply_apply x)
  · exact congrArg Sum.inr ((slotEquiv _ _).symm_apply_apply x)

/-- The wire across the middle line stays put at the outer ends. -/
theorem stackWire_outer (q : Fin (n + k)) :
    stackWire D E (placeOf D E (.inl (.inl q))) = placeOf D E (.inl (.inl q)) := by
  refine (stackWire_endPlace _).trans (congrArg (endPlace D E) ?_)
  obtain ⟨a | l, rfl⟩ := (stripBoundaryEquiv n k).surjective q <;> simp [endWire]

/-- Two marked points lie on one curve of the composite exactly when one runs from the place at one
of them to that at the other along edges and across the middle line. -/
theorem curveSetoid_iff (z z' : StackEnd D E) :
    (curveSetoid (substArc_involutive (stackArcs n m k) fun i => (layers D E i).arcs)
        substSeam_involutive).r z z' ↔
      generatedSetoid (Sum.map D.edge E.edge) (stackWire D E) (placeOf D E z) (placeOf D E z') := by
  rw [curveSetoid_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with x | ⟨i, x⟩
        · exact .rel _ _ (.inr (placeOf_inl D E x).symm)
        · exact .rel _ _ (.inl (placeOf_inr D E i x).symm)
      · rw [placeOf_substSeam]
  · let R (u v : StackEnd D E) : Prop :=
      v = substArc (stackArcs n m k) (fun i => (layers D E i).arcs) u ∨ v = substSeam u
    have hz : ∀ z, Relation.EqvGen R z (endOf D E (placeOf D E z)) := by
      have hole : ∀ y, Relation.EqvGen R (.inl (.inr y))
          (endOf D E (placeOf D E (.inl (.inr y)))) := by
        rintro ⟨⟨_ | _ | i, hi⟩, p⟩
        · exact .rel _ _ (.inr rfl)
        · exact .rel _ _ (.inr rfl)
        · omega
      rintro ((q | y) | ⟨⟨_ | _ | i, hi⟩, x⟩)
      · obtain ⟨y, hy⟩ : ∃ y, (stackArcs n m k).pair (.inl q) = .inr y := by
          obtain ⟨a | l, rfl⟩ := (boundaryEquiv n k).surjective q
          · exact ⟨_, stackArcs_pair_outer_bottom n m k a⟩
          · exact ⟨_, stackArcs_pair_outer_top n m k l⟩
        have h := hole y
        rw [← hy, placeOf_inl, stackWire_outer] at h
        exact .trans _ _ _ (.rel _ _ (.inl rfl)) h
      · exact hole y
      · refine (congrArg (Relation.EqvGen R _) ?_).mpr (.refl _)
        exact congrArg (fun x => (.inr ⟨0, x⟩ : StackEnd D E)) ((slotEquiv _ _).apply_symm_apply x)
      · refine (congrArg (Relation.EqvGen R _) ?_).mpr (.refl _)
        exact congrArg (fun x => (.inr ⟨1, x⟩ : StackEnd D E)) ((slotEquiv _ _).apply_symm_apply x)
      · omega
    have key : ∀ x y, generatedSetoid (Sum.map D.edge E.edge) (stackWire D E) x y →
        Relation.EqvGen R (endOf D E x) (endOf D E y) := by
      intro x y h
      induction h with
      | refl => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      | rel x y h =>
        rcases h with rfl | rfl
        · refine .rel _ _ (.inl ?_)
          rcases x with x | x
          · exact congrArg (fun y => (.inr ⟨1, y⟩ : StackEnd D E)) (pair_slotEquiv D x).symm
          · exact congrArg (fun y => (.inr ⟨0, y⟩ : StackEnd D E)) (pair_slotEquiv E x).symm
        · have hw (w : ArcEnd (Fin 2) (stackSizes n m k) (n + k)) :
              Relation.EqvGen R (.inl w) (endOf D E (stackWire D E (placeOf D E (.inl w)))) := by
            rw [← placeOf_inl]
            exact .trans _ _ _ (.rel _ _ (.inl rfl)) (hz _)
          rcases x with (x | i) | (x | i)
          · exact .refl _
          · exact .trans _ _ _ (.rel _ _ (.inr rfl)) (hw (.inr ⟨1, i⟩))
          · exact .refl _
          · exact .trans _ _ _ (.rel _ _ (.inr rfl)) (hw (.inr ⟨0, i⟩))
    exact fun h => (hz z).trans _ _ _ ((key _ _ h).trans _ _ _ (hz z').symm)

/-- The curves of the composite are the runs through the places of the two codes. -/
noncomputable def stackCurveEquiv :
    Quotient (curveSetoid (substArc_involutive (stackArcs n m k) fun i => (layers D E i).arcs)
        substSeam_involutive) ≃
      Quotient (generatedSetoid (Sum.map D.edge E.edge) (stackWire D E)) :=
  Equiv.ofBijective (Quotient.map' (placeOf D E) fun _ _ h => (curveSetoid_iff D E _ _).1 h) <| by
    constructor
    · rintro ⟨z⟩ ⟨z'⟩ h
      exact Quotient.sound ((curveSetoid_iff D E z z').2 (Quotient.exact h))
    · rintro ⟨x⟩
      exact ⟨Quotient.mk _ (endOf D E x), congrArg (Quotient.mk _) (placeOf_endOf D E x)⟩

/-! ### Closed curves -/

/-- A place at which the wire across the middle line stays put is an end of a curve. -/
theorem exists_of_stackWire_eq {x : StackPlace D E} (hx : stackWire D E x = x) :
    ∃ z, substSeam z = z ∧ placeOf D E z = x := by
  rcases x with (x | i) | (x | i)
  · exact ⟨endOf D E (.inl (.inl x)), rfl, placeOf_endOf D E _⟩
  · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i
    · exact ⟨.inl (.inl (stripBoundaryEquiv n k (.inl a))), rfl, by simp [placeOf, endPlace]⟩
    · simp [stackWire, endWire, endPlace] at hx
  · exact ⟨endOf D E (.inr (.inl x)), rfl, placeOf_endOf D E _⟩
  · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i
    · simp [stackWire, endWire, endPlace] at hx
    · exact ⟨.inl (.inl (stripBoundaryEquiv n k (.inr l))), rfl, by simp [placeOf, endPlace]⟩

/-- At the end of a curve the wire across the middle line stays put. -/
theorem stackWire_placeOf {z : StackEnd D E} (hz : substSeam z = z) :
    stackWire D E (placeOf D E z) = placeOf D E z := by
  rcases z with (q | ⟨i, p⟩) | ⟨⟨_ | _ | i, hi⟩, (p | x)⟩
  · exact stackWire_outer D E q
  · exact absurd hz Sum.inr_ne_inl
  · exact absurd hz Sum.inl_ne_inr
  · rfl
  · exact absurd hz Sum.inl_ne_inr
  · rfl
  · omega
  · omega

/-- **The closed curves of the composite** are those of the two codes and those through the middle
line that meet no crossing. -/
theorem loops_stacked : (stacked D E).arcs.loops =
    D.numFreeCircles + E.numFreeCircles + numMiddleCircles D E := by
  have h : ∑ i, (layers D E i).arcs.loops = D.numFreeCircles + E.numFreeCircles :=
    (Fin.sum_univ_two _).trans (Nat.add_comm _ _)
  change (stackArcs n m k).loops + ∑ i, (layers D E i).arcs.loops +
    Fintype.card (SubstLoop (stackArcs n m k) fun i => (layers D E i).arcs) = _
  rw [h, ← Nat.card_eq_fintype_card]
  refine congrArg₂ (· + ·) (Nat.zero_add _)
    (Nat.card_congr (Equiv.subtypeEquiv (stackCurveEquiv D E) fun c => ?_))
  constructor
  · intro h x hx hc
    obtain ⟨z, hz, rfl⟩ := exists_of_stackWire_eq D E hx
    exact h z ((stackCurveEquiv D E).injective hc.symm) hz
  · intro h z hz hfix
    exact h _ (stackWire_placeOf D E hfix) (congrArg (stackCurveEquiv D E) hz).symm

/-! ### Arcs -/

/-- The crossings of the two records, as crossings of the codes. -/
def layerCrossing :
    (Σ i, Fin (layers D E i).numCrossings) ≃ Fin D.numCrossings ⊕ Fin E.numCrossings where
  toFun
    | ⟨⟨0, _⟩, c⟩ => .inr c
    | ⟨⟨1, _⟩, c⟩ => .inl c
  invFun := Sum.elim (fun c => ⟨1, c⟩) fun c => ⟨0, c⟩
  left_inv := by rintro ⟨⟨_ | _ | i, hi⟩, c⟩ <;> first | rfl | omega
  right_inv := by rintro (c | c) <;> rfl

/-- The crossings of the composite, as crossings of the two codes. -/
def stackCrossing :
    Fin (stacked D E).numCrossings ≃ Fin D.numCrossings ⊕ Fin E.numCrossings :=
  (finSigmaFinEquiv (n := fun i => (layers D E i).numCrossings)).symm.trans (layerCrossing D E)

variable {D E} {G : Canon.UnorientedVirtualTangleDiagram (n + k)}
  {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings}

/-- The marked points of the composite, as places of the two codes. -/
theorem stackPlace_relabel (x : ArcEnd (Fin (stacked D E).numCrossings) (fun _ => 4) (n + k)) :
    stackPlace D E e ((slotEquiv _ _).symm
        (relabel ((stackCrossing D E).trans e) (fun _ => 0) x)) =
      placeOf D E (substIncl (reindexEndSymm
        (finSigmaFinEquiv (n := fun i => (layers D E i).numCrossings)) x)) := by
  have key (y : Σ i, Fin (layers D E i).numCrossings) (p : Fin 4) :
      stackPlace D E e (.inl (e (layerCrossing D E y), p)) =
        placeOf D E (substIncl (.inr ⟨y, p⟩)) := by
    obtain ⟨⟨_ | _ | i, hi⟩, c⟩ := y
    · exact congrArg (fun c => Sum.map (fun c => Sum.inl (c, p)) (fun c => Sum.inl (c, p)) c)
        (e.symm_apply_apply (.inr c))
    · exact congrArg (fun c => Sum.map (fun c => Sum.inl (c, p)) (fun c => Sum.inl (c, p)) c)
        (e.symm_apply_apply (.inl c))
    · omega
  rcases x with q | ⟨c, p⟩
  · rfl
  · refine Eq.trans ?_ (key _ p)
    exact congrArg (fun q => stackPlace D E e (.inl (_, q))) (add_zero p)

/-- One runs from one end of an arc of the composite to the other along edges of the two codes and
across the middle line. -/
theorem generatedSetoid_pair (x : ArcEnd (Fin (stacked D E).numCrossings) (fun _ => 4) (n + k)) :
    generatedSetoid (Sum.map D.edge E.edge) (stackWire D E)
      (stackPlace D E e ((slotEquiv _ _).symm
        (relabel ((stackCrossing D E).trans e) (fun _ => 0) x)))
      (stackPlace D E e ((slotEquiv _ _).symm
        (relabel ((stackCrossing D E).trans e) (fun _ => 0) ((stacked D E).arcs.pair x)))) := by
  let f := finSigmaFinEquiv (n := fun i => (layers D E i).numCrossings)
  let A := (stackArcs n m k).subst fun i => (layers D E i).arcs
  have h := congrArg (fun y => placeOf D E (substIncl y))
    (reindexEndSymm_reindexEnd f (A.pair (reindexEndSymm f x)))
  refine (stackPlace_relabel x).symm ▸ ((stackPlace_relabel _).trans h).symm ▸ ?_
  have h' := substIncl_subst_pair (stackArcs n m k) (fun i => (layers D E i).arcs)
    (reindexEndSymm f x)
  refine (curveSetoid_iff D E _ _).1 (h' ▸ ?_)
  exact curveSetoid_through _ _ (substSeam_substIncl _)

/-- **Codes stacked.** The code `G` is that of `E` stacked on `D`, with the crossings numbered by
`e`, exactly when the record of `G` is the composite of the two records with the crossings numbered
by `e`. -/
theorem isStack_iff : IsStack D E G e ↔ (stacked D E).arcs.loops = (ofCode G).arcs.loops ∧
    ∀ x, (ofCode G).arcs.pair (relabel ((stackCrossing D E).trans e) (fun _ => 0) x) =
      relabel ((stackCrossing D E).trans e) (fun _ => 0) ((stacked D E).arcs.pair x) := by
  have hσ (y : ArcEnd (Fin G.numCrossings) (fun _ => 4) (n + k)) :
      G.edge ((slotEquiv _ _).symm y) = (slotEquiv _ _).symm ((ofCode G).arcs.pair y) :=
    ((slotEquiv _ _).symm_apply_apply _).symm
  let ρ := relabel (k := n + k) ((stackCrossing D E).trans e) fun _ => 0
  constructor
  · refine fun H => ⟨(loops_stacked D E).trans H.numFreeCircles.symm, fun x => ?_⟩
    rcases H.eq_or_eq_edge _ _ (generatedSetoid_pair x) with h | h
    · have hρ : Function.Injective ρ := Function.LeftInverse.injective (relabel_symm_relabel _ _)
      exact absurd (hρ ((slotEquiv _ _).symm.injective h)) (ArcDiagram.pair_ne _ x)
    · exact ((slotEquiv _ _).symm.injective (h.trans (hσ _))).symm
  · refine fun ⟨hl, h⟩ => ⟨fun g => ?_, hl.symm.trans (loops_stacked D E)⟩
    have hρ : Function.Surjective ρ := Function.RightInverse.surjective (relabel_relabel_symm _ _)
    obtain ⟨y, rfl⟩ := (slotEquiv _ _).symm.surjective g
    obtain ⟨x, rfl⟩ := hρ y
    exact (hσ (ρ x)).trans (congrArg (slotEquiv _ _).symm (h x)) ▸ generatedSetoid_pair x

/-- **Diagrams stacked.** The codes of the composite of two tangles in strips are the codes of the
diagrams that have a code with one of the tangles stacked on the other. -/
theorem isIso_stack_iff : (VirtualTangleDiagram.stack (ofCode E) (ofCode D)).IsIso (ofCode G) ↔
    ∃ (G' : Canon.UnorientedVirtualTangleDiagram (n + k))
      (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G'.numCrossings),
      IsStack D E G' e ∧ G'.IsIso G := by
  have hX : ∀ c, (stacked D E).oddOver c = true := fun c => by
    have h : ∀ i c, (layers D E i).oddOver c = true := by
      rintro ⟨_ | _ | i, hi⟩ c
      · rfl
      · rfl
      · omega
    exact h _ _
  obtain ⟨F, hF⟩ : stacked D E ∈ Set.range ofCode := by
    rw [range_ofCode]
    exact hX
  have hF' : ∃ e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin F.numCrossings,
      IsStack D E F e := by
    obtain ⟨e, h⟩ : ∃ e : Fin (stacked D E).numCrossings ≃ Fin (ofCode F).numCrossings,
        (stacked D E).arcs.loops = (ofCode F).arcs.loops ∧
          ∀ x, (ofCode F).arcs.pair (relabel e (fun _ => 0) x) =
            relabel e (fun _ => 0) ((stacked D E).arcs.pair x) := by
      rw [hF]
      exact ⟨Equiv.refl _, rfl, fun x => by rw [relabel_refl_zero, relabel_refl_zero]⟩
    have he : (stackCrossing D E).trans ((stackCrossing D E).symm.trans e) = e :=
      Equiv.ext fun x => congrArg e ((stackCrossing D E).symm_apply_apply x)
    exact ⟨(stackCrossing D E).symm.trans e, isStack_iff.2 (he.symm ▸ h)⟩
  change (stacked D E).IsIso (ofCode G) ↔ _
  rw [← hF, isIso_ofCode_iff]
  constructor
  · intro h
    obtain ⟨e, he⟩ := hF'
    exact ⟨F, e, he, h⟩
  · rintro ⟨G', e, he, h⟩
    refine Canon.UnorientedVirtualTangleDiagram.IsIso.trans ?_ h
    rw [← isIso_ofCode_iff, hF]
    refine ⟨(isStack_iff.1 he).1, _, _, (isStack_iff.1 he).2, fun c => ?_⟩
    rw [hX]
    rfl

end Published3.Links.VirtualTangleCode
