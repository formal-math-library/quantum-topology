import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartHeld
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.PieceOutsideCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RenumberedCut

/-!
# A piece cut by the radial arc diagram

A code cut along the radial arc diagram into one that differs from it by a renumbering has the
marking filled from a marking of it: one further mark at each boundary point. It collapses onto
the marking carried along the cut, each further mark onto its boundary point. What is added is
outside, and the inside ends at the further marks.

## Main definitions

* `FilledMarking.RadialCarried`: the marking carried along the cut;
* `FilledMarking.radialCollapse`.

## Main results

* `FilledMarking.RadialCarried.nonempty_minimal`;
* `FilledMarking.collapsesOutside_radial`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.FilledMarking

open ArcCode BarNatan CutMarking

variable {b : ℕ} {S T : VirtualTangleDiagram b}
  {c : Cut (ArcCode.radial b) (fun _ : Fin 1 => S) T}
  {hdir : (ArcCode.radial b).IsDirected (fun _ => S.isInward) T.isInward} {ρ : Marking S}
  {ρ₁ : Marking T}

/-- The marks and arcs of a marking of the piece as those of a marking of the code cut, on the
same lines and with the same variables at the slots. -/
structure RadialCarried (c : Cut (ArcCode.radial b) (fun _ : Fin 1 => S) T) (ρ : Marking S)
    (ρ₁ : Marking T) where
  /-- The marks. -/
  mark : ρ.InternalMark ≃ ρ₁.InternalMark
  /-- The arcs. -/
  arc : Fin ρ.arcs.length ≃ Fin ρ₁.arcs.length
  slot_eq : ∀ x s, ρ₁.slotVariable (c.crossing ⟨0, x⟩, s) = rename mark (ρ.slotVariable (x, s))
  get_arc : ∀ j, ρ₁.arcs.get (arc j) = Prod.map (rename mark) (rename mark) (ρ.arcs.get j)
  line_mark : ∀ m, diagramLine c (ρ₁.itemLine (.inr (mark m))) =
    lineOf c (fun _ => ρ) (.inr (.inr (.inr ⟨0, m⟩)))

namespace RadialCarried

/-- A cut that keeps the numbering carries a marking to itself. -/
def self {c : Cut (ArcCode.radial b) (fun _ : Fin 1 => S) S}
    (hcross : ∀ x, c.crossing ⟨0, x⟩ = x) (hcirc : ∀ f, c.circle (.inl (.inr ⟨0, f⟩)) = f) :
    RadialCarried c ρ ρ where
  mark := Equiv.refl _
  arc := Equiv.refl _
  slot_eq x s := by
    rw [hcross, Equiv.coe_refl, rename_id_apply]
  get_arc j := Prod.ext (rename_id_apply _).symm (rename_id_apply _).symm
  line_mark m := by
    rcases m with ⟨⟨p, hp⟩, q⟩ | m
    · refine congrArg Sum.inl (Quotient.sound ?_)
      rcases p with ⟨a, s⟩ | o
      · show joinedSetoid _ _ (remainingIncl (fun _ : Fin 1 => b) ((place c).symm _)) _
        rw [show (place c).symm (.inl (a, s)) = .inl ⟨0, (a, s)⟩ from
          (Equiv.symm_apply_eq _).2 (show Sum.inl (a, s) = Sum.inl (c.crossing ⟨0, a⟩, s) by
            rw [hcross])]
        exact .refl _
      · show joinedSetoid _ _ (remainingIncl (fun _ : Fin 1 => b) ((place c).symm _)) _
        rw [show (place c).symm (.inr o) = .inr o from (Equiv.symm_apply_eq _).2 rfl]
        exact .trans _ (.inr (.inl ⟨0, o⟩)) _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))
    · show circleLine (c.circle.symm m.1) = .inr (.inr ⟨0, m.1⟩)
      rw [show c.circle.symm m.1 = .inl (.inr ⟨0, m.1⟩) from
        (Equiv.symm_apply_eq _).2 (hcirc _).symm]
      rfl

/-- A cut along the radial arc diagram renumbers the code. -/
lemma exists_codeMatch (c : Cut (ArcCode.radial b) (fun _ : Fin 1 => S) T)
    (hdir : (ArcCode.radial b).IsDirected (fun _ => S.isInward) T.isInward) :
    ∃ M : Marking.CodeMatch S T, (∀ x, M.crossing x = c.crossing ⟨0, x⟩) ∧
      ∀ f, M.circle f = c.circle (.inl (.inr ⟨0, f⟩)) := by
  have := ArcCode.isEmpty_edgeLoop_kept (E := ArcCode.radial b)
    (S := fun _ : Fin 1 => S.toUnorientedVirtualTangleDiagram) fun _ => rfl
  have : IsEmpty (Fin (ArcCode.radial b).numFreeCircles) :=
    ⟨fun a => (Fin.cast rfl a : Fin 0).elim0⟩
  refine ⟨{
    crossing := (Equiv.uniqueSigma fun _ : Fin 1 => Fin S.numCrossings).symm.trans c.crossing
    circle := ((Equiv.uniqueSigma fun _ : Fin 1 => Fin S.numFreeCircles).symm.trans
      ((Equiv.emptySum _ _).symm.trans (Equiv.sumEmpty _ _).symm)).trans c.circle
    isPositive_crossing := fun x => c.isPositive_eq 0 x
    isInward_eq := funext fun j => by
      have h : (!S.isInward j) = !T.isInward j := hdir (.inr j)
      simpa using h
    edge_eq := fun w => ?_ }, fun _ => rfl, fun _ => rfl⟩
  have key : ∀ v, place c (keptEnd (fun _ : Fin 1 => S.toUnorientedVirtualTangleDiagram) v) =
      Sum.map (Prod.map (fun x => c.crossing ⟨0, x⟩) id) id v := by
    rintro (⟨x, s⟩ | o) <;> rfl
  have h := edge_place c (keptEnd (fun _ : Fin 1 => S.toUnorientedVirtualTangleDiagram) w)
  rw [pathPartner_keptEnd (S := fun _ : Fin 1 => S.toUnorientedVirtualTangleDiagram)
    (fun _ => rfl) w, key, key] at h
  exact h.symm

/-- A cut along the radial arc diagram carries the least marking to the least marking. -/
theorem nonempty_minimal (c : Cut (ArcCode.radial b) (fun _ : Fin 1 => S) T)
    (hdir : (ArcCode.radial b).IsDirected (fun _ => S.isInward) T.isInward) :
    Nonempty (RadialCarried c (Marking.minimal S) (Marking.minimal T)) := by
  obtain ⟨M, hM, hM'⟩ := exists_codeMatch c hdir
  rw [← M.marking_minimal]
  refine ⟨{
    mark := M.mark _
    arc := (M.relabelling _).arc
    slot_eq := fun x s => by rw [← hM]; exact M.slotVariable_marking _ x s
    get_arc := (M.relabelling _).get_arc
    line_mark := ?_ }⟩
  rintro (⟨⟨p, hp⟩, q⟩ | ⟨f, q⟩)
  · refine congrArg Sum.inl (Quotient.sound ?_)
    show joinedSetoid _ _ (remainingIncl (fun _ : Fin 1 => b) ((place c).symm (M.place p))) _
    rcases p with ⟨a, s⟩ | o
    · rw [show (place c).symm (M.place (.inl (a, s))) = .inl ⟨0, (a, s)⟩ from
        (Equiv.symm_apply_eq _).2
          (show Sum.inl (M.crossing a, s) = Sum.inl (c.crossing ⟨0, a⟩, s) by rw [hM])]
      exact .refl _
    · rw [show (place c).symm (M.place (.inr o)) = .inr o from (Equiv.symm_apply_eq _).2 rfl]
      exact .trans _ (.inr (.inl ⟨0, o⟩)) _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))
  · show circleLine (c.circle.symm (M.circle f)) = .inr (.inr ⟨0, f⟩)
    rw [hM', Equiv.symm_apply_apply]
    rfl

end RadialCarried

/-- The mark or boundary point of the piece at a name. -/
def radialPoint : Name (ArcCode.radial b) (fun _ : Fin 1 => ρ) → ρ.InternalMark ⊕ Fin b
  | .inl y => .inr y.2
  | .inr (.inl a) => (Fin.cast rfl a : Fin 0).elim0
  | .inr (.inr p) => .inl p.2

variable (F : FilledMarking c hdir fun _ => ρ) (R : RadialCarried c ρ ρ₁)

/-- The mark or boundary point of the code cut to which a mark is set equal. -/
abbrev radialRetract : F.marking.InternalMark → ρ₁.InternalMark ⊕ Fin b :=
  Sum.map R.mark id ∘ radialPoint ∘ F.mark.symm

lemma radialRetract_mark (n : Name (ArcCode.radial b) (fun _ : Fin 1 => ρ)) :
    radialRetract F R (F.mark n) = Sum.map R.mark id (radialPoint n) := by
  simp [radialRetract]

lemma collapsePoint_piecePoint (i : Fin 1) (v : ρ.Ring) :
    Marking.collapsePoint ρ₁ F.marking (radialRetract F R) (F.piecePoint i v) =
      rename R.mark v := by
  suffices h : (Marking.collapsePoint ρ₁ F.marking (radialRetract F R)).comp (F.piecePoint i) =
      (rename R.mark : ρ.Ring →ₐ[_] ρ₁.Ring).toRingHom from RingHom.congr_fun h v
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
  · refine Eq.trans ?_ (rename_C _ r).symm
    suffices h : ((Marking.collapsePoint ρ₁ F.marking (radialRetract F R)).comp
        (F.piecePoint i)).comp C = (C : MvPolynomial (Fin b) ℚ →+* ρ₁.Ring) from
      RingHom.congr_fun h r
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun j => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((((Marking.collapsePoint ρ₁ F.marking (radialRetract F R)).comp (F.piecePoint i)).comp
          C).comp C) ((C : MvPolynomial (Fin b) ℚ →+* ρ₁.Ring).comp C)) q
    · show Marking.collapsePoint ρ₁ F.marking _ (F.piecePoint i (C (X j))) = _
      rw [F.piecePoint_C_X, Marking.collapsePoint_X, radialRetract_mark]
      rfl
  · refine Eq.trans ?_ (rename_X _ x).symm
    show Marking.collapsePoint ρ₁ F.marking _ (F.piecePoint i (X x)) = _
    rw [F.piecePoint_X, Marking.collapsePoint_X, radialRetract_mark]
    rfl

include R in
lemma line_radialRetract (x : F.marking.InternalMark) :
    Sum.elim (fun m => ρ₁.itemLine (.inr m) = F.marking.itemLine (.inr x))
      (fun j => ∃ e : DiagramEdge T,
        F.marking.itemLine (.inr x) = .inl e ∧ (e.1 = .inr j ∨ T.edge e.1 = .inr j))
      (radialRetract F R x) := by
  obtain ⟨n, rfl⟩ := F.mark.surjective x
  rw [radialRetract_mark]
  rcases n with ⟨i, j⟩ | a | ⟨i, m⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨edgeAt (.inr j), diagramLine_injective (μ := fun _ => ρ)
      ((F.lineOf_mark _).symm.trans ?_), ?_⟩
    · -- the edge at a place of the cut code is on the line of that place
      have h := lineOf_itemAt c (fun _ : Fin 1 => ρ) (.inr (.inr j))
      refine Eq.trans (congrArg Sum.inl (Quotient.sound ?_)) h.symm
      exact .rel _ _ (.inl rfl)
    · unfold edgeAt
      split
      · exact .inl rfl
      · exact .inr (T.edge_edge _)
  · exact (Fin.cast rfl a : Fin 0).elim0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact diagramLine_injective (c := c) (μ := fun _ => ρ)
      ((R.line_mark m).trans (F.lineOf_mark _))

lemma collapsePoint_codePoint (z : Point (fun _ : Fin 1 => b) b) :
    Marking.collapsePoint ρ₁ F.marking (radialRetract F R) (F.codePoint z) =
      C (X (Sum.elim (fun y => y.2) id z)) := by
  rcases z with y | o
  · show Marking.collapsePoint ρ₁ F.marking _ (X (F.mark (.inl y))) = _
    rw [Marking.collapsePoint_X, radialRetract_mark]
    rfl
  · exact Marking.collapsePoint_C _ _ _ _

/-- The marking of a code cut along the radial arc diagram collapses onto the marking carried
along the cut. -/
def radialCollapse : Marking.Collapse ρ₁ F.marking where
  mark m := F.mark (.inr (.inr ⟨0, R.mark.symm m⟩))
  retract := radialRetract F R
  retract_mark m := by
    rw [radialRetract_mark]
    exact congrArg Sum.inl (R.mark.apply_symm_apply m)
  line_retract := line_radialRetract F R
  slotVariable_retract y := by
    obtain ⟨a, s⟩ := y
    obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective a
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [F.slotVariable_crossing, collapsePoint_piecePoint, R.slot_eq]
  arc j := F.arcEquiv (.inl ⟨0, R.arc.symm j⟩)
  injective_arc j j' h := R.arc.symm.injective
    (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective (F.arcEquiv.injective h))).2)
  arc_retract j := by
    rw [F.get_arcEquiv]
    refine Eq.trans ?_ ((R.get_arc _).symm.trans (congrArg ρ₁.arcs.get (R.arc.apply_symm_apply j)))
    exact Prod.ext (collapsePoint_piecePoint F R 0 _) (collapsePoint_piecePoint F R 0 _)
  arc_retract_of_notMem j hj := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    rcases r with ⟨i, a⟩ | z | a
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact absurd ⟨R.arc a, by simp⟩ hj
    · rw [F.get_arcEquiv]
      show Marking.collapsePoint _ _ _ (F.codePoint ((ArcCode.radial b).arc z.1)) =
        Marking.collapsePoint _ _ _ (F.codePoint z.1)
      rw [collapsePoint_codePoint, collapsePoint_codePoint]
      refine congrArg (fun o => C (X o)) ?_
      rcases z.1 with y | o <;> rfl
    · exact (Fin.cast rfl a : Fin 0).elim0

/-- The further mark at a boundary point. -/
abbrev radialMark (j : Fin b) : F.marking.InternalMark ⊕ Fin b :=
  .inl (F.mark (.inl ⟨0, j⟩))

variable {S' T' : VirtualTangleDiagram b} {c' : Cut (ArcCode.radial b) (fun _ : Fin 1 => S') T'}
  {hdir' : (ArcCode.radial b).IsDirected (fun _ => S'.isInward) T'.isInward} {ρ' : Marking S'}
  {ρ₁' : Marking T'} (F' : FilledMarking c' hdir' fun _ => ρ') (R' : RadialCarried c' ρ' ρ₁')
  (hin : S'.isInward = S.isInward) (hinT : T'.isInward = T.isInward)

/-- Two codes cut along the radial arc diagram, all of them inside, collapse outside, the boundary
points kept by the further marks. -/
theorem collapsesOutside_radial :
    MarkingMatching.CollapsesOutside (radialCollapse F R) (radialCollapse F' R') (radialMark F)
      (radialMark F') ⊥ (F.lift F' (fun _ => hin) hinT fun _ => ⊥) where
  retract_point j := radialRetract_mark F R _
  retract_point' j := radialRetract_mark F' R' _
  point_mem j := .inl ((mem_congrPEquiv _ _ _ _ _).2 rfl)
  crossings_eq := PEquiv.ext fun a => by
    obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective a
    show none = congrPEquiv c.crossing c'.crossing _ (c.crossing ⟨i, a⟩)
    rw [congrPEquiv_apply]
    rfl
  marks_iff m m' := by
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨x, hx, -⟩ := (namesPEquiv_piece (M := fun _ : Fin 1 =>
      (⊥ : MarkingMatching ρ ρ')) 0 _ _).1 ((mem_congrPEquiv _ _ _ _ _).1 h)
    simp at hx
  retract_mem x x' h := by
    obtain ⟨n, rfl⟩ := F.mark.surjective x
    obtain ⟨n', rfl⟩ := F'.mark.surjective x'
    have h' : n' ∈ namesPEquiv (fun _ : Fin 1 => (⊥ : MarkingMatching ρ ρ')) n :=
      (mem_congrPEquiv _ _ _ _ _).1 h
    show Sum.LiftRel _ Eq (radialRetract F R (F.mark n)) (radialRetract F' R' (F'.mark n'))
    rw [radialRetract_mark, radialRetract_mark]
    rcases n with y | a | ⟨i, m⟩
    · obtain rfl : Sum.inl y = n' := Option.some.inj h'
      exact .inr rfl
    · exact (Fin.cast rfl a : Fin 0).elim0
    · obtain ⟨m', hm, -⟩ :=
        (namesPEquiv_piece (M := fun _ : Fin 1 => (⊥ : MarkingMatching ρ ρ')) i m n').1 h'
      simp at hm
  innerEnd_mem := by
    intro e v hv
    have key : ∀ (i : Fin 1) (u : ρ.Ring), ρ.IsPoint u → F.piecePoint i u = F.marking.pointOf v →
        v ∈ Set.range (Sum.elim (Sum.inl ∘ (radialCollapse F R).mark) (radialMark F)) := by
      intro i u hu hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hne : ∀ (x : F.marking.InternalMark) (o : Fin b), X x ≠ (C (X o) : F.marking.Ring) :=
        fun x o h => by
          have h' := congrArg (coeff (Finsupp.single x 1)) h
          rw [coeff_X, coeff_C, if_pos rfl,
            if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm] at h'
          exact one_ne_zero h'
      rcases hu with ⟨m, rfl⟩ | ⟨j, rfl⟩
      · rw [F.piecePoint_X] at hx
        rcases v with x | o
        · refine ⟨.inl (R.mark m), congrArg Sum.inl (Eq.trans ?_ (X_injective hx))⟩
          show F.mark (.inr (.inr ⟨0, R.mark.symm (R.mark m)⟩)) = _
          rw [Equiv.symm_apply_apply]
        · exact absurd hx (hne _ o)
      · rw [F.piecePoint_C_X] at hx
        rcases v with x | o
        · exact ⟨.inr j, congrArg Sum.inl (X_injective hx)⟩
        · exact absurd hx (hne _ o)
    rcases e with ⟨⟨w, s⟩, he⟩ | ⟨⟨j, he⟩, q⟩
    · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective w
      exact key i _ (ρ.isPoint_slotVariable _) ((F.slotVariable_crossing i a s).symm.trans hv)
    · obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
      change congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none at he
      rw [congrPEquiv_apply, Option.map_eq_none_iff] at he
      change (if q then (F.marking.arcs.get _).1 else (F.marking.arcs.get _).2) = _ at hv
      rw [F.get_arcEquiv] at hv
      rcases r with ⟨i, a⟩ | z | o
      · cases q
        · exact key i _ (ρ.isPoint_arc a).2 hv
        · exact key i _ (ρ.isPoint_arc a).1 hv
      · exact absurd he (Option.some_ne_none _)
      · exact absurd he (Option.some_ne_none _)
  arcs_iff j j' := by
    refine iff_of_false (fun h => ?_) (by simp)
    have h' := (mem_congrPEquiv _ _ _ _ _).1 h
    simp [arcNamesPEquiv, sumPEquiv, sigmaPEquiv, PEquiv.coe_mk] at h'
  mem_range_arc j j' h := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    obtain ⟨r', rfl⟩ := F'.arcEquiv.surjective j'
    have h' := (mem_congrPEquiv _ _ _ _ _).1 h
    refine iff_of_false (fun ⟨u, hu⟩ => ?_) fun ⟨u, hu⟩ => ?_
    · obtain rfl := F.arcEquiv.injective hu
      simp [arcNamesPEquiv, sumPEquiv, sigmaPEquiv, PEquiv.coe_mk] at h'
    · obtain rfl := F'.arcEquiv.injective hu
      rcases r with ⟨i, a⟩ | z
      · simp [arcNamesPEquiv, sumPEquiv, sigmaPEquiv, PEquiv.coe_mk] at h'
      · simp [arcNamesPEquiv, sumPEquiv, PEquiv.coe_mk] at h'
  arcs_ne_none j hj := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    show congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv r) ≠ none
    rw [congrPEquiv_apply, Ne, Option.map_eq_none_iff]
    rcases r with ⟨i, a⟩ | z | a
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact absurd ⟨R.arc a, by simp [radialCollapse]⟩ hj
    · simp [arcNamesPEquiv, sumPEquiv, PEquiv.coe_mk]
    · exact (Fin.cast rfl a : Fin 0).elim0
  arcs_symm_ne_none j' hj := by
    obtain ⟨r, rfl⟩ := F'.arcEquiv.surjective j'
    show (congrPEquiv F.arcEquiv F'.arcEquiv _).symm (F'.arcEquiv r) ≠ none
    rw [congrPEquiv_symm, congrPEquiv_apply, Ne, Option.map_eq_none_iff]
    rcases r with ⟨i, a⟩ | z | a
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact absurd ⟨R'.arc a, by simp [radialCollapse]⟩ hj
    · exact fun h => Option.some_ne_none _ h
    · exact (Fin.cast rfl a : Fin 0).elim0

end Canon.LinkHomology.KhovanovRozansky.FilledMarking

end
