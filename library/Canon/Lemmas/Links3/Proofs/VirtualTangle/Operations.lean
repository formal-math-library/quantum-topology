import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Lemmas.Links3.VirtualTangle.PlaneSum

/-!
# Operations on the codes of virtual tangle diagrams

The codes `Canon.UnorientedVirtualTangleDiagram b` are put side by side, added and turned, and their
last two ends are joined. These are the official operations on virtual tangle diagrams: the passage
`ofCode` from codes to official diagrams carries each operation to the official one. It carries the
codes of the tangles `0` and `∞` and of the integer tangles to the official tangles.

## Main results

* `Published3.Links.VirtualTangleCode.ofCode_juxtapose`, `ofCode_joinLastEnds`, `ofCode_sum`
* `Published3.Links.VirtualTangleCode.ofCode_quarterTurn`, `ofCode_quarterTurnBack`
* `Published3.Links.VirtualTangleCode.ofCode_zeroTangle`, `ofCode_inftyTangle`
* `Published3.Links.VirtualTangleCode.isIso_ofCode_integerTangle`
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan VirtualTangleDiagram
open Canon.UnorientedVirtualTangleDiagram (band band_succ edge_singleCrossing_zero_ne isIso_iff
  juxtaposeEquiv keepEnds keepEnds_edge_joinLastEnds_eq_detach placeEquiv renumberEnds_equiv_refl)

variable {b b' : ℕ}

/-- A record in which the odd strand is always the upper one is the record of a code if its arcs and
closed curves are those of the code. -/
theorem ofCode_eq {D : Canon.UnorientedVirtualTangleDiagram b}
    {A : ArcDiagram (Fin D.numCrossings) (fun _ => 4) b} {o : Fin D.numCrossings → Bool}
    (hp : ∀ x, (ofCode D).arcs.pair x = A.pair x) (hl : D.numFreeCircles = A.loops)
    (ho : ∀ c, o c = true) : ofCode D = ⟨D.numCrossings, A, o⟩ :=
  congrArg₂ (VirtualTangleDiagram.mk D.numCrossings) (ArcDiagram.ext hp hl)
    (funext fun c => (ho c).symm)

/-- Renumbering the ends is the same for codes and for diagrams. -/
theorem ofCode_renumberEnds (D : Canon.UnorientedVirtualTangleDiagram b) (e : Fin b ≃ Fin b') :
    ofCode (D.renumberEnds e) = (ofCode D).renumber e := by
  refine ofCode_eq (fun x => ?_) rfl fun _ => rfl
  obtain ⟨y, rfl⟩ := (slotEquiv _ b').surjective x
  have h₁ : ∀ z, Sum.map e id (slotEquiv D.numCrossings b z) = slotEquiv _ b' (Sum.map id e z) := by
    rintro (_ | _) <;> rfl
  have h₂ : Sum.map e.symm id (slotEquiv D.numCrossings b' y) =
      slotEquiv _ b (Sum.map id e.symm y) := by
    rcases y with _ | _ <;> rfl
  refine (pair_slotEquiv _ y).trans ((h₁ _).symm.trans (congrArg (Sum.map e id) ?_))
  exact (pair_slotEquiv D _).symm.trans (congrArg (ofCode D).arcs.pair h₂.symm)

/-- **Diagrams side by side.** The code of two diagrams drawn apart is the code of the official
diagram that has the two diagrams side by side. -/
theorem ofCode_juxtapose (D : Canon.UnorientedVirtualTangleDiagram b)
    (E : Canon.UnorientedVirtualTangleDiagram b') :
    ofCode (D.juxtapose E) = (ofCode D).juxtapose (ofCode E) := by
  have h : ∀ u, juxtaposeEnd D.numCrossings E.numCrossings b b'
      (Sum.map (slotEquiv _ b) (slotEquiv _ b') u) =
        slotEquiv _ (b + b') (juxtaposeEquiv _ _ b b' u) := by
    rintro ((_ | _) | (_ | _)) <;> rfl
  refine ofCode_eq (fun x => ?_) rfl fun c => ?_
  · obtain ⟨y, rfl⟩ := (slotEquiv _ (b + b')).surjective x
    obtain ⟨u, rfl⟩ := (juxtaposeEquiv _ _ b b').surjective y
    have h₁ : (D.juxtapose E).edge (juxtaposeEquiv _ _ b b' u) =
        juxtaposeEquiv _ _ b b' (Sum.map D.edge E.edge u) :=
      congrArg (fun v => juxtaposeEquiv _ _ b b' (Sum.map D.edge E.edge v))
        (Equiv.symm_apply_apply _ u)
    refine (pair_slotEquiv _ _).trans ((congrArg (slotEquiv _ _) h₁).trans ((h _).symm.trans ?_))
    refine congrArg (juxtaposeEnd _ _ b b') (Eq.trans ?_ (congrArg (Sum.map (ofCode D).arcs.pair
      (ofCode E).arcs.pair) ((Equiv.symm_apply_eq _).2 (h u).symm).symm))
    rcases u with u | u
    · exact congrArg Sum.inl (pair_slotEquiv D u).symm
    · exact congrArg Sum.inr (pair_slotEquiv E u).symm
  · exact Fin.addCases (motive := fun c => Fin.append (fun _ => true) (fun _ => true) c = true)
      (fun _ => by simp) (fun _ => by simp) c

/-- **Joining the last two ends** by an arc outside is the same for codes and for diagrams, and so
is the number of closed curves that this creates. -/
theorem ofCode_joinLastEnds (D : Canon.UnorientedVirtualTangleDiagram (b + 2)) :
    ofCode D.joinLastEnds = (ofCode D).joinLastEnds := by
  have h : ∀ y, joinIncl D.numCrossings b (slotEquiv _ b y) =
      slotEquiv _ (b + 2) (keepEnds _ y) := by
    rintro (_ | _) <;> rfl
  refine ofCode_eq (fun x => ?_) ?_ fun _ => rfl
  · obtain ⟨y, rfl⟩ := (slotEquiv _ b).surjective x
    refine joinIncl_injective _ _ (Eq.trans ?_ (joinIncl_pair (ofCode D) _).symm)
    refine (congrArg (joinIncl _ _) (pair_slotEquiv _ y)).trans ((h _).trans ?_)
    refine (congrArg (slotEquiv _ _) (keepEnds_edge_joinLastEnds_eq_detach D y)).trans ?_
    exact (map_detach (slotEquiv _ _).injective (fun z => (pair_slotEquiv D z).symm) _ _ _).trans
      (congrArg (Diagram.detach _ _ _) (h y).symm)
  · refine congrArg (D.numFreeCircles + ·) (if_congr ?_ rfl rfl)
    refine (slotEquiv _ _).injective.eq_iff.symm.trans (Eq.congr_left ?_)
    exact (pair_slotEquiv D _).symm

/-- **The sum** of two codes with four ends is the code of the official sum of their diagrams. -/
theorem ofCode_sum (T S : Canon.UnorientedVirtualTangleDiagram 4) :
    ofCode (T.sum S) = (ofCode T).sum (ofCode S) :=
  (ofCode_joinLastEnds _).trans (congrArg joinLastEnds ((ofCode_joinLastEnds _).trans
    (congrArg joinLastEnds ((ofCode_renumberEnds _ _).trans
      (congrArg (renumber sumEnds) (ofCode_juxtapose T S))))))

/-- **The quarter turn** anticlockwise is the official one. -/
theorem ofCode_quarterTurn (T : Canon.UnorientedVirtualTangleDiagram 4) :
    ofCode T.quarterTurn = quarterTurn (ofCode T) :=
  (ofCode_renumberEnds T _).trans
    (congrArg (renumber · (ofCode T)) (Equiv.ext (by decide) : Equiv.addRight 1 = finRotate 4))

/-- **The quarter turn clockwise** is the inverse of the official quarter turn. -/
theorem ofCode_quarterTurnBack (T : Canon.UnorientedVirtualTangleDiagram 4) :
    ofCode T.quarterTurnBack = quarterTurn.symm (ofCode T) :=
  (ofCode_renumberEnds T _).trans (congrArg (renumber · (ofCode T))
    (Equiv.ext (by decide) : Equiv.addRight (-1) = (finRotate 4).symm))

/-- **The tangle `0`**: the code of two horizontal arcs is the code of the official zero tangle. -/
theorem ofCode_zeroTangle :
    ofCode Canon.UnorientedVirtualTangleDiagram.zeroTangle = zeroTangle := by
  refine ofCode_eq ?_ rfl fun c => c.elim0
  rintro (i | ⟨c, -⟩)
  · fin_cases i <;> rfl
  · exact c.elim0

/-- **The tangle `∞`**: the code of two vertical arcs is the code of the official infinity
tangle. -/
theorem ofCode_inftyTangle :
    ofCode Canon.UnorientedVirtualTangleDiagram.inftyTangle = inftyTangle := by
  refine ofCode_eq ?_ rfl fun c => c.elim0
  rintro (i | ⟨c, -⟩)
  · fin_cases i <;> rfl
  · exact c.elim0

/-- A code that is read from a plane tangle diagram, up to a renumbering of the crossings, is a code
of the official virtual tangle diagram that belongs to the plane diagram. -/
theorem isIso_ofCode_ofPlane {U : Canon.UnorientedVirtualTangleDiagram (b + b')}
    {T : TangleB.PD b b'} (h : U.IsIso T.toUnoriented) : (ofCode U).IsIso (ofPlane T) := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  have hr : ∀ y, TangleDiagram.relabel e
      (fun c => (if r c then 2 else 0) + if T.oddOver (e c) then 0 else 1) (slotEquiv _ _ y) =
        planeEnd _ b b' (T.placeMap (placeEquiv (D' := T.toUnoriented) e r y)) := by
    rintro (⟨c, s⟩ | i)
    · exact congrArg (fun t => Sum.inr (Sigma.mk (β := fun _ => Fin 4) (e c) t))
        (add_assoc s _ _).symm
    · exact congrArg Sum.inl (Equiv.apply_symm_apply _ i).symm
  refine ⟨hfree, e, fun c => (if r c then 2 else 0) + if T.oddOver (e c) then 0 else 1,
    fun x => ?_, fun c => ?_⟩
  · obtain ⟨y, rfl⟩ := (slotEquiv _ _).surjective x
    refine (congrArg (ofPlane T).arcs.pair (hr y)).trans (Eq.trans ?_
      (congrArg (TangleDiagram.relabel e _) (pair_slotEquiv U y)).symm)
    refine Eq.trans (congrArg (planeEnd _ b b') ?_) (hr _).symm
    refine (congrArg T.edge (Equiv.symm_apply_apply _ _)).trans ?_
    exact (T.placeMap_edge_toUnoriented _).symm.trans (congrArg T.placeMap (hedge y).symm)
  · have key : ∀ a o : Bool, o = (true != decide
        ((if a then 2 else 0) + (if o then 0 else 1) = (1 : Fin 4) ∨
          (if a then 2 else 0) + (if o then 0 else 1) = (3 : Fin 4))) := by decide
    exact key (r c) (T.oddOver (e c))

/-- The code of two horizontal arcs is read from a plane diagram. -/
theorem isIso_zeroTangle :
    Canon.UnorientedVirtualTangleDiagram.zeroTangle.IsIso Diagram.zeroTangle.toUnoriented :=
  ⟨rfl, Equiv.refl _, fun _ => false, by decide⟩

/-- The code of a horizontal row of crossings is read from a plane diagram. -/
theorem isIso_band (p : Bool) : ∀ n, (band p n).IsIso
    ((Diagram.hTwist p)^[n] Diagram.zeroTangle).toUnoriented
  | 0 => isIso_zeroTangle
  | n + 1 => by
    have h := Diagram.isIso_sum_singleCrossing_hTwist ((Diagram.hTwist p)^[n] Diagram.zeroTangle) p
    rw [renumberEnds_equiv_refl, renumberEnds_equiv_refl] at h
    rw [band_succ, Function.iterate_succ_apply']
    exact ((isIso_band p n).sum_left (edge_singleCrossing_zero_ne p)).trans h

/-- **Integer tangles.** For every integer `a` the code of the integer tangle `a` is a code of the
official integer tangle `a`. -/
theorem isIso_ofCode_integerTangle (a : ℤ) :
    (ofCode (Canon.UnorientedVirtualTangleDiagram.integerTangle a)).IsIso (integerTangle a) :=
  isIso_ofCode_ofPlane (b := 2) (b' := 2) (isIso_band (decide (0 < a)) a.natAbs)

end Published3.Links.VirtualTangleCode
