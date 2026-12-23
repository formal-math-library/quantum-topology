import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReindexedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsideCollapse

/-!
# Cuts with their holes in another order give one replacement

Markings filled along two cuts that differ by the order of the holes, from the same markings of
the pieces, are the same up to the names of marks and arcs: the replacements that matchings of
the pieces give collapse outside onto each other, with nothing to collapse.

## Main definitions

* `FilledMarking.reindexCollapse`, `FilledMarking.reindexOutsideCollapse`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan BarNatan.Smoothing CutMarking UnorientedVirtualTangleDiagram

lemma sigmaPEquiv_congrLeft {ι κ : Type*} {X Y : κ → Type*} (π : ι ≃ κ)
    (f : ∀ j, X j ≃. Y j) (u : Σ i, X (π i)) :
    sigmaPEquiv f (Equiv.sigmaCongrLeft (β := X) π u) =
      (sigmaPEquiv (fun i => f (π i)) u).map (Equiv.sigmaCongrLeft (β := Y) π) := by
  obtain ⟨i, x⟩ := u
  show (f (π i) x).map _ = ((f (π i) x).map _).map _
  cases f (π i) x <;> rfl

namespace FilledMarking

variable {d d₁ : ℕ} {k : Fin d → ℕ} {π : Fin d₁ ≃ Fin d} {A₁ : ArcCode (fun i => k (π i)) 0}
  {A : ArcCode k 0} {h : ArcCode.Reindexing π A₁ A}
  {T T' : ∀ j, VirtualTangleDiagram (k j)} {D D' : LinkDiagram}
  {c₁ : Cut A₁ (fun i => T (π i)) (VirtualTangleDiagram.ofLinkDiagram D)}
  {c₁' : Cut A₁ (fun i => T' (π i)) (VirtualTangleDiagram.ofLinkDiagram D')}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {h₁ : A₁.IsDirected (fun i => (T (π i)).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {h₁' : A₁.IsDirected (fun i => (T' (π i)).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hA' : A.IsDirected (fun i => (T' i).isInward) (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν : ∀ j, Marking (T j)} {ν' : ∀ j, Marking (T' j)}

/-- The name of a mark in the other order of the holes. -/
def reindexName (h : ArcCode.Reindexing π A₁ A) (ν : ∀ j, Marking (T j)) :
    Name A₁ (fun i => ν (π i)) ≃ Name A ν :=
  (Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π).sumCongr
    (h.free.sumCongr (Equiv.sigmaCongrLeft (β := fun j => (ν j).InternalMark) π))

lemma leaves_reindexPoint (z : Point (fun i => k (π i)) 0) :
    leaves (T := fun i => T (π i)) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) =
      leaves (T := T) (VirtualTangleDiagram.ofLinkDiagram D) (.inr (reindexPoint π z)) := by
  rcases z with ⟨i, j⟩ | o
  · rfl
  · exact o.elim0

/-- The name of an arc in the other order of the holes. -/
def reindexArcName (h : ArcCode.Reindexing π A₁ A) (ν : ∀ j, Marking (T j)) :
    ArcName A₁ (VirtualTangleDiagram.ofLinkDiagram D) (fun i => ν (π i)) ≃
      ArcName A (VirtualTangleDiagram.ofLinkDiagram D) ν :=
  (Equiv.sigmaCongrLeft (β := fun j => Fin (ν j).arcs.length) π).sumCongr
    (((reindexPoint π).subtypeEquiv fun z => by rw [leaves_reindexPoint]).sumCongr h.free)

variable (G : FilledMarking c₁ h₁ fun i => ν (π i))
  (G' : FilledMarking c₁' h₁' fun i => ν' (π i))
  (F : FilledMarking c hA ν) (F' : FilledMarking c' hA' ν')

/-- The mark of the same name in the other order. -/
def reindexMark (h : ArcCode.Reindexing π A₁ A) : G.marking.InternalMark ≃ F.marking.InternalMark :=
  G.mark.symm.trans ((reindexName h ν).trans F.mark)

lemma reindexMark_symm_mark (n : Name A₁ fun i => ν (π i)) :
    (reindexMark G F h).symm (F.mark (reindexName h ν n)) = G.mark n :=
  (reindexMark G F h).symm_apply_eq.2 (by simp [reindexMark])

lemma rename_piecePoint_reindex (i : Fin d₁) (q : (ν (π i)).Ring) :
    rename (reindexMark G F h).symm (F.piecePoint (π i) q) = G.piecePoint i q := by
  suffices e : (rename (reindexMark G F h).symm).toRingHom.comp (F.piecePoint (π i)) =
      G.piecePoint i from RingHom.congr_fun e q
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
  · suffices e : ((rename (reindexMark G F h).symm).toRingHom.comp (F.piecePoint (π i))).comp
        MvPolynomial.C = (G.piecePoint i).comp MvPolynomial.C from RingHom.congr_fun e r
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun j => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((((rename (reindexMark G F h).symm).toRingHom.comp (F.piecePoint (π i))).comp
          MvPolynomial.C).comp MvPolynomial.C)
        (((G.piecePoint i).comp MvPolynomial.C).comp MvPolynomial.C)) s
    · show rename (reindexMark G F h).symm (F.piecePoint (π i) (MvPolynomial.C (X j))) =
        G.piecePoint i (MvPolynomial.C (X j))
      rw [piecePoint_C_X, piecePoint_C_X, rename_X]
      exact congrArg X (reindexMark_symm_mark G F (.inl ⟨i, j⟩))
  · show rename (reindexMark G F h).symm (F.piecePoint (π i) (X x)) = G.piecePoint i (X x)
    rw [piecePoint_X, piecePoint_X, rename_X]
    exact congrArg X (reindexMark_symm_mark G F (.inr (.inr ⟨i, x⟩)))

lemma rename_codePoint_reindex (z : Point (fun i => k (π i)) 0) :
    rename (reindexMark G F h).symm (F.codePoint (reindexPoint π z)) = G.codePoint z := by
  rcases z with y | o
  · show rename _ (X (F.mark (reindexName h ν (.inl y)))) = X (G.mark (.inl y))
    rw [rename_X, reindexMark_symm_mark]
  · exact o.elim0

/-- The arc of the same name in the other order. -/
def reindexArc (h : ArcCode.Reindexing π A₁ A) :
    Fin G.marking.arcs.length ≃ Fin F.marking.arcs.length :=
  G.arcEquiv.symm.trans ((reindexArcName h ν).trans F.arcEquiv)

lemma get_reindexArc (j : Fin G.marking.arcs.length) :
    Prod.map (rename (reindexMark G F h).symm) (rename (reindexMark G F h).symm)
      (F.marking.arcs.get (reindexArc G F h j)) = G.marking.arcs.get j := by
  obtain ⟨r, rfl⟩ := G.arcEquiv.surjective j
  rw [G.get_arcEquiv]
  simp only [reindexArc, Equiv.trans_apply, Equiv.symm_apply_apply, F.get_arcEquiv]
  rcases r with ⟨i, a⟩ | z | o
  · exact Prod.ext (rename_piecePoint_reindex G F i _) (rename_piecePoint_reindex G F i _)
  · refine Prod.ext ?_ (rename_codePoint_reindex G F z.1)
    refine Eq.trans ?_ (rename_codePoint_reindex G F (h := h) (A₁.arc z.1))
    exact congrArg (fun w => rename _ (F.codePoint w)) (h.arc_eq z.1).symm
  · have e : rename (reindexMark G F h).symm (X (F.mark (.inr (.inl (h.free o)))) :
        F.marking.Ring) = X (G.mark (.inr (.inl o))) := by
      rw [rename_X]
      exact congrArg X (reindexMark_symm_mark G F (.inr (.inl o)))
    exact Prod.ext e e

variable (hc : Cut.IsReindexing (T := T) h c₁ c) (hT : ∀ j, (T j).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)

include hc hT hD in
lemma toMark_reindexMark_symm (f : Fin D.numFreeCircles) :
    ∃ x, LinkMarking.toMark F.marking x = .inr f ∧
      LinkMarking.toMark G.marking ((reindexMark G F h).symm x) = .inr f := by
  have hx : LinkMarking.toMark F.marking (.inr ⟨f, ⟨0, F.circleMarks_pos f⟩⟩) = .inr f := rfl
  refine ⟨_, hx, ?_⟩
  obtain ⟨n', hn'⟩ := F.mark.surjective (.inr ⟨f, ⟨0, F.circleMarks_pos f⟩⟩)
  obtain ⟨n, rfl⟩ := (reindexName h ν).surjective n'
  rw [← hn', reindexMark_symm_mark]
  -- in a state the circle is a component of no other edge or circle
  let B : ∀ j, Finset (Fin (T j).numCrossings) := fun _ => ∅
  let S := fun j => stateSmoothing (hT j) (B j)
  let τ := fun j => stateComponent (hT j) (B j)
  have hedge : ∀ j p, τ j (.inl ((T j).edge p)) = τ j (.inl p) := fun j =>
    stateComponent_edge (T j) (hT j) (B j)
  have hrim : ∀ j o, τ j (.inl (.inr o)) = endComponent o := fun j o =>
    stateComponent_of_rim (hT j) (B j) (.refl _)
  have hspot : ∀ n, h.fillSpot (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot)
      (nameSpot (A := A₁) (ν := fun i => ν (π i)) n) = nameSpot (reindexName h ν n) := by
    rintro (y | a | p) <;> rfl
  have key₁ := congrArg (Component.map (h.circleEquiv S) (h.matching_eq S))
    (G.fillComponent_nameSpot (fun i => S (π i)) (fun i => τ (π i)) (fun i => hedge (π i))
      (fun i => hrim (π i)) n)
  rw [h.fillComponent_eq S τ, h.fillComponent_eq S τ, hspot,
    F.fillComponent_nameSpot S τ hedge hrim, hn', hc.component_eq _ hT B] at key₁
  have hco := (c.stateComponent_circleEquiv hT hD B _).symm.trans
    ((congrArg (Component.map _ (c.matching_eq hT hD B)) key₁.symm).trans
      (c.stateComponent_circleEquiv hT hD B _))
  generalize G.mark n = m at hco ⊢
  rcases m with ⟨⟨p, hp⟩, q⟩ | ⟨f', q⟩
  · change stateComponent hD _ (Sum.inl p) = stateComponent hD _ (Sum.inr f) at hco
    rw [stateComponent_of_circle hD _ (fun o => o.elim0)] at hco
    exact absurd (circleComponent_injective hco) Sum.inl_ne_inr
  · change stateComponent hD _ (Sum.inr f') = stateComponent hD _ (Sum.inr f) at hco
    exact congrArg Sum.inr (Sum.inr_injective (circleComponent_injective hco))

/-- A marking filled along a cut is one filled along the cut in the other order, renamed. -/
def reindexCollapse : LinkMarking.Collapse G.marking F.marking :=
  LinkMarking.Collapse.ofArcs (reindexMark G F h) (reindexMark G F h).symm (reindexArc G F h)
    (Equiv.symm_apply_apply _)
    (fun y => by
      obtain ⟨x, s⟩ := y
      obtain ⟨⟨i, a⟩, rfl⟩ := c₁.crossing.surjective x
      rw [G.slotVariable_crossing, hc.crossing_eq, F.slotVariable_crossing]
      exact rename_piecePoint_reindex G F i _)
    (Equiv.injective _) (get_reindexArc G F)
    (fun j hj => absurd ((reindexArc G F h).surjective j) hj)
    (toMark_reindexMark_symm G F hc hT hD)

variable (hin : ∀ j, (T' j).isInward = (T j).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  (M : ∀ j, MarkingMatching (ν j) (ν' j))

lemma marks_reindexMark (m : G.marking.InternalMark) :
    (F.lift F' hin hl M).marks (reindexMark G F h m) =
      ((G.lift G' (fun i => hin (π i)) hl fun i => M (π i)).marks m).map (reindexMark G' F' h) := by
  obtain ⟨n, rfl⟩ := G.mark.surjective m
  show congrPEquiv F.mark F'.mark (namesPEquiv M) (F.mark (reindexName h ν (G.mark.symm _))) =
    (congrPEquiv G.mark G'.mark (namesPEquiv _) (G.mark n)).map _
  rw [Equiv.symm_apply_apply, congrPEquiv_apply, congrPEquiv_apply, Option.map_map]
  have e : namesPEquiv M (reindexName h ν n) =
      (namesPEquiv (A := A₁) (ν := fun i => ν (π i)) (ν' := fun i => ν' (π i))
        (fun i => M (π i)) n).map (reindexName h ν') := by
    rcases n with y | a | p
    · rfl
    · rfl
    · show Option.map Sum.inr (Option.map Sum.inr
        ((sigmaPEquiv fun j => (M j).marks) (Equiv.sigmaCongrLeft π p))) = _
      rw [sigmaPEquiv_congrLeft π (fun j => (M j).marks) p]
      simp only [namesPEquiv, sumPEquiv, PEquiv.coe_mk, Sum.elim_inr, Option.map_map]
      rfl
  rw [e, Option.map_map]
  refine congrArg (fun g => Option.map g _) (funext fun n' => ?_)
  simp [reindexMark]

lemma arcs_reindexArc (j : Fin G.marking.arcs.length) :
    (F.lift F' hin hl M).arcs (reindexArc G F h j) =
      ((G.lift G' (fun i => hin (π i)) hl fun i => M (π i)).arcs j).map (reindexArc G' F' h) := by
  obtain ⟨r, rfl⟩ := G.arcEquiv.surjective j
  show congrPEquiv F.arcEquiv F'.arcEquiv (arcNamesPEquiv hin hl M)
      (F.arcEquiv (reindexArcName h ν (G.arcEquiv.symm _))) =
    (congrPEquiv G.arcEquiv G'.arcEquiv (arcNamesPEquiv _ hl _) (G.arcEquiv r)).map _
  rw [Equiv.symm_apply_apply, congrPEquiv_apply, congrPEquiv_apply, Option.map_map]
  have e : arcNamesPEquiv hin hl M (reindexArcName h ν r) =
      (arcNamesPEquiv (fun i => hin (π i)) hl (fun i => M (π i)) r).map (reindexArcName h ν') := by
    rcases r with p | z | o
    · show ((sigmaPEquiv fun j => (M j).arcs) (Equiv.sigmaCongrLeft π p)).map _ = _
      rw [sigmaPEquiv_congrLeft π (fun j => (M j).arcs) p]
      simp only [arcNamesPEquiv, sumPEquiv, PEquiv.coe_mk, Sum.elim_inl, Option.map_map]
      rfl
    · rfl
    · rfl
  rw [e, Option.map_map]
  refine congrArg (fun g => Option.map g _) (funext fun r' => ?_)
  simp [reindexArc]

variable (hc' : Cut.IsReindexing (T := T') h c₁' c') (hT' : ∀ j, (T' j).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- The replacement along cuts with the holes in another order collapses outside onto that in
the first order. -/
def reindexOutsideCollapse :
    DiagramMatching.OutsideCollapse
      ((G.lift G' (fun i => hin (π i)) hl fun i => M (π i)).toReplacement G.circleMarks_pos
        G'.circleMarks_pos)
      ((F.lift F' hin hl M).toReplacement F.circleMarks_pos F'.circleMarks_pos) where
  left := reindexCollapse G F hc hT hD
  right := reindexCollapse G' F' hc' hT' hD'
  crossings_eq := by
    refine PEquiv.ext fun x => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := c₁.crossing.surjective x
    show congrPEquiv c₁.crossing c₁'.crossing _ (c₁.crossing ⟨i, a⟩) =
      congrPEquiv c.crossing c'.crossing _ (c₁.crossing ⟨i, a⟩)
    rw [congrPEquiv_apply, hc.crossing_eq, congrPEquiv_apply]
    simp only [sigmaPEquiv, PEquiv.coe_mk, Option.map_map]
    exact congrArg (fun f => Option.map f _) (funext fun a' => hc'.crossing_eq i a')
  marks_iff m m' := by
    show reindexMark G' F' h m' ∈ (F.lift F' hin hl M).marks (reindexMark G F h m) ↔ _
    refine (Iff.of_eq (congrArg (fun o => reindexMark G' F' h m' ∈ o)
      (marks_reindexMark G G' F F' hin hl M m))).trans ?_
    rw [Option.mem_def, Option.map_eq_some_iff]
    exact ⟨fun ⟨u, hu, e⟩ => (reindexMark G' F' h).injective e ▸ hu, fun hu => ⟨m', hu, rfl⟩⟩
  retract_mem x x' hx := by
    obtain ⟨m, rfl⟩ := (reindexMark G F h).surjective x
    change x' ∈ (F.lift F' hin hl M).marks (reindexMark G F h m) at hx
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1
      ((marks_reindexMark G G' F F' hin hl M m).symm.trans hx)
    exact (congrArg₂
      (fun a b => b ∈ (G.lift G' (fun i => hin (π i)) hl fun i => M (π i)).marks a)
      ((reindexMark G F h).symm_apply_apply m) ((reindexMark G' F' h).symm_apply_apply m')).mpr hm'
  isBoundary_mem x _ := (reindexMark G F h).surjective x
  arcs_iff j j' := by
    show reindexArc G' F' h j' ∈ (F.lift F' hin hl M).arcs (reindexArc G F h j) ↔ _
    refine (Iff.of_eq (congrArg (fun o => reindexArc G' F' h j' ∈ o)
      (arcs_reindexArc G G' F F' hin hl M j))).trans ?_
    rw [Option.mem_def, Option.map_eq_some_iff]
    exact ⟨fun ⟨u, hu, e⟩ => (reindexArc G' F' h).injective e ▸ hu, fun hu => ⟨j', hu, rfl⟩⟩
  mem_range_arc j j' _ :=
    iff_of_true ((reindexArc G F h).surjective j) ((reindexArc G' F' h).surjective j')
  arcs_ne_none j hj := absurd ((reindexArc G F h).surjective j) hj
  arcs_symm_ne_none j hj := absurd ((reindexArc G' F' h).surjective j) hj

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky

end
