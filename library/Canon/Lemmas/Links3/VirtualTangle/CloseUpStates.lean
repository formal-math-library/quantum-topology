/-
The closed curves of the states of a closed up virtual tangle diagram.
-/
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.StateCircles.Basic
import Canon.Published3.VirtualTangle.CloseUp
import Canon.Published3.VirtualTangle.StateWeight

/-!
# The states of a closed up virtual tangle diagram

When the ends of a virtual tangle diagram are joined in pairs outside it, the closed curves of a
state of the closed diagram can be counted in the tangle diagram itself: they are the classes of the
ends of its arcs under going along an arc, along the smoothing of a crossing and along an arc
outside.

## Main results

* `Published3.VirtualTangleDiagram.loops_resolution_closeUp`: the number of closed curves.
* `Published3.VirtualTangleDiagram.sum_stateWeight_closeUp`: the state sum of the closed diagram.
-/

namespace BarNatan.ArcDiagram

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
  {μ : ∀ i, κ i → Type*} {ms : ∀ i j, μ i j → ℕ} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]

set_option synthInstance.maxSize 1024 in
/-- The closed curves that arise when diagrams are placed into holes in two stages are the closed
curves through both seams. -/
theorem card_substLoop_add (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    Fintype.card (SubstLoop D E) + Fintype.card (SubstLoop (D.subst E) fun p => F p.1 p.2) =
      Fintype.card (ClosedCurve (assocArc_involutive D E F)
        (isSeamContraction_assocOuterIncl D E F).seam_involutive) := by
  have h := card_closedCurve_eq_sum (Y := fun _ : Unit => SubstEnd ι ks k κ ls)
    (c := fun _ => substArc D E) (d := fun _ => substSeam) (j := fun _ => Sum.inl)
    (fun _ => substArc_involutive D E) (fun _ => substSeam_involutive)
    (assocArc_involutive D E F) assocOuterSeam_involutive
    (by
      rintro ⟨⟨⟩, y⟩ ⟨⟨⟩, y'⟩ h
      cases h
      rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      rintro (u | v) h
      · exact absurd rfl (h () u)
      · rfl)
  rw [Fintype.sum_unique] at h
  exact ((isSeamContraction_assocOuterIncl D E F).card_closedCurve.trans
    (congrArg (· + _) h)).symm

end BarNatan.ArcDiagram

namespace Published3.VirtualTangleDiagram

open BarNatan BarNatan.ArcDiagram StateCircles

variable {k : ℕ} (D : VirtualTangleDiagram k) {b : Fin k → Fin k} (hb : ∀ q, b (b q) = q)
  (hb' : ∀ q, b q ≠ q)

/-- The marked points of the arcs outside a diagram, of its arcs and of the smoothings of its
crossings. -/
abbrev ClosedStateEnd : Type :=
  AssocEnd (Fin 1) (fun _ => k) 0 (fun _ => Fin D.numCrossings) (fun _ _ => 4)
    (fun _ _ => Fin 0) fun _ _ i => i.elim0

/-- The end of an arc of the diagram at a marked point. -/
def closedSeamEnd : D.ClosedStateEnd → ArcEnd (Fin D.numCrossings) (fun _ => 4) k
  | Sum.inl (Sum.inl (Sum.inl q)) => q.elim0
  | Sum.inl (Sum.inl (Sum.inr ⟨_, q⟩)) => Sum.inl q
  | Sum.inl (Sum.inr ⟨_, x⟩) => x
  | Sum.inr ⟨⟨_, c⟩, Sum.inl p⟩ => Sum.inr ⟨c, p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- The two sides of a point of a seam are the same end of an arc. -/
theorem closedSeamEnd_assocSeam (z : D.ClosedStateEnd) :
    D.closedSeamEnd (assocSeam z) = D.closedSeamEnd z := by
  rcases z with ((q | ⟨i, q⟩) | ⟨i, (q | ⟨c, p⟩)⟩) | ⟨⟨i, c⟩, (p | y)⟩
  exacts [q.elim0, rfl, rfl, rfl, rfl, y.1.elim0]

/-- Every marked point lies on a seam. -/
theorem assocSeam_ne (z : D.ClosedStateEnd) : assocSeam z ≠ z := by
  rcases z with ((q | ⟨i, q⟩) | ⟨i, (q | ⟨c, p⟩)⟩) | ⟨⟨i, c⟩, (p | y)⟩
  exacts [q.elim0, nofun, nofun, nofun, nofun, y.1.elim0]

/-- Two marked points lie on one closed curve exactly when the ends of arcs there lie on one
circle. -/
theorem eqvGen_closedSeamEnd_iff (S : ∀ _ : Fin 1, Fin D.numCrossings → Smoothing 4)
    (z z' : D.ClosedStateEnd) :
    Relation.EqvGen (fun u v => v = assocArc (outerArcs b hb hb') (fun _ => D.arcs)
        (fun i c => (S i c).toArcDiagram) u ∨ v = assocSeam u) z z' ↔
      circleSetoid D.arcs.pair (Sum.map b (Sigma.map id fun c => (S 0 c).pair))
        (D.closedSeamEnd z) (D.closedSeamEnd z') := by
  constructor
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with ((q | ⟨i, q⟩) | ⟨i, x⟩) | ⟨⟨i, c⟩, (p | y)⟩
        · exact q.elim0
        · exact .rel _ _ (.inr rfl)
        · exact .rel _ _ (.inl rfl)
        · obtain rfl := Subsingleton.elim i 0
          exact .rel _ _ (.inr rfl)
        · exact y.1.elim0
      · rw [closedSeamEnd_assocSeam]
  · set R := fun u v : D.ClosedStateEnd => v = assocArc (outerArcs b hb hb') (fun _ => D.arcs)
      (fun i c => (S i c).toArcDiagram) u ∨ v = assocSeam u
    have hseam (z : D.ClosedStateEnd) :
        Relation.EqvGen R z (Sum.inl (Sum.inr ⟨0, D.closedSeamEnd z⟩)) := by
      rcases z with ((q | ⟨i, q⟩) | ⟨i, x⟩) | ⟨⟨i, c⟩, (p | y)⟩
      · exact q.elim0
      · obtain rfl := Subsingleton.elim i 0
        exact .rel _ _ (.inr rfl)
      · obtain rfl := Subsingleton.elim i 0
        exact .refl _
      · obtain rfl := Subsingleton.elim i 0
        exact .rel _ _ (.inr rfl)
      · exact y.1.elim0
    have step (u : D.ClosedStateEnd) {x y} (hx : D.closedSeamEnd u = x)
        (hy : D.closedSeamEnd (assocArc (outerArcs b hb hb') (fun _ => D.arcs)
          (fun i c => (S i c).toArcDiagram) u) = y) :
        Relation.EqvGen R (Sum.inl (Sum.inr ⟨0, x⟩)) (Sum.inl (Sum.inr ⟨0, y⟩)) :=
      hx ▸ hy ▸ .trans _ _ _ (.symm _ _ (hseam u)) (.trans _ _ _ (.rel _ _ (.inl rfl)) (hseam _))
    have key (x y) (h : circleSetoid D.arcs.pair
        (Sum.map b (Sigma.map id fun c => (S 0 c).pair)) x y) :
        Relation.EqvGen R (Sum.inl (Sum.inr ⟨0, x⟩)) (Sum.inl (Sum.inr ⟨0, y⟩)) := by
      induction h with
      | refl => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      | rel x y h =>
        rcases h with rfl | rfl
        · exact step (Sum.inl (Sum.inr ⟨0, x⟩)) rfl rfl
        · rcases x with q | ⟨c, p⟩
          · exact step (Sum.inl (Sum.inl (Sum.inr ⟨0, q⟩))) rfl rfl
          · exact step (Sum.inr ⟨⟨0, c⟩, Sum.inl p⟩) rfl rfl
    exact fun h => (hseam z).trans _ _ _ ((key _ _ h).trans _ _ _ (hseam z').symm)

set_option synthInstance.maxSize 1024 in
/-- **The closed curves of a state of a closed up diagram** are the closed curves of the diagram
without crossings, and the circles made of its arcs, the smoothings and the arcs outside. -/
theorem loops_resolution_closeUp (s : Fin D.numCrossings → Bool) :
    ((D.closeUp b hb hb').resolution fun c => s (finSigmaFinEquiv.symm c).2).loops =
      D.arcs.loops + numCircles D.arcs.pair (Sum.map b (Sigma.map id fun c =>
        (crossingSmoothing (D.oddOver c) (s c)).pair)) := by
  let S (_ : Fin 1) (c : Fin D.numCrossings) : Smoothing 4 := crossingSmoothing (D.oddOver c) (s c)
  let F (i : Fin 1) (c : Fin D.numCrossings) : ArcDiagram (Fin 0) (fun i => i.elim0) 4 :=
    (S i c).toArcDiagram
  let P := (outerArcs b hb hb').subst fun _ => D.arcs
  have h1 : ((D.closeUp b hb hb').resolution fun c => s (finSigmaFinEquiv.symm c).2) =
      (P.subst fun x => F x.1 x.2).reindex (Equiv.sigmaCongrLeft' finSigmaFinEquiv) :=
    (reindex_subst (finSigmaFinEquiv (n := fun _ : Fin 1 => D.numCrossings)) P
      fun x => F x.1 x.2:)
  have hF : ∑ x : Σ _ : Fin 1, Fin D.numCrossings, (F x.1 x.2).loops = 0 :=
    Finset.sum_eq_zero fun _ _ => Fintype.card_fin 0
  have h2 := card_substLoop_add (outerArcs b hb hb') (fun _ => D.arcs) F
  have hc := isSeamContraction_assocOuterIncl (outerArcs b hb hb') (fun _ => D.arcs) F
  have hr (z z') : curveSetoid hc.arc_involutive hc.seam_involutive z z' ↔
      circleSetoid D.arcs.pair (Sum.map b (Sigma.map id fun c => (S 0 c).pair))
        (D.closedSeamEnd z) (D.closedSeamEnd z') :=
    (curveSetoid_iff_eqvGen _ _ z z').trans (D.eqvGen_closedSeamEnd_iff hb hb' S z z')
  have h3 : Fintype.card (ClosedCurve hc.arc_involutive hc.seam_involutive) =
      numCircles D.arcs.pair (Sum.map b (Sigma.map id fun c => (S 0 c).pair)) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun c x _ => D.assocSeam_ne x).trans
      (Equiv.ofBijective (Quotient.map' D.closedSeamEnd fun z z' h => (hr z z').1 h) ⟨?_, ?_⟩))
    · rintro ⟨z⟩ ⟨z'⟩ h
      exact Quotient.sound ((hr z z').2 (Quotient.exact h))
    · rintro ⟨x⟩
      exact ⟨Quotient.mk _ (Sum.inl (Sum.inr ⟨0, x⟩)), rfl⟩
  have h4 : (P.subst fun x => F x.1 x.2).loops = 0 + ∑ _ : Fin 1, D.arcs.loops +
      Fintype.card (SubstLoop (outerArcs b hb hb') fun _ => D.arcs) +
      ∑ x : Σ _ : Fin 1, Fin D.numCrossings, (F x.1 x.2).loops + Fintype.card
        (SubstLoop ((outerArcs b hb hb').subst fun _ => D.arcs) fun x => F x.1 x.2) := rfl
  rw [hF, Fintype.sum_unique] at h4
  refine (congrArg ArcDiagram.loops h1).trans (h4.trans ?_)
  change _ = D.arcs.loops + numCircles D.arcs.pair
    (Sum.map b (Sigma.map id fun c => (S 0 c).pair))
  omega

/-- **The state sum of a closed up diagram**, computed in the tangle diagram. -/
theorem sum_stateWeight_closeUp {R : Type*} [CommSemiring R] (u v δ : R) :
    ∑ s, (D.closeUp b hb hb').stateWeight u v δ s =
      ∑ s : Fin D.numCrossings → Bool, u ^ (Finset.univ.filter fun c => s c = false).card *
        v ^ (Finset.univ.filter fun c => s c = true).card * δ ^ (D.arcs.loops +
          numCircles D.arcs.pair (Sum.map b (Sigma.map id fun c =>
            (crossingSmoothing (D.oddOver c) (s c)).pair))) := by
  let e : Fin (D.closeUp b hb hb').numCrossings ≃ Fin D.numCrossings :=
    finSigmaFinEquiv.symm.trans ((Equiv.sigmaEquivProd (Fin 1) _).trans (Equiv.uniqueProd _ _))
  have hcard (s : Fin D.numCrossings → Bool) (a : Bool) :
      (Finset.univ.filter fun c => s (e c) = a).card =
        (Finset.univ.filter fun c => s c = a).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  refine (((e.arrowCongr (Equiv.refl Bool)).symm.sum_comp _).symm.trans
    (Finset.sum_congr rfl fun s _ => ?_))
  have h1 : (e.arrowCongr (Equiv.refl Bool)).symm s = fun c => s (e c) := rfl
  have h2 : ((D.closeUp b hb hb').resolution fun c => s (e c)).loops = _ :=
    D.loops_resolution_closeUp hb hb' s
  rw [h1, stateWeight, hcard, hcard, h2]

end Published3.VirtualTangleDiagram
