import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.Lemmas.Knot.Cable.Symmetry
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# A diagram drawn apart inside another

`Part U D ι` says that the crossings `ι c` of `U` carry a copy of `D` which no strand leaves.
Such a part keeps components, first returns and therefore cables.
-/

namespace Canon

/-- Two points of a set closed under two involutions and embedded by an injection commuting with
them are related only if their preimages are. -/
theorem generatedSetoid_of_map {α β : Type*} {f g : α → α} {f' g' : β → β}
    (hf : Function.Involutive f') (hg : Function.Involutive g') {φ : α → β}
    (hφ : Function.Injective φ) (hff : ∀ x, φ (f x) = f' (φ x)) (hgg : ∀ x, φ (g x) = g' (φ x))
    (hf₀ : Function.Involutive f) (hg₀ : Function.Involutive g)
    {x y : α} (h : generatedSetoid f' g' (φ x) (φ y)) : generatedSetoid f g x y := by
  suffices H : ∀ a b, generatedSetoid f' g' a b →
      (∀ u, φ u = a → ∃ v, φ v = b ∧ generatedSetoid f g u v) ∧
      ∀ v, φ v = b → ∃ u, φ u = a ∧ generatedSetoid f g u v by
    obtain ⟨v, hv, huv⟩ := (H _ _ h).1 x rfl
    rwa [hφ hv] at huv
  intro a b hab
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · refine ⟨fun u hu => ⟨f u, by rw [hff, hu], .rel _ _ (Or.inl rfl)⟩, fun v hv =>
        ⟨f v, by rw [hff, hv, hf], .rel _ _ (Or.inl (hf₀ v))⟩⟩
    · refine ⟨fun u hu => ⟨g u, by rw [hgg, hu], .rel _ _ (Or.inr rfl)⟩, fun v hv =>
        ⟨g v, by rw [hgg, hv, hg], .rel _ _ (Or.inr (hg₀ v))⟩⟩
  | refl a => exact ⟨fun u hu => ⟨u, hu, .refl u⟩, fun u hu => ⟨u, hu, .refl u⟩⟩
  | symm a b _ ih =>
    exact ⟨fun u hu => let ⟨v, hv, r⟩ := ih.2 u hu; ⟨v, hv, .symm _ _ r⟩,
      fun u hu => let ⟨v, hv, r⟩ := ih.1 u hu; ⟨v, hv, .symm _ _ r⟩⟩
  | trans a b c _ _ i j =>
    exact ⟨fun u hu => let ⟨v, hv, r⟩ := i.1 u hu; let ⟨w, hw, r'⟩ := j.1 v hv
        ⟨w, hw, .trans _ _ _ r r'⟩,
      fun w hw => let ⟨v, hv, r'⟩ := j.2 w hw; let ⟨u, hu, r⟩ := i.2 v hv
        ⟨u, hu, .trans _ _ _ r r'⟩⟩

namespace LinkDiagram

/-- The crossings in the range of `ι` carry a copy of `D`, with the same signs and the same
order of the visits. -/
structure Part (U D : LinkDiagram) (ι : Fin D.numCrossings → Fin U.numCrossings) : Prop where
  injective : Function.Injective ι
  isPositive_eq : ∀ c, U.isPositive (ι c) = D.isPositive c
  nextVisit_eq : ∀ v : Fin D.numCrossings × Bool,
    U.nextVisit (ι v.1, v.2) = (ι (D.nextVisit v).1, (D.nextVisit v).2)

namespace Part

variable {U D : LinkDiagram} {ι : Fin D.numCrossings → Fin U.numCrossings} (h : Part U D ι)

include h

/-- Iterates of the order of the visits are copied. -/
theorem iterate_nextVisit (k : ℕ) (v : Fin D.numCrossings × Bool) :
    U.nextVisit^[k] (ι v.1, v.2) = ((ι (D.nextVisit^[k] v).1), (D.nextVisit^[k] v).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h.nextVisit_eq, ← Function.iterate_succ_apply' D.nextVisit]

/-- The edges of a part are those of the diagram. -/
theorem edge_map (x : Fin D.numCrossings × Fin 4) :
    U.edge (ι x.1, x.2) = (ι (D.edge x).1, (D.edge x).2) := by
  have hs : ∀ y : Fin D.numCrossings × Fin 4, slotEquiv U.isPositive (ι y.1, y.2) =
      ((ι (slotEquiv D.isPositive y).1.1, (slotEquiv D.isPositive y).1.2),
        (slotEquiv D.isPositive y).2) := fun y => by
    simp [slotEquiv, h.isPositive_eq]
  refine (slotEquiv U.isPositive).injective ?_
  rw [slotEquiv_edge, hs, hs, slotEquiv_edge]
  generalize slotEquiv D.isPositive x = e
  obtain ⟨v, o⟩ := e
  cases o
  · simp only [endSwap, Equiv.coe_fn_mk, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
    rw [Equiv.symm_apply_eq, h.nextVisit_eq, Equiv.apply_symm_apply]
  · simp only [endSwap, Equiv.coe_fn_mk, if_true, Prod.mk.injEq, and_true]
    rw [h.nextVisit_eq]

/-- Slots lie on one component of a part exactly when their copies do. -/
theorem componentOf_eq_iff (x y : Fin D.numCrossings × Fin 4) :
    U.componentOf (ι x.1, x.2) = U.componentOf (ι y.1, y.2) ↔
      D.componentOf x = D.componentOf y := by
  rw [U.componentOf_eq_iff, D.componentOf_eq_iff]
  let φ : Fin D.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4 := Prod.map ι id
  have hff : ∀ x, φ (D.edge x) = U.edge (φ x) := fun x => (h.edge_map x).symm
  have hgg : ∀ x, φ (D.opposite x) = U.opposite (φ x) := fun _ => rfl
  constructor
  · exact generatedSetoid_of_map U.edge_edge U.opposite_involutive
      (h.injective.prodMap Function.injective_id) hff hgg D.edge_edge D.opposite_involutive
  · intro hxy
    refine generatedSetoid_map φ (fun z => .rel _ _ (Or.inl ?_)) (fun z => .rel _ _ (Or.inr ?_))
      hxy
    · exact (hff z).symm
    · exact (hgg z).symm

/-- Visits lie on one component of a part exactly when their copies do. -/
theorem componentAt_eq_iff (v w : Fin D.numCrossings × Bool) :
    U.componentAt (ι v.1, v.2) = U.componentAt (ι w.1, w.2) ↔
      D.componentAt v = D.componentAt w := by
  have hin : ∀ v : Fin D.numCrossings × Bool, U.inSlot (ι v.1) v.2 = D.inSlot v.1 v.2 :=
    fun v => by simp [inSlot, h.isPositive_eq]
  rw [componentAt, componentAt, componentAt, componentAt]
  show U.componentOf (ι v.1, U.inSlot (ι v.1) v.2) = U.componentOf (ι w.1, U.inSlot (ι w.1) w.2) ↔ _
  rw [hin, hin]
  exact h.componentOf_eq_iff (v.1, _) (w.1, _)

variable (j : U.Component → ℕ) (j' : D.Component → ℕ)
  (hj : ∀ v, j (U.componentAt (ι v.1, v.2)) = j' (D.componentAt v))

include hj

omit h in
/-- A copy of a visit crosses as many parallels as the visit. -/
theorem crossedCopies_map (v : Fin D.numCrossings × Bool) :
    U.crossedCopies j (ι v.1, v.2) = D.crossedCopies j' v := hj (v.1, !v.2)

/-- The next visit that crosses something is copied. -/
theorem nextCrossed_map (v : {v // 0 < D.crossedCopies j' v})
    (hv : 0 < U.crossedCopies j (ι v.1.1, v.1.2)) :
    ((U.nextCrossed j ⟨(ι v.1.1, v.1.2), hv⟩ : _) : Fin U.numCrossings × Bool) =
      (ι (D.nextCrossed j' v).1.1, (D.nextCrossed j' v).1.2) := by
  let p := fun w => 0 < D.crossedCopies j' w
  let q := fun w => 0 < U.crossedCopies j w
  obtain ⟨h1, h2⟩ := returnTime_spec D.nextVisit p v.2
  obtain ⟨h3, h4⟩ := returnTime_spec U.nextVisit q hv
  have hpq : ∀ k, q (U.nextVisit^[k] (ι v.1.1, v.1.2)) ↔ p (D.nextVisit^[k] v.1) := fun k => by
    simp only [p, q, h.iterate_nextVisit, crossedCopies_map j j' hj]
  have ht : returnTime U.nextVisit q (ι v.1.1, v.1.2) = returnTime D.nextVisit p v.1 := by
    rcases lt_trichotomy (returnTime U.nextVisit q (ι v.1.1, v.1.2))
      (returnTime D.nextVisit p v.1) with hlt | heq | hgt
    · exact absurd ((hpq _).1 h3) (h2 _ hlt)
    · exact heq
    · exact absurd ((hpq _).2 h1) (h4 _ hgt)
  show U.nextVisit^[returnTime U.nextVisit q (ι v.1.1, v.1.2) + 1] (ι v.1.1, v.1.2) = _
  rw [ht, h.iterate_nextVisit]
  rfl

omit h in
/-- The copy of a visit of the cable. -/
def cableVisitMap (a : D.CableVisit j') : U.CableVisit j :=
  ⟨(ι a.1.1, a.1.2), Fin.cast (hj a.1).symm a.2.1, Fin.cast (hj (a.1.1, !a.1.2)).symm a.2.2⟩

omit h in
/-- The copy of a crossing of the cable. -/
def cableCrossingMap (g : D.CableCrossing j') : U.CableCrossing j :=
  ⟨ι g.1, Fin.cast (hj (g.1, false)).symm g.2.1, Fin.cast (hj (g.1, true)).symm g.2.2⟩

/-- Travelling along the cable is copied. -/
theorem cableVisitMap_successor (a : D.CableVisit j') :
    cableVisitMap j j' hj (D.cableSuccessor j' a) =
      U.cableSuccessor j (cableVisitMap j j' hj a) := by
  obtain ⟨v, k, p⟩ := a
  have hp := p.isLt
  have hv : 0 < D.crossedCopies j' v := p.pos
  have hc := crossedCopies_map j j' hj v
  have hval : ((cableVisitMap j j' hj ⟨v, k, p⟩).2.2 : ℕ) = p := rfl
  have hfst : (cableVisitMap j j' hj ⟨v, k, p⟩).1 = (ι v.1, v.2) := rfl
  have hv' : 0 < U.crossedCopies j (ι v.1, v.2) := hc.symm ▸ hv
  by_cases hlast : (p : ℕ) + 1 < D.crossedCopies j' v
  · rw [show D.cableSuccessor j' ⟨v, k, p⟩ = ⟨v, k, ⟨p + 1, hlast⟩⟩ from dif_pos hlast,
      show U.cableSuccessor j (cableVisitMap j j' hj ⟨v, k, p⟩) = _ from
        dif_pos (by rw [hval, hfst]; omega)]
    exact U.cableVisit_ext j rfl rfl rfl
  · rw [show D.cableSuccessor j' ⟨v, k, p⟩ = _ from dif_neg hlast,
      show U.cableSuccessor j (cableVisitMap j j' hj ⟨v, k, p⟩) = _ from
        dif_neg (by rw [hval, hfst]; omega)]
    refine U.cableVisit_ext j ?_ rfl rfl
    exact (h.nextCrossed_map j j' hj ⟨v, hv⟩ hv').symm

/-- The two strands at a crossing of the cable are copied. -/
theorem cableVisitEquiv_map (g : D.CableCrossing j') (b : Bool) :
    cableVisitMap j j' hj (D.cableVisitEquiv j' (g, b)) =
      U.cableVisitEquiv j (cableCrossingMap j j' hj g, b) := by
  obtain ⟨c, a, a'⟩ := g
  have e1 : U.strandCopies j (ι c, false) = D.strandCopies j' (c, false) := hj (c, false)
  have e2 : U.strandCopies j (ι c, true) = D.strandCopies j' (c, true) := hj (c, true)
  obtain ⟨v1, k1, p1⟩ := cableVisitEquiv_val D j' c a a' b
  obtain ⟨v2, k2, p2⟩ := cableVisitEquiv_val U j (ι c) (Fin.cast e1.symm a) (Fin.cast e2.symm a') b
  refine U.cableVisit_ext j ?_ (Eq.trans ?_ k2.symm) (Eq.trans ?_ p2.symm)
  · show (ι (D.cableVisitEquiv j' (⟨c, a, a'⟩, b)).1.1, _) = _
    rw [v1]
    exact v2.symm
  · exact k1
  · refine p1.trans ?_
    simp only [h.isPositive_eq, Fin.val_rev, Fin.val_cast, e1, e2]

omit h in
/-- The crossings of the cable of the part inside the cable. -/
def cableIndex (x : Fin (D.cable j').numCrossings) : Fin (U.cable j).numCrossings :=
  U.cableNumbering j (cableCrossingMap j j' hj ((D.cableNumbering j').symm x))

/-- The cable of a part is a part of the cable. -/
theorem cable : Part (U.cable j) (D.cable j') (cableIndex j j' hj) where
  injective x y hxy := by
    refine (D.cableNumbering j').symm.injective ?_
    have h1 := (U.cableNumbering j).injective hxy
    generalize (D.cableNumbering j').symm x = g at h1 ⊢
    generalize (D.cableNumbering j').symm y = g' at h1 ⊢
    obtain ⟨c, a, a'⟩ := g
    obtain ⟨d, b, b'⟩ := g'
    obtain rfl : c = d := h.injective (congrArg Sigma.fst h1)
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    exact Sigma.ext rfl (heq_of_eq (Prod.ext
      (Fin.ext (congrArg Fin.val (congrArg Prod.fst h2) :))
      (Fin.ext (congrArg Fin.val (congrArg Prod.snd h2) :))))
  isPositive_eq x := by
    show U.isPositive ((U.cableNumbering j).symm (U.cableNumbering j
      (cableCrossingMap j j' hj ((D.cableNumbering j').symm x)))).1 = _
    rw [Equiv.symm_apply_apply]
    exact h.isPositive_eq _
  nextVisit_eq w := by
    have hσ : ∀ (E : LinkDiagram) (i : E.Component → ℕ), (E.cable i).nextVisit = _ := fun E i =>
      nextVisit_ofSuccessor _ _ _
    rw [hσ, hσ]
    obtain ⟨x, b⟩ := w
    generalize hz : (D.cableVisitEquiv j').symm (D.cableSuccessor j'
      (D.cableVisitEquiv j' ((D.cableNumbering j').symm x, b))) = z
    have key := h.cableVisitEquiv_map j j' hj z.1 z.2
    rw [Prod.mk.eta, ← hz, Equiv.apply_symm_apply, h.cableVisitMap_successor j j' hj,
      h.cableVisitEquiv_map j j' hj, hz] at key
    show Prod.map (U.cableNumbering j) id ((U.cableVisitEquiv j).symm (U.cableSuccessor j
      (U.cableVisitEquiv j (((U.cableNumbering j).symm (U.cableNumbering j
        (cableCrossingMap j j' hj ((D.cableNumbering j').symm x)))), b)))) =
      (U.cableNumbering j (cableCrossingMap j j' hj ((D.cableNumbering j').symm
        (Prod.map (D.cableNumbering j') id ((D.cableVisitEquiv j').symm (D.cableSuccessor j'
          (D.cableVisitEquiv j' ((D.cableNumbering j').symm x, b))))).1)),
        (Prod.map (D.cableNumbering j') id ((D.cableVisitEquiv j').symm (D.cableSuccessor j'
          (D.cableVisitEquiv j' ((D.cableNumbering j').symm x, b))))).2)
    rw [hz, Equiv.symm_apply_apply, key, Equiv.symm_apply_apply]
    simp [Prod.map]

end Part

end LinkDiagram

end Canon
