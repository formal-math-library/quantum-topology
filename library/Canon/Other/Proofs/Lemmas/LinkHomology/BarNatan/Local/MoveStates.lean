import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement

/-!
# States of a move in one piece

When the pieces of two cuts agree outside one hole, where the first piece has no crossing, a state
of the pieces of the first cut and one of the second piece give a state of the second diagram. An
entry of a map of cut diagrams whose pieces map by cobordisms is the filled cobordism up to sign.

## Main definitions

* `Canon.BarNatan.moveState`, `Canon.BarNatan.moveSummand`.

## Main results

* `Canon.BarNatan.Cut.state_moveState`;
* `Canon.BarNatan.Cut.exists_map_entry_fill`;
* `Canon.BarNatan.exists_sweepData_same`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

/-- An unchanged piece, as data of an edge with no change. -/
theorem exists_sweepData_same {n : ℕ} {P Q : VirtualTangleDiagram n} {R : Type} [CommRing R]
    (h : P = Q) (hP : P.IsPlanar) (hQ : Q.IsPlanar) (hb : P.bracket R hP = Q.bracket R hQ)
    (a : Σ s, ((P.bracket R hP).X s).ι) (b : Σ s, ((Q.bracket R hQ).X s).ι)
    {Bₛ B₂ : Finset (Fin Q.numCrossings)} (hab : summandState b = castState h (summandState a))
    (hs : Bₛ = summandState b) (h₂ : B₂ = summandState b) :
    ∃ (θ : (stateSmoothing hP (summandState a)).Circle ≃ (stateSmoothing hQ Bₛ).Circle)
      (hm : (stateSmoothing hQ Bₛ).matching = (stateSmoothing hP (summandState a)).matching)
      (g : (stateSmoothing hQ B₂).Circle → (stateSmoothing hQ (summandState b)).Circle)
      (hmg : (stateSmoothing hQ (summandState b)).matching = (stateSmoothing hQ B₂).matching)
      (F : Cobordism (stateSmoothing hP (summandState a)) (stateSmoothing hQ (summandState b)))
      (hF : F.IsUndotted),
      (∀ q, Smoothing.Component.map θ hm (stateComponent hP (summandState a) (castSpot h q)) =
        stateComponent hQ Bₛ q) ∧
      (∀ w, Smoothing.Component.rename g hmg (stateComponent hQ B₂ w) =
        stateComponent hQ (summandState b) w) ∧
      Function.Bijective g ∧
      F.components = (sweepComponents hQ Bₛ B₂).map (ComponentData.map
          (atomMap (S := stateSmoothing hP (summandState a))
            (T := stateSmoothing hQ (summandState b)) θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset _).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      HomologicalComplex.homEntry (eqToHom hb) a b = UndottedCob.ofCobordism F hF := by
  obtain ⟨θ, hm, hπ, hentry, -⟩ := (homEntry_eqToHom h hP hQ hb a b).2 hab
  subst hs h₂
  refine ⟨θ, hm, id, rfl, (Cobordism.relabel θ hm).comp (Cobordism.id _),
    (UndottedCob.isUndotted_relabel θ hm).comp (Cobordism.isUndotted_id _), hπ, fun w => ?_,
    Function.bijective_id, ?_, hentry.trans ?_⟩
  · generalize stateComponent hQ (summandState b) w = κ
    induction κ using Quot.ind with
    | mk z => rcases z with z | z <;> rfl
  · rw [Cobordism.relabel_comp_components, sweepComponents_self hQ (summandState b)]
    simp
  · exact Subtype.ext (congrArg (localClass _) (Cobordism.comp_id _).symm)

variable {d : ℕ} {k : Fin d → ℕ} {T T' : ∀ i, VirtualTangleDiagram (k i)} {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i)

/-- States of the pieces with a given one at the hole of the move. -/
def moveState (B : ∀ i, Finset (Fin (T i).numCrossings)) (E : Finset (Fin (T' i₀).numCrossings)) :
    ∀ i, Finset (Fin (T' i).numCrossings) :=
  Function.update (fun i => if h : i = i₀ then ∅ else castState (hsame i h) (B i)) i₀ E

theorem moveState_self (B : ∀ i, Finset (Fin (T i).numCrossings))
    (E : Finset (Fin (T' i₀).numCrossings)) : moveState hsame B E i₀ = E :=
  Function.update_self ..

theorem moveState_of_ne (B : ∀ i, Finset (Fin (T i).numCrossings))
    (E : Finset (Fin (T' i₀).numCrossings)) {i : Fin d} (h : i ≠ i₀) :
    moveState hsame B E i = castState (hsame i h) (B i) :=
  (Function.update_of_ne h ..).trans (dif_neg h)

section Summand

variable {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  [IsEmpty (Fin (T i₀).numCrossings)]

/-- The summand with a given state at the hole of the move, of the same degrees. -/
def moveSummand {r : ℤ} (x : TensorLayer R T hT r) (E : Finset (Fin (T' i₀).numCrossings))
    (hE : (E.card : ℤ) - (T' i₀).numNegative = -(T i₀).numNegative) :
    TensorLayer R T' hT' r :=
  ⟨fun i => ⟨(x.1 i).1, (⟨moveState hsame (fun j => summandState (x.1 j)) E i, by
    refine Eq.trans ?_ (summandState_degree (x.1 i))
    rcases eq_or_ne i i₀ with rfl | h
    · rw [moveState_self, hE, Finset.eq_empty_of_isEmpty (summandState (x.1 i)),
        Finset.card_empty, Nat.cast_zero, zero_sub]
    · rw [moveState_of_ne hsame _ _ h, castState, Finset.card_map,
        congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (hsame i h)]⟩ :
      (T' i).Layer (x.1 i).1)⟩, x.2⟩

theorem summandState_moveSummand_self {r : ℤ} (x : TensorLayer R T hT r)
    (E : Finset (Fin (T' i₀).numCrossings))
    (hE : (E.card : ℤ) - (T' i₀).numNegative = -(T i₀).numNegative) :
    summandState ((moveSummand (hT' := hT') hsame x E hE).1 i₀) = E :=
  moveState_self hsame (fun j => summandState (x.1 j)) E

theorem summandState_moveSummand_of_ne {r : ℤ} (x : TensorLayer R T hT r)
    (E : Finset (Fin (T' i₀).numCrossings))
    (hE : (E.card : ℤ) - (T' i₀).numNegative = -(T i₀).numNegative) {i : Fin d} (h : i ≠ i₀) :
    summandState ((moveSummand (hT' := hT') hsame x E hE).1 i) =
      castState (hsame i h) (summandState (x.1 i)) :=
  moveState_of_ne hsame (fun j => summandState (x.1 j)) E h

end Summand

namespace Cut

section Entry

variable {A : ArcCode k 0} {D D' : VirtualTangleDiagram 0} {R : Type} [CommRing R]
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar} (c : Cut A T D) (c' : Cut A T' D')
  (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- Where the pieces map by cobordisms, the cut diagrams map by the filled one up to sign. -/
theorem exists_map_entry_fill (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i))
    {r : ℤ} (x : TensorLayer R T hT r) (y : TensorLayer R T' hT' r)
    (F : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT (fun i => summandState (x.1 i)) i)
      (ArcCode.stateFamily c'.pieces hT' (fun i => summandState (y.1 i)) i))
    (hF : ∀ i, (F i).IsUndotted)
    (h : ∀ i, HomologicalComplex.homEntry (f i) (x.1 i) (y.1 i) =
      UndottedCob.ofCobordism (F i) (hF i)) :
    ∃ (m : ℕ) (G : Cobordism (stateSmoothing hD (c.state fun i => summandState (x.1 i)))
        (stateSmoothing hD' (c'.state fun i => summandState (y.1 i)))) (hG : G.IsUndotted),
      G.components = (A.fillCobordism F).components.map (ComponentData.map
          (atomMap (S := stateSmoothing hD (c.state fun i => summandState (x.1 i)))
            (T := stateSmoothing hD' (c'.state fun i => summandState (y.1 i)))
            (c.circleEquiv hT hD fun i => summandState (x.1 i))
            (c'.circleEquiv hT' hD' fun i => summandState (y.1 i)) id)) ∧
      (c.map c' hD hD' f).f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) =
        ((-1) ^ m : R) • UndottedCob.ofCobordism G hG := by
  obtain ⟨m, hm⟩ := c.exists_map_entry c' hD hD' f r x y
  refine ⟨m, ((Cobordism.relabel (c.circleEquiv hT hD fun i => summandState (x.1 i)).symm
      (c.matching_eq hT hD fun i => summandState (x.1 i)).symm).comp (A.fillCobordism F)).comp
        (Cobordism.relabel (c'.circleEquiv hT' hD' fun i => summandState (y.1 i))
          (c'.matching_eq hT' hD' fun i => summandState (y.1 i))),
    ((UndottedCob.isUndotted_relabel _ _).comp (A.isUndotted_fillCobordism hF)).comp
      (UndottedCob.isUndotted_relabel _ _), ?_, hm.trans (congrArg _ ?_)⟩
  · rw [ArcCode.comp_relabel_components, Cobordism.relabel_comp_components, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with a | a | a <;> rfl
  · refine (congrArg (fun u => _ ≫ u ≫ _) ((congrArg (A.cobFunctor R).map (funext h)).trans
      (A.cobFunctor_map_ofCobordism F hF))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (UndottedCob.ofCobordism_comp _ _
      (UndottedCob.isUndotted_relabel _ _) (A.isUndotted_fillCobordism hF))).trans ?_
    exact UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)

include hsame in
/-- A map in one piece vanishes between summands that differ elsewhere or where it vanishes. -/
theorem map_slot_entry_eq_zero (E : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)) {r : ℤ}
    (x : TensorLayer R T hT r) (y : TensorLayer R T' hT' r)
    (h : (∃ i, ∃ h : i ≠ i₀,
        summandState (y.1 i) ≠ castState (hsame i h) (summandState (x.1 i))) ∨
      HomologicalComplex.homEntry E (x.1 i₀) (y.1 i₀) = 0) :
    (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) = 0 := by
  classical
  obtain ⟨m, hm⟩ := c.exists_map_entry c' hD hD' (slotFamily i₀ E) r x y
  rw [hm]
  suffices ∃ i, HomologicalComplex.homEntry (slotFamily i₀ E i) (x.1 i) (y.1 i) = 0 by
    obtain ⟨i, hi⟩ := this
    rw [show Functor.mapEntry (A.cobFunctor R) (fun i => (T i).bracket R (hT i))
      (fun i => (T' i).bracket R (hT' i)) (slotFamily i₀ E) x.1 y.1 = 0 from
        Functor.map_eq_zero_of_coord _ i hi]
    erw [Limits.zero_comp, Limits.comp_zero, smul_zero]
    rfl
  rcases h with ⟨i, h, h'⟩ | h
  · refine ⟨i, ?_⟩
    rw [slotFamily_of_ne h, sameMap, dif_pos (hsame i h)]
    exact (homEntry_eqToHom (hsame i h) (hT i) (hT' i) _ (x.1 i) (y.1 i)).1 h'
  · exact ⟨i₀, by rw [slotFamily_self]; exact h⟩

end Entry

variable {A : ArcCode k 0} {D D' : VirtualTangleDiagram 0} (c : Cut A T D) (c' : Cut A T' D')
  [IsEmpty (Fin (T i₀).numCrossings)] {old : Fin D.numCrossings → Fin D'.numCrossings}
  (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)

include hold in
/-- The state of a move: the old crossings and those at the hole. -/
theorem state_moveState (B : ∀ i, Finset (Fin (T i).numCrossings))
    (E : Finset (Fin (T' i₀).numCrossings)) :
    c'.state (moveState hsame B E) =
      (c.state B).image old ∪ E.image fun z => c'.crossing ⟨i₀, z⟩ := by
  ext y
  obtain ⟨⟨i, z⟩, rfl⟩ := c'.crossing.surjective y
  rw [c'.crossing_mem_state, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases eq_or_ne i i₀ with rfl | h
  · rw [moveState_self]
    refine ⟨fun hz => .inr ⟨z, hz, rfl⟩, ?_⟩
    rintro (⟨u, -, hu⟩ | ⟨z', hz', e⟩)
    · obtain ⟨⟨j, w⟩, rfl⟩ := c.crossing.surjective u
      rcases eq_or_ne j i with rfl | hj
      · exact isEmptyElim w
      · rw [hold j hj] at hu
        exact absurd (congrArg Sigma.fst (c'.crossing.injective hu)) hj
    · obtain rfl : z' = z := eq_of_heq (Sigma.mk.inj (c'.crossing.injective e)).2
      exact hz'
  · rw [moveState_of_ne hsame B E h]
    obtain ⟨w, rfl⟩ := (finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings)
      (hsame i h))).surjective z
    rw [mem_castState]
    refine ⟨fun hw => .inl ⟨_, c.crossing_mem_state.2 hw, hold i h w⟩, ?_⟩
    rintro (⟨u, hu, e⟩ | ⟨z', -, e⟩)
    · obtain ⟨⟨j, v⟩, rfl⟩ := c.crossing.surjective u
      rcases eq_or_ne j i₀ with rfl | hj
      · exact isEmptyElim v
      rw [hold j hj] at e
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj (c'.crossing.injective e)
      obtain rfl := (finCongr (congrArg (fun P : VirtualTangleDiagram (k j) => P.numCrossings)
        (hsame j h))).injective (eq_of_heq e')
      exact c.crossing_mem_state.1 hu
    · exact absurd (congrArg Sigma.fst (c'.crossing.injective e)).symm h

end Cut

end Canon.BarNatan

end
