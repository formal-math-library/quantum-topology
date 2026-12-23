import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveStates
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairRigidity

/-!
# A second move through cuts

Two diagrams that differ by a second move are cut along one arc diagram into pieces that agree
outside one hole, where a crossingless piece becomes a bigon. Then the formal map of the move is,
up to one sign, the map of the two cuts given by a homotopy equivalence of degree zero at the hole.

## Main results

* `Canon.BarNatan.Cut.exists_map_eq_or_eq_neg_bigon`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum

/-- A marked circle and the closed circle of the smoothing identify the same points. -/
theorem markedCircle_eq_iff {D : LinkDiagram} (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (B : Finset (Fin D.numCrossings)) (p q : MarkedPoint D.toUnorientedDiagram) :
    markedCircle p B = markedCircle q B ↔ closedCircleOf hD B p = closedCircleOf hD B q :=
  (closedCircleOf_eq_iff hD p q).symm

/-- Adding the crossing `a` to the state `b` at the hole of a move is an edge or nothing. -/
theorem eq_or_covBy_moveState {d : ℕ} {k : Fin d → ℕ} {T T' : ∀ i, VirtualTangleDiagram (k i)}
    {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i) (B : ∀ i, Finset (Fin (T i).numCrossings))
    {a b : Fin (T' i₀).numCrossings} (hab : a ≠ b) (i : Fin d) :
    moveState hsame B {b} i = moveState hsame B (insert b {a}) i ∨
      moveState hsame B {b} i ⋖ moveState hsame B (insert b {a}) i := by
  rcases eq_or_ne i i₀ with rfl | h
  · right
    rw [moveState_self, moveState_self, Finset.pair_comm]
    exact Finset.covBy_insert (by simpa using hab)
  · exact .inl ((moveState_of_ne hsame B _ h).trans (moveState_of_ne hsame B _ h).symm)

/-- Joined, that is an edge of the whole diagram. -/
theorem joinedState_moveState_covBy {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
    {T T' : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram 0} (c : Cut A T' D)
    {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i) (B : ∀ i, Finset (Fin (T i).numCrossings))
    {a b : Fin (T' i₀).numCrossings} (hab : a ≠ b) :
    A.joinedState c.pieces (moveState hsame B {b}) ⋖
      A.joinedState c.pieces (moveState hsame B (insert b {a})) := by
  refine Finset.covBy_iff_exists_insert.2 ⟨A.fillCrossing c.pieces ⟨i₀, a⟩, ?_, ?_⟩
  · rw [A.mem_joinedState, moveState_self]
    simpa using hab
  · ext z
    obtain ⟨⟨i, w⟩, rfl⟩ := (A.fillCrossing c.pieces).surjective z
    rw [Finset.mem_insert, A.mem_joinedState, A.mem_joinedState,
      (A.fillCrossing c.pieces).injective.eq_iff]
    rcases eq_or_ne i i₀ with rfl | h
    · rw [moveState_self, moveState_self]
      simp [or_comm]
    · rw [moveState_of_ne hsame _ _ h, moveState_of_ne hsame _ _ h]
      exact or_iff_right fun e => h (congrArg Sigma.fst e)

/-- An injection and a new point carry covering pairs of finite sets along. -/
theorem insert_image_covBy {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {v : β} (hv : v ∉ Set.range f) {S U : Finset α} (h : S ⋖ U) :
    insert v (S.image f) ⋖ insert v (U.image f) := by
  obtain ⟨u, hu, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  refine Finset.covBy_iff_exists_insert.2 ⟨f u, fun h => ?_, ?_⟩
  · exact (Finset.mem_insert.1 h).elim (fun e => hv ⟨u, e⟩) fun h => hu (hf.mem_finset_image.1 h)
  · rw [Finset.image_insert, Finset.insert_comm]

/-- Renamings onto all circles outside a hole with a bigon miss the small circle only. -/
theorem mem_range_injectCircle_iff_ne_slot {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
    {T : ∀ i, VirtualTangleDiagram (k i)} {D : LinkDiagram}
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)) (hT : ∀ i, (T i).IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) {i₀ : Fin d}
    {a b : Fin (T i₀).numCrossings} {s t : Fin 4} (hk : (T i₀).IsBigon a b s t)
    (hs : (s : ℕ) % 2 = 0) {B₂ B' : ∀ i, Finset (Fin (T i).numCrossings)} (hB' : B' i₀ = {a})
    (hone : Subsingleton (stateSmoothing (hT i₀) {a}).Circle)
    (g : ∀ i, (ArcCode.stateFamily c.pieces hT B₂ i).Circle →
      (ArcCode.stateFamily c.pieces hT B' i).Circle)
    (hmg : ∀ i, (ArcCode.stateFamily c.pieces hT B' i).matching =
      (ArcCode.stateFamily c.pieces hT B₂ i).matching)
    (hrange : ∀ i X, X ∈ Set.range (g i) ↔ i ≠ i₀) (q : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD (c.state B') q ∈ Set.range (c.injectCircle c hT hT hD hD g hmg) ↔
      closedCircleOf hD (c.state B') q ≠
        closedCircleOf hD (c.state B') (inl (c.crossing ⟨i₀, a⟩, s)) := by
  obtain ⟨K, hK⟩ := hk.exists_smallCircle hs (hT i₀) hB'
  have : Subsingleton (stateSmoothing (hT i₀) (B' i₀)).Circle := by rwa [hB']
  rw [c.closedCircleOf_crossing_slot hT hD B' i₀ a s hK]
  exact c.mem_range_injectCircle_iff c hT hT hD hD g hmg hrange K _

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) (M : ReidemeisterTwoData D D')
  {a b : Fin (T' i₀).numCrossings} {s t : Fin 4}
  {e : Fin (T i₀).numCrossings → Fin (T' i₀).numCrossings}
  (hk : (T' i₀).IsBigon a b s t) (hs : (s : ℕ) % 2 = 0)
  (he : (T' i₀).IsErasure {a, b} (T i₀).toUnorientedVirtualTangleDiagram e)
  (hdeg : ∀ z : Fin (T' i₀).numCrossings,
    ((({z} : Finset (Fin (T' i₀).numCrossings)).card : ℤ) - (T' i₀).numNegative) =
      -(T i₀).numNegative)
  (hold : ∀ i (h : i ≠ i₀) x, M.old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
  (ha : c'.crossing ⟨i₀, a⟩ = M.crossingA) (hb : c'.crossing ⟨i₀, b⟩ = M.crossingB)
  {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hπsame : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
  (hπ : ∀ q o, stateComponent (hT' i₀) {b} q = Smoothing.endComponent o →
    stateComponent (hT i₀) ∅ (π i₀ q) = Smoothing.endComponent o)
  (hfollow : ∀ B, c.FollowsPoints c' hT B π (mapPoint M.old M.freeCircle))
  {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
  (hφ : (ReidemeisterMove.two M).IsFormalMoveMap ℤ hD hD' φ)
  (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))

theorem crossingA_notMem_image (B : Finset (Fin D.numCrossings)) :
    M.crossingA ∉ B.image M.old := fun h => by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
  exact ((M.isErasure.2.1 M.crossingA).1 ⟨x, hx⟩) (Finset.mem_insert_self _ _)

theorem crossingB_notMem_image (B : Finset (Fin D.numCrossings)) :
    M.crossingB ∉ B.image M.old := fun h => by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
  exact ((M.isErasure.2.1 M.crossingB).1 ⟨x, hx⟩)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

include c c' hsame in
/-- A state with one of the crossings of the move has the degree of the old state. -/
theorem card_insert_old (hneg : ((T' i₀).numNegative : ℤ) = (T i₀).numNegative + 1) {r : ℤ}
    (x : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    {z : Fin D'.numCrossings} (hz : z ∉ (layerState x).image M.old) :
    (((insert z ((layerState x).image M.old)).card : ℕ) : ℤ) -
      (VirtualTangleDiagram.ofLinkDiagram D').numNegative = r := by
  rw [Finset.card_insert_of_notMem hz,
    Finset.card_image_of_injective (f := M.old) _ M.isErasure.1]
  have h₁ := c.numNegative_eq
  have h₂ := c'.numNegative_eq
  have h₃ : ∑ i, ((T' i).numNegative : ℤ) - ∑ i, ((T i).numNegative : ℤ) = 1 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀ (fun i _ h => by
      rw [congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (hsame i h), sub_self])
      fun h => absurd (Finset.mem_univ _) h]
    linarith
  have h₄ : ((layerState x).card : ℤ) - (VirtualTangleDiagram.ofLinkDiagram D).numNegative = r :=
    x.2
  rw [h₁] at h₄
  rw [h₂]
  push_cast at h₄ ⊢
  linarith

variable [IsEmpty (Fin (T i₀).numCrossings)]

include hold in
theorem state_moveState_singleton (B : ∀ i, Finset (Fin (T i).numCrossings))
    (z : Fin (T' i₀).numCrossings) :
    c'.state (moveState hsame B {z}) = insert (c'.crossing ⟨i₀, z⟩) ((c.state B).image M.old) := by
  rw [c.state_moveState hsame c' hold B {z}, Finset.image_singleton, Finset.union_comm]
  rfl

variable [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle]

include hk hs he hold hb hπsame hπ hfollow hφ in
/-- At the straight state both maps are one renaming, the first up to sign. -/
theorem exists_straight_entry
    (hEb : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 = {b} → ∀ θ hm,
      (E.f r i j : (⟨stateSmoothing (hT i₀) i.1⟩ : UndottedCob ℤ _) ⟶
        ⟨stateSmoothing (hT' i₀) j.1⟩) =
      UndottedCob.ofCobordism (Cobordism.relabel θ hm) (UndottedCob.isUndotted_relabel θ hm))
    {r : ℤ} (x : TensorLayer ℤ T hT r) :
    ∃ (m : ℕ) (θ : (stateSmoothing hD (c.state fun i => summandState (x.1 i))).Circle ≃
        (stateSmoothing hD' (c'.state fun i =>
          summandState ((moveSummand hsame x {b} (hdeg b)).1 i))).Circle),
      (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x)
          (c'.layerEquiv hT' r (moveSummand hsame x {b} (hdeg b))) =
        ((-1) ^ m : ℤ) • (UndottedCob.relabelIso θ (Cobordism.matching_eq_of_isEmpty _ _)).hom ∧
      chainEntry ℤ hD hD' φ r (c.layerEquiv hT r x)
          (c'.layerEquiv hT' r (moveSummand hsame x {b} (hdeg b))) =
        (UndottedCob.relabelIso θ (Cobordism.matching_eq_of_isEmpty _ _)).hom := by
  set f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i) := slotFamily i₀ E with hf
  have hempty_b : IsEmpty (stateSmoothing (hT' i₀) {b}).Circle :=
    isEmpty_straightCircle (hT' i₀) (hT i₀) hk hs he
  set y := moveSummand hsame x {b} (hdeg b)
  have hper : ∀ i, ∃ (θ :
      (ArcCode.stateFamily c.pieces hT (fun i => summandState (x.1 i)) i).Circle ≃
      (ArcCode.stateFamily c'.pieces hT' (fun i => summandState (y.1 i)) i).Circle)
      (hm : (ArcCode.stateFamily c'.pieces hT' (fun i => summandState (y.1 i)) i).matching =
        (ArcCode.stateFamily c.pieces hT (fun i => summandState (x.1 i)) i).matching),
      (∀ q, Smoothing.Component.map θ hm
          (stateComponent (hT i) (summandState (x.1 i)) (π i q)) =
        stateComponent (hT' i) (summandState (y.1 i)) q) ∧
      HomologicalComplex.homEntry (f i) (x.1 i) (y.1 i) =
        (UndottedCob.relabelIso θ hm).hom := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · have h₀ : IsEmpty (stateSmoothing (hT i) (summandState (x.1 i))).Circle := by
        rwa [Finset.eq_empty_of_isEmpty (summandState (x.1 i))]
      have hy : summandState (y.1 i) = {b} := summandState_moveSummand_self hsame x _ _
      have h₁ : IsEmpty (stateSmoothing (hT' i) (summandState (y.1 i))).Circle := by
        rwa [hy]
      let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i) (summandState (x.1 i))).Circle
        (stateSmoothing (hT' i) (summandState (y.1 i))).Circle
      have hm : (stateSmoothing (hT' i) (summandState (y.1 i))).matching =
          (stateSmoothing (hT i) (summandState (x.1 i))).matching := by
        rw [hy, Finset.eq_empty_of_isEmpty (summandState (x.1 i))]
        exact (straight_matching_eq (hT' i) (hT i) hk hs he)
      refine ⟨θ, hm, fun q => ?_, ?_⟩
      · obtain ⟨o, ho⟩ : ∃ o, stateComponent (hT' i) (summandState (y.1 i)) q =
            Smoothing.endComponent o := by
          rcases Quot.exists_rep (stateComponent (hT' i) (summandState (y.1 i)) q) with ⟨z, hz⟩
          rcases z with z | o
          exacts [isEmptyElim z, ⟨o, hz.symm⟩]
        rw [ho]
        have key : stateComponent (hT i) (summandState (x.1 i)) (π i q) =
            Smoothing.endComponent o := by
          revert ho
          rw [hy, Finset.eq_empty_of_isEmpty (summandState (x.1 i))]
          exact hπ q o
        rw [key]
        rfl
      · rw [hf, slotFamily_self]
        exact ((congrFun (congrFun (HomologicalComplex.degreeMatrix_self E _) _) _).trans
          (hEb _ _ _ hy θ hm))
    · obtain ⟨θ, hm, hq, hθ, -⟩ := (homEntry_eqToHom (hsame i h) (hT i) (hT' i)
        (show (T i).bracket ℤ (hT i) = (T' i).bracket ℤ (hT' i) by simp only [hsame i h])
        (x.1 i) (y.1 i)).2 (summandState_moveSummand_of_ne hsame x _ _ h)
      refine ⟨θ, hm, fun q => by rw [hπsame i h]; exact hq q, ?_⟩
      rw [hf, slotFamily_of_ne h, sameMap, dif_pos (hsame i h)]
      exact hθ
  choose θ hm hq hF using hper
  obtain ⟨m, G, hG, hcomp, hmap⟩ := c.exists_map_entry_fill c' hD hD' f x y
    (fun i => Cobordism.relabel (θ i) (hm i)) (fun i => UndottedCob.isUndotted_relabel _ _) hF
  refine ⟨m, c.renameCircle c' hT hT' hD hD' θ hm, hmap.trans (congrArg _ ?_), ?_⟩
  · refine Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_))
    rw [hcomp, A.fillCobordism_relabel θ hm, Cobordism.relabel_components, Multiset.map_map]
    show _ = (Cobordism.idComponents _).map _
    rw [Cobordism.idComponents_map (c.circleEquiv hT hD fun i => summandState (x.1 i))
      (c.matching_eq hT hD fun i => summandState (x.1 i)), Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext z
    rcases z with z | z | z <;> simp [renameCircle, atomMap]
  · have hy : layerState (c'.layerEquiv hT' r y) =
        insert M.crossingB ((layerState (c.layerEquiv hT r x)).image M.old) :=
      (c.state_moveState_singleton c' hsame M hold _ b).trans (by rw [hb]; rfl)
    exact (hφ r _ _).trans ((if_pos hy).trans
      (c.pointSurface_eq_relabel_fill c' hT hT' hD hD' θ hm hq (hfollow _) ℤ))

variable [IsEmpty (stateSmoothing (hT' i₀) (insert b {a})).Circle]

include hk hs he hπsame hπ in
/-- The data of each piece at the state with the small circle: a saddle beside a disc at the hole
of the move, a renaming elsewhere. -/
theorem exists_corner_data (hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x))
    (hEa : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 = {a} → ∀ B B₂, B = {b} →
      B₂ = insert b {a} → IsEmpty (stateSmoothing (hT' i₀) B₂).Circle →
      ∀ (θ : (stateSmoothing (hT i₀) i.1).Circle ≃ (stateSmoothing (hT' i₀) B).Circle)
        (g : (stateSmoothing (hT' i₀) B₂).Circle → (stateSmoothing (hT' i₀) j.1).Circle),
      ∃ (f : Cobordism (stateSmoothing (hT i₀) i.1) (stateSmoothing (hT' i₀) j.1))
        (hf : f.IsUndotted),
        f.components = (sweepComponents (hT' i₀) B B₂).map (ComponentData.map
            (atomMap (S := stateSmoothing (hT i₀) i.1) (T := stateSmoothing (hT' i₀) j.1)
              θ.symm g id)) +
          (Finset.univ : Finset (stateSmoothing (hT' i₀) j.1).Circle).val.map
            (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
        (E.f r i j : (⟨stateSmoothing (hT i₀) i.1⟩ : UndottedCob ℤ _) ⟶
          ⟨stateSmoothing (hT' i₀) j.1⟩) = UndottedCob.ofCobordism f hf)
    {r : ℤ} (x : TensorLayer ℤ T hT r) (i : Fin d) :
    let Bx := fun j => summandState (x.1 j)
    let By := fun j => summandState ((moveSummand (hT' := hT') hsame x {a} (hdeg a)).1 j)
    let Bₛ := moveState hsame Bx {b}
    let B₂ := moveState hsame Bx (insert b {a})
    ∃ (θ : (ArcCode.stateFamily c.pieces hT Bx i).Circle ≃
        (ArcCode.stateFamily c'.pieces hT' Bₛ i).Circle)
      (hm : (ArcCode.stateFamily c'.pieces hT' Bₛ i).matching =
        (ArcCode.stateFamily c.pieces hT Bx i).matching)
      (g : (ArcCode.stateFamily c'.pieces hT' B₂ i).Circle →
        (ArcCode.stateFamily c'.pieces hT' By i).Circle)
      (hmg : (ArcCode.stateFamily c'.pieces hT' By i).matching =
        (ArcCode.stateFamily c'.pieces hT' B₂ i).matching)
      (F : Cobordism (ArcCode.stateFamily c.pieces hT Bx i)
        (ArcCode.stateFamily c'.pieces hT' By i))
      (hF : F.IsUndotted),
      (∀ q, Smoothing.Component.map θ hm (stateComponent (hT i) (Bx i) (π i q)) =
        stateComponent (hT' i) (Bₛ i) q) ∧
      (∀ w, (∃ κ, Smoothing.Component.rename g hmg κ = stateComponent (hT' i) (By i) w) →
        Smoothing.Component.rename g hmg (stateComponent (hT' i) (B₂ i) w) =
          stateComponent (hT' i) (By i) w) ∧
      (∀ w, ∃ w', stateComponent (hT' i) (Bₛ i) w' = stateComponent (hT' i) (Bₛ i) w ∧
        stateComponent (hT' i) (B₂ i) w' = stateComponent (hT' i) (B₂ i) w ∧
        Smoothing.Component.rename g hmg (stateComponent (hT' i) (B₂ i) w') =
          stateComponent (hT' i) (By i) w') ∧
      Function.Injective g ∧ (∀ X, X ∈ Set.range g ↔ i ≠ i₀) ∧
      F.components = (sweepComponents (hT' i) (Bₛ i) (B₂ i)).map (ComponentData.map
          (atomMap (S := ArcCode.stateFamily c.pieces hT Bx i)
            (T := ArcCode.stateFamily c'.pieces hT' By i) θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset (ArcCode.stateFamily c'.pieces hT' By i).Circle).val.map
          (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      HomologicalComplex.homEntry (slotFamily i₀ E i) (x.1 i)
          ((moveSummand (hT' := hT') hsame x {a} (hdeg a)).1 i) =
        UndottedCob.ofCobordism F hF := by
  intro Bx By Bₛ B₂
  set f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i) := slotFamily i₀ E with hf
  have hempty_b : IsEmpty (stateSmoothing (hT' i₀) {b}).Circle :=
    isEmpty_straightCircle (hT' i₀) (hT i₀) hk hs he
  have hone : Subsingleton (stateSmoothing (hT' i₀) {a}).Circle :=
    subsingleton_cornerCircle (hT' i₀) hk hs he hsign
  set y := moveSummand (hT' := hT') hsame x {a} (hdeg a)
  rcases eq_or_ne i i₀ with rfl | h
  · have hx : Bx i = ∅ := Finset.eq_empty_of_isEmpty _
    have hBₛ : Bₛ i = {b} := moveState_self hsame _ _
    have hB₂ : B₂ i = insert b {a} := moveState_self hsame _ _
    have hy : summandState (y.1 i) = {a} := summandState_moveSummand_self hsame x _ _
    have h₀ : IsEmpty (stateSmoothing (hT i) (Bx i)).Circle := by rwa [hx]
    have h₁ : IsEmpty (stateSmoothing (hT' i) (Bₛ i)).Circle := by rwa [hBₛ]
    have h₂ : IsEmpty (stateSmoothing (hT' i) (B₂ i)).Circle := by rwa [hB₂]
    have h₃ : Subsingleton (stateSmoothing (hT' i) (summandState (y.1 i))).Circle := by
      rwa [hy]
    let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i) (Bx i)).Circle
      (stateSmoothing (hT' i) (Bₛ i)).Circle
    have hm : (stateSmoothing (hT' i) (Bₛ i)).matching =
        (stateSmoothing (hT i) (Bx i)).matching := by
      rw [hBₛ, hx]
      exact straight_matching_eq (hT' i) (hT i) hk hs he
    have hmg : (stateSmoothing (hT' i) (summandState (y.1 i))).matching =
        (stateSmoothing (hT' i) (B₂ i)).matching := by
      rw [hy, hB₂]
      exact corner_matching_eq (hT' i) hk hs he hsign
    let g : (stateSmoothing (hT' i) (B₂ i)).Circle →
        (stateSmoothing (hT' i) (summandState (y.1 i))).Circle := fun z => isEmptyElim z
    obtain ⟨F, hF, hFc, hFe⟩ := hEa _ _ _ hy (Bₛ i) (B₂ i) hBₛ hB₂ h₂ θ g
    refine ⟨θ, hm, g, hmg, F, hF, fun q => ?_, fun w hw => hk.rename_of_arc hs (hT' i) hy hB₂
      g hmg w hw, fun w => hk.exists_offCircle hs (hT' i) hy hB₂ g hmg hBₛ w,
      fun z => (h₂.false z).elim,
      fun X => ⟨fun hX => hX.elim fun z _ => (h₂.false z).elim, fun h => absurd rfl h⟩,
      ?_, ?_⟩
    · obtain ⟨o, ho⟩ : ∃ o, stateComponent (hT' i) (Bₛ i) q =
          Smoothing.endComponent o := by
        rcases Quot.exists_rep (stateComponent (hT' i) (Bₛ i) q) with ⟨z, hz⟩
        rcases z with z | o
        exacts [isEmptyElim z, ⟨o, hz.symm⟩]
      rw [ho]
      have key : stateComponent (hT i) (Bx i) (π i q) = Smoothing.endComponent o := by
        revert ho
        rw [hBₛ, hx]
        exact hπ q o
      rw [key]
      rfl
    · rw [hFc]
      refine congrArg (fun u => _ + Multiset.map _ (Finset.val u)) ?_
      refine (Finset.eq_univ_of_forall fun X => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => h.elim fun z _ => isEmptyElim z
    · rw [hf, slotFamily_self]
      exact (congrFun (congrFun (HomologicalComplex.degreeMatrix_self E _) _) _).trans hFe
  · obtain ⟨θ, hm, g, hmg, F, hF, hq, hg, hbij, hFc, hFe⟩ := exists_sweepData_same
      (hsame i h) (hT i) (hT' i)
      (show (T i).bracket ℤ (hT i) = (T' i).bracket ℤ (hT' i) by simp only [hsame i h])
      (x.1 i) (y.1 i) (Bₛ := Bₛ i) (B₂ := B₂ i)
      (summandState_moveSummand_of_ne hsame x _ _ h)
      ((moveState_of_ne hsame Bx {b} h).trans
        (summandState_moveSummand_of_ne hsame x {a} (hdeg a) h).symm)
      ((moveState_of_ne hsame Bx (insert b {a}) h).trans
        (summandState_moveSummand_of_ne hsame x {a} (hdeg a) h).symm)
    refine ⟨θ, hm, g, hmg, F, hF, fun q => by rw [hπsame i h]; exact hq q, fun w _ => hg w,
      fun w => ⟨w, rfl, rfl, hg w⟩, hbij.1, fun X => iff_of_true (hbij.2 X) h, hFc, ?_⟩
    rw [hf, slotFamily_of_ne h, sameMap, dif_pos (hsame i h)]
    exact hFe

include hk hs he hold ha hb hπsame hπ hfollow hφ in
/-- At the state with the small circle both maps are a saddle beside a disc, the first up to
sign. -/
theorem exists_corner_entry (hMs : M.s = s)
    (hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x))
    (hEa : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 = {a} → ∀ B B₂, B = {b} →
      B₂ = insert b {a} → IsEmpty (stateSmoothing (hT' i₀) B₂).Circle →
      ∀ (θ : (stateSmoothing (hT i₀) i.1).Circle ≃ (stateSmoothing (hT' i₀) B).Circle)
        (g : (stateSmoothing (hT' i₀) B₂).Circle → (stateSmoothing (hT' i₀) j.1).Circle),
      ∃ (f : Cobordism (stateSmoothing (hT i₀) i.1) (stateSmoothing (hT' i₀) j.1))
        (hf : f.IsUndotted),
        f.components = (sweepComponents (hT' i₀) B B₂).map (ComponentData.map
            (atomMap (S := stateSmoothing (hT i₀) i.1) (T := stateSmoothing (hT' i₀) j.1)
              θ.symm g id)) +
          (Finset.univ : Finset (stateSmoothing (hT' i₀) j.1).Circle).val.map
            (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
        (E.f r i j : (⟨stateSmoothing (hT i₀) i.1⟩ : UndottedCob ℤ _) ⟶
          ⟨stateSmoothing (hT' i₀) j.1⟩) = UndottedCob.ofCobordism f hf)
    {r : ℤ} (x : TensorLayer ℤ T hT r) :
    ∃ m : ℕ, (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x)
          (c'.layerEquiv hT' r (moveSummand hsame x {a} (hdeg a))) =
        ((-1) ^ m : ℤ) • chainEntry ℤ hD hD' φ r (c.layerEquiv hT r x)
          (c'.layerEquiv hT' r (moveSummand hsame x {a} (hdeg a))) := by
  classical
  set f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i) := slotFamily i₀ E with hf
  have hab : a ≠ b := hk.1
  have hAB : M.crossingA ≠ M.crossingB := fun h =>
    hab (eq_of_heq (Sigma.mk.inj (c'.crossing.injective (ha.trans (h.trans hb.symm)))).2)
  set y := moveSummand hsame x {a} (hdeg a)
  let Bx : ∀ i, Finset (Fin (T i).numCrossings) := fun i => summandState (x.1 i)
  let Bₛ := moveState hsame Bx {b}
  let B₂ := moveState hsame Bx (insert b {a})
  have hper := fun i => c.exists_corner_data c' hsame hk hs he hdeg hπsame hπ E hsign hEa x i
  choose θ hm g hmg F hF hq hoff hcover hinj hrange hFc hFe using hper
  obtain ⟨m, G, hG, hcomp, hmap⟩ := c.exists_map_entry_fill c' hD hD' f x y F hF hFe
  refine ⟨m, hmap.trans (congrArg _ ?_)⟩
  have hy : layerState (c'.layerEquiv hT' r y) =
      insert M.crossingA ((layerState (c.layerEquiv hT r x)).image M.old) :=
    (c.state_moveState_singleton c' hsame M hold _ a).trans (by rw [ha]; rfl)
  have hBs : c'.state Bₛ = insert M.crossingB ((layerState (c.layerEquiv hT r x)).image M.old) :=
    (c.state_moveState_singleton c' hsame M hold _ b).trans (by rw [hb]; rfl)
  refine Eq.trans ?_ ((hφ r _ _).trans ((if_neg fun h => ?_).trans (if_pos hy))).symm
  swap
  · have hmem : M.crossingA ∈ layerState (c'.layerEquiv hT' r y) := by
      rw [hy]; exact Finset.mem_insert_self _ _
    rw [h] at hmem
    exact (Finset.mem_insert.1 hmem).elim hAB (crossingA_notMem_image M _)
  refine Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_))
  rw [hcomp]
  have hsmall := fun q => c'.mem_range_injectCircle_iff_ne_slot hT' hD' hk hs
    (B' := fun i => summandState (y.1 i)) (summandState_moveSummand_self hsame x _ _)
    (subsingleton_cornerCircle (hT' i₀) hk hs he hsign) g hmg hrange q
  simp only [ha, ← hMs] at hsmall
  refine (c.spanned_components_saddle_discs c' hT hT' hD hD' (hfollow Bx) g hmg hoff hcover θ hm
    hq hinj (fun i => ?_) ?_ F hFc _ (fun C X => ?_) _ (fun z => ?_)).symm
  · exact eq_or_covBy_moveState hsame Bx hab i
  · exact c'.joinedState_moveState_covBy hsame Bx hab
  · refine exists_congr fun p => exists_congr fun q => ?_
    refine (and_congr (and_congr ?_ ?_) Iff.rfl).trans and_assoc
    · rw [hBs]
      exact markedCircle_eq_iff hD' _ _ _
    · exact (not_congr (markedCircle_eq_iff hD' _ q _)).trans (hsmall q).symm
  · rcases z with z | z | z
    · rfl
    · rfl
    · rfl

include hold ha hb in
omit [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle]
  [IsEmpty (stateSmoothing (hT' i₀) (insert b {a})).Circle] in
/-- The map of the cuts reaches only the two states of the move. -/
theorem map_entry_eq_zero
    (hE0 : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 ≠ {b} → j.1 ≠ {a} → E.f r i j = 0)
    {r : ℤ} (x : TensorLayer ℤ T hT r) (B : (VirtualTangleDiagram.ofLinkDiagram D').Layer r)
    (h₁ : B.1 ≠ insert M.crossingB ((layerState (c.layerEquiv hT r x)).image M.old))
    (h₂ : B.1 ≠ insert M.crossingA ((layerState (c.layerEquiv hT r x)).image M.old)) :
    (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x) B = 0 := by
  obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective B
  refine c.map_slot_entry_eq_zero hsame c' hD hD' E x y (or_iff_not_imp_left.2 fun hoff => ?_)
  simp only [not_exists, not_not] at hoff
  by_cases hfst : (x.1 i₀).1 = (y.1 i₀).1
  swap
  · exact HomologicalComplex.homEntry_of_ne _ hfst
  have hne : ∀ z, z = a ∨ z = b → summandState (y.1 i₀) ≠ {z} := fun z hz hyz => by
    have hB : c'.state (fun i => summandState (y.1 i)) =
        insert (c'.crossing ⟨i₀, z⟩) ((c.state fun i => summandState (x.1 i)).image M.old) := by
      rw [← c.state_moveState_singleton c' hsame M hold]
      congr 1
      funext i
      rcases eq_or_ne i i₀ with rfl | h
      · rw [moveState_self, hyz]
      · rw [moveState_of_ne hsame _ _ h, hoff i h]
    rcases hz with rfl | rfl
    · exact h₂ (hB.trans (by rw [ha]; rfl))
    · exact h₁ (hB.trans (by rw [hb]; rfl))
  revert hne
  generalize y.1 i₀ = w at hfst ⊢
  generalize x.1 i₀ = v at hfst ⊢
  obtain ⟨u, U⟩ := v
  obtain ⟨u', U'⟩ := w
  subst hfst
  intro hne
  rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
  exact hE0 _ U U' (fun e => hne b (.inr rfl) e) fun e => hne a (.inl rfl) e

omit hdeg E in
include hk hs he hold ha hb hπsame hπ hfollow hφ in
/-- **A second move through cuts.** The formal map of a second move that respects two cuts is, up
to one sign, their map of a homotopy equivalence of degree zero at the hole of the move. -/
theorem exists_map_eq_or_eq_neg_bigon (hMs : M.s = s)
    (hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x)) :
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (c.map c' hD hD' (slotFamily i₀ E.hom) = φ ∨ c.map c' hD hD' (slotFamily i₀ E.hom) = -φ) := by
  classical
  obtain ⟨E, hE₁, hE₂, hentry⟩ :=
    exists_bigonPiece_equiv (R := ℤ) (hT' i₀) (hT i₀) hk hs he hsign
  refine ⟨E, hE₁, hE₂, ?_⟩
  have hab : a ≠ b := hk.1
  obtain ⟨-, hd'⟩ := exists_circleSquare_of_isBigon (hT' i₀) hk hs he hsign
  have hdeg : ∀ z : Fin (T' i₀).numCrossings,
      ((({z} : Finset (Fin (T' i₀).numCrossings)).card : ℤ) - (T' i₀).numNegative) =
        -(T i₀).numNegative := fun z => by
    simp only [Finset.card_empty, Nat.cast_zero] at hd'
    rw [Finset.card_singleton]
    push_cast
    linarith
  have hnotA := crossingA_notMem_image M
  have hnotB := crossingB_notMem_image M
  have hAB : M.crossingA ≠ M.crossingB := fun h =>
    hab (eq_of_heq (Sigma.mk.inj (c'.crossing.injective (ha.trans (h.trans hb.symm)))).2)
  have hneg : ((T' i₀).numNegative : ℤ) = (T i₀).numNegative + 1 := by
    simp only [Finset.card_empty, Nat.cast_zero] at hd'
    linarith
  have hnum := fun {r} x {z} hz => c.card_insert_old c' hsame M hneg (r := r) x (z := z) hz
  -- the states of the move
  let σ : ∀ r, (VirtualTangleDiagram.ofLinkDiagram D).Layer r →
      (VirtualTangleDiagram.ofLinkDiagram D').Layer r :=
    fun r x => ⟨insert M.crossingB ((layerState x).image M.old), hnum x (hnotB _)⟩
  let τ : ∀ r, (VirtualTangleDiagram.ofLinkDiagram D).Layer r →
      (VirtualTangleDiagram.ofLinkDiagram D').Layer r :=
    fun r x => ⟨insert M.crossingA ((layerState x).image M.old), hnum x (hnotA _)⟩
  have hout : ∀ r x, M.crossingA ∉ (σ r x).1 := fun r x h =>
    (Finset.mem_insert.1 h).elim hAB (hnotA _)
  let υ : ∀ r, (VirtualTangleDiagram.ofLinkDiagram D).Layer r →
      (VirtualTangleDiagram.ofLinkDiagram D').Layer (r + 1) :=
    fun r x => ⟨insert M.crossingA (σ r x).1, by
      rw [show (insert M.crossingA (σ r x).1).card = (σ r x).1.card + 1 from
        Finset.card_insert_of_notMem (hout r x)]
      have := (σ r x).2
      push_cast
      linarith⟩
  -- one sign
  have hσ' : ∀ r (x : TensorLayer ℤ T hT r), σ r (c.layerEquiv hT r x) =
      c'.layerEquiv hT' r (moveSummand hsame x {b} (hdeg b)) := fun r x =>
    Subtype.ext (((c.state_moveState_singleton c' hsame M hold _ b).trans (by rw [hb]; rfl)).symm)
  have hτ' : ∀ r (x : TensorLayer ℤ T hT r), τ r (c.layerEquiv hT r x) =
      c'.layerEquiv hT' r (moveSummand hsame x {a} (hdeg a)) := fun r x =>
    Subtype.ext (((c.state_moveState_singleton c' hsame M hold _ a).trans (by rw [ha]; rfl)).symm)
  have hiso : ∀ r (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r),
      ∃ e : (((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD).X r).X B ≅
          (((VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD').X r).X (σ r B),
        (c.map c' hD hD' (slotFamily i₀ E.hom)).f r B (σ r B) = e.hom ∧
          (φ.f r B (σ r B) = e.hom ∨ φ.f r B (σ r B) = -e.hom) := by
    intro r B
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    rw [hσ']
    obtain ⟨m, θ, hψ, hθ⟩ := c.exists_straight_entry c' hD hD' hsame M hk hs he hdeg hold hb
      hπsame hπ hfollow hφ E.hom (fun r i j h => (hentry r i j).1 h) x
    refine ⟨UndottedCob.signedIso m
        (UndottedCob.relabelIso θ (Cobordism.matching_eq_of_isEmpty _ _)),
      hψ, ?_⟩
    show chainEntry ℤ hD hD' φ r _ _ = ((-1) ^ m : ℤ) • _ ∨
      chainEntry ℤ hD hD' φ r _ _ = -(((-1) ^ m : ℤ) • _)
    rcases neg_one_pow_eq_or ℤ m with hm | hm <;> rw [hm]
    · exact .inl (hθ.trans (one_smul ℤ _).symm)
    · exact .inr (hθ.trans ((neg_neg _).symm.trans (congrArg Neg.neg (neg_one_smul ℤ _).symm)))
  choose iso hψσ hφσ using hiso
  refine (eq_or_eq_neg_of_pair_entries hD' φ (c.map c' hD hD' (slotFamily i₀ E.hom)) σ τ iso
    ?_ ?_ ?_ ?_ υ ?_ ?_ hψσ
    hφσ ?_ ?_ ?_).imp Eq.symm fun h => (neg_eq_iff_eq_neg.2 h).symm
  · intro r x y hcov
    obtain ⟨u, hu, e⟩ := Finset.covBy_iff_exists_insert.1 hcov
    exact insert_image_covBy M.isErasure.1 (fun ⟨v, hv⟩ => hnotB {v}
      (Finset.mem_image.2 ⟨v, Finset.mem_singleton_self v, hv⟩)) hcov
  · intro r x y h
    have h' : insert M.crossingB ((layerState x).image M.old) =
        insert M.crossingB ((layerState y).image M.old) := congrArg Subtype.val h
    have := congrArg (fun v => Finset.erase v M.crossingB) h'
    simp only [Finset.erase_insert (hnotB _)] at this
    exact Subtype.ext (Finset.image_injective M.isErasure.1 this)
  · intro r x y h
    have h' : M.crossingB ∈ (τ r y).1 := h ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.1 h').elim (Ne.symm hAB) (hnotB _)
  · intro r x y h
    exact (Finset.mem_insert.1 (h.le (Finset.mem_insert_self _ _))).elim hAB (hnotA _)
  · intro r x
    exact Finset.covBy_insert (hout r x)
  · intro r x z
    have hA : M.crossingA ∈ (υ r x).1 := Finset.mem_insert_self _ _
    have hB : M.crossingB ∈ (υ r x).1 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact ⟨fun h => (Finset.mem_insert.1 (h ▸ hA : M.crossingA ∈ (σ (r + 1) z).1)).elim hAB
        (hnotA _),
      fun h => (Finset.mem_insert.1 (h ▸ hB : M.crossingB ∈ (τ (r + 1) z).1)).elim (Ne.symm hAB)
        (hnotB _)⟩
  · intro r B
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    rw [hτ']
    obtain ⟨m, hm⟩ := c.exists_corner_entry c' hD hD' hsame M hk hs he hdeg hold ha hb hπsame hπ
      hfollow hφ E.hom hMs hsign (fun r i j h => (hentry r i j).2.2 h) x
    rw [hm]
    show chainEntry ℤ hD hD' φ r _ _ = _ ∨ chainEntry ℤ hD hD' φ r _ _ = _
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h]
    · exact .inl (one_smul ℤ _).symm
    · exact .inr ((neg_neg _).symm.trans (congrArg Neg.neg (neg_one_smul ℤ _).symm))
  · intro r B B' h₁ h₂
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    exact c.map_entry_eq_zero c' hD hD' hsame M hold ha hb E.hom
      (fun r i j => (hentry r i j).2.1) x B' (fun h => h₁ (Subtype.ext h))
      fun h => h₂ (Subtype.ext h)
  · intro r B B' h₁ h₂
    exact (hφ r B B').trans ((if_neg fun h => h₁ (Subtype.ext h)).trans
      (if_neg fun h => h₂ (Subtype.ext h)))

end Canon.BarNatan.Cut

end
