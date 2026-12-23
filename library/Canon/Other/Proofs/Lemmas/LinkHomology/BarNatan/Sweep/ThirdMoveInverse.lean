import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMove

/-!
# The part of the inverse of a third move that keeps the kept corner

The inverse of Bar-Natan's map of a third move can likewise be chosen so that it keeps the
smoothings away from the triangle and never turns the `1`-smoothing of `c` into the `0`-smoothing.
Where it keeps the smoothing of `c` it goes back along the inclusion on the slid side and forth
along that on the other.

## Main definitions

* `ReidemeisterThreeData.inverseMiddle`, `ReidemeisterThreeData.inverseKeptEntry`.

## Main results

* `ReidemeisterThreeData.exists_inverse_kept_map`: the inverse with these entries.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram exists_common_retraction_even exists_filtered_projection)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The state of the common retract with the smoothing of a state of the slid diagram at `c` and
away from the triangle. -/
def inverseMiddle (C : Finset (Fin D'.numCrossings)) : Finset (Fin D.numCrossings) :=
  M.middle ({x | M.samePlace x ∈ C} : Finset (Fin D.numCrossings))

/-- The sign of the way back to the retract from the slid diagram. -/
def inverseCollapseSign (C : Finset (Fin D'.numCrossings)) : k :=
  if M.samePlace M.crossingC ∈ C ∨ M.samePlace M.crossingA ∉ C then 1 else -1

/-- The entry of the inverse of a third move between states with one smoothing at `c`. -/
def inverseKeptEntry (C : Finset (Fin D'.numCrossings)) (B : Finset (Fin D.numCrossings)) :
    StateHom k hD' hD C B :=
  M.inverseCollapseSign k C •
    (linkEntry k hD' hD C (M.inverseMiddle C) ((M.rightLink (M.inverseMiddle C) C).map flip) ≫
      linkEntry k hD hD (M.inverseMiddle C) B (M.leftLink (M.inverseMiddle C) B))

variable {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

theorem inverseMiddle_blockState' : M.inverseMiddle (M.blockState' i q B) =
    if i then M.blockState true q.swap B else M.blockState false (true, false) B := by
  obtain ⟨ho, ha, hb, hc⟩ := M.mem_blockState' (i := i) (q := q) (B := B)
  rw [inverseMiddle, show ({x | M.samePlace x ∈ M.blockState' i q B} : Finset _) =
    M.blockState i q.swap B from M.eq_blockState (fun x => by simp [ho x]) (by simp [ha])
      (by simp [hb]) (by simp [hc]), middle_blockState]

/-- Matched blocks without a sign go back by the inverse identifications. -/
theorem signedIso_zero_inv {σ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)}
    (N : LocalMatch (ofLinkDiagram D).toUnorientedVirtualTangleDiagram
      (ofLinkDiagram D').toUnorientedVirtualTangleDiagram M.outerEmb M.outerEmb' σ σ' Empty) :
    (N.signedIso hD hD' k 0).inv = Mat_.diagonal fun B => (N.iso₀ (k := k) hD hD' B).inv := by
  show Mat_.diagonal (fun B => (negOnePowIso _ 0 ≪≫ N.iso₀ hD hD' B).inv) = _
  simp [negOnePowIso]

/-- In the layer of the isotopy the way back is the inverse renaming. -/
theorem linkEntry_flip_rightLink_layer (q : Bool × Bool) (B : Finset M.Outer) :
    linkEntry k hD' hD (M.blockState' true q.swap B) (M.blockState true q B)
        ((M.rightLink (M.blockState true q B) (M.blockState' true q.swap B)).map flip) =
      ((M.isTriangleMove.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).inv := by
  have hc := (M.mem_blockState (i := true) (q := q) (B := B)).2.2.2.2 rfl
  refine Eq.trans ?_ (relabelIso_inv_eq_pointSurface k hD hD' (φ := M.isotopyPoint) _ ?_ _).symm
  · simp only [rightLink, M.image_blockState, if_pos hc, if_true, Option.map_some]
    rfl
  · exact circleEquiv_closedCircleOf hD hD' _ B _ (M.isotopyPoint_eq ▸
      M.follows_placeMap hD true q.swap (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
        (fun s hs => (modelSlot_fixed s hs).2) M.circlesAgree_isotopy)
      fun j => (congrFun M.isotopyPoint_eq (inr j)).trans rfl

/-- The circles of the middle states correspond along the points of the bigon. -/
theorem circleEquiv_bigonPoint (B : Finset M.Outer) (p : MarkedPoint D.toUnorientedDiagram) :
    ((M.isTriangleMove.middleEquiv.localMatch.circleEquiv hD hD' B).trans (Equiv.sumEmpty _ _))
        (closedCircleOf hD (M.blockState false (true, false) B) p) =
      closedCircleOf hD' (M.blockState' false (true, false) B) (M.bigonPoint p) :=
  circleEquiv_closedCircleOf hD hD' M.isTriangleMove.middleEquiv B M.bigonPoint
    (M.bigonPoint_eq ▸ M.follows_placeMap hD false (true, false)
      UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_bigon)
    (fun j => (congrFun M.bigonPoint_eq (inr j)).trans rfl) p

theorem insert_erase_middle (B : Finset M.Outer) :
    insert (M.samePlace M.crossingB)
        ((M.blockState' false (false, true) B).erase (M.samePlace M.crossingA)) =
      M.blockState' false (true, false) B := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ho', -, -, hc'⟩ := M.mem_blockState' (i := false) (q := (false, true)) (B := B)
  refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
  · simp [ho' x, M.samePlace_injective.eq_iff, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
      show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
  · simp [M.samePlace_injective.eq_iff, hab]
  · simp
  · simp [hc', M.samePlace_injective.eq_iff, hac.symm, hbc.symm]

/-- From the straight state of the slid triangle the way back is the inverse renaming. -/
theorem linkEntry_flip_rightLink_middle (B : Finset M.Outer) :
    linkEntry k hD' hD (M.blockState' false (true, false) B) (M.blockState false (true, false) B)
        ((M.rightLink (M.blockState false (true, false) B)
          (M.blockState' false (true, false) B)).map flip) =
      (M.isTriangleMove.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).inv := by
  have hc := (M.mem_blockState (i := false) (q := (true, false)) (B := B)).2.2.2
  refine Eq.trans ?_ (relabelIso_inv_eq_pointSurface k hD hD' (φ := M.bigonPoint) _
    (M.circleEquiv_bigonPoint hD hD' B) _).symm
  rw [rightLink]
  simp only [M.image_blockState, Prod.swap_prod_mk, M.insert_erase_middle,
    if_neg (fun h => Bool.noConfusion (hc.1 h) : M.crossingC ∉ M.blockState false (true, false) B),
    if_true, Option.map_some]
  rfl

/-- From the state with the small circle of the slid triangle the way back is the death of that
circle, the saddle and the inverse renaming. -/
theorem linkEntry_flip_rightLink_small (B : Finset M.Outer) :
    linkEntry k hD' hD (M.blockState' false (false, true) B) (M.blockState false (true, false) B)
        ((M.rightLink (M.blockState false (true, false) B)
          (M.blockState' false (false, true) B)).map flip) =
      M.isTriangleMove.symm.collapseCircle hD' k B ≫
        (M.isTriangleMove.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).inv := by
  have hm := M.isTriangleMove.symm
  have hc := (M.mem_blockState (i := false) (q := (true, false)) (B := B)).2.2.2
  have hne : M.blockState' false (false, true) B ≠
      M.blockState' false (true, false) B := fun e => by
    have h := (M.mem_blockState' (i := false) (q := (false, true)) (B := B)).2.1
    rw [e] at h
    exact Bool.noConfusion ((M.mem_blockState' (i := false) (q := (true, false)) (B := B)).2.1.1
      (h.2 rfl))
  have hcut := hm.isCuts.2.1
  have hbt : markedCircle (M.slidPoint (inl (M.crossingB, M.t)))
      (M.blockState' false (false, true) B) =
      markedCircle (inl (M.slidCornerEmb 0, M.slidBase 0 + orientSlot M.clockwise 0))
        (M.blockState' false (false, true) B) := by
    rw [M.slidPoint_inl]
    refine markedCircle_eq_of_local hD' B (.symm _ _ ?_)
    have e := M.isTriangleMove.slide.map_corner (1, 0)
    rw [M.cornerPlace_eq, show UnorientedVirtualTangleDiagram.Triangle.slide (1, 0) = (0, 1)
      from rfl] at e
    have e' : inl (M.slideEquiv (M.crossingB, M.t)) =
        cornerPlace (D := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
          M.clockwise M.slidCornerEmb M.slidBase (0, 1) := by
      rw [← M.localSlot_eq.2.2.2.2.2.1]
      exact e
    exact e' ▸ hm.small_corner.1
  refine Eq.trans ?_ (Eq.trans (cap_comp_saddle_comp_relabel k hD hD'
    (joinState_covBy_of_local (hm.not_mem _ _) hm.covBy_first.1 B) (φ := M.bigonPoint)
    (B := M.blockState false (true, false) B)
    ((M.isTriangleMove.middleEquiv.localMatch.circleEquiv hD hD' B).trans (Equiv.sumEmpty _ _))
    (M.circleEquiv_bigonPoint hD hD' B)
    (M.isTriangleMove.middleEquiv.localMatch.matching_eq hD hD' B)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hD' hD' B)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hD' hD' B)
    (inl (M.slidCornerEmb 0, M.slidBase 0 + orientSlot M.clockwise 0))
    (fun z hz => hcut.circleEquiv_of_ne (hm.not_mem _ _) (hm.not_mem _ _) hD' B hz)
    ?_).symm ?_)
  · rw [rightLink]
    simp only [M.insert_erase_middle, if_neg hne,
      if_neg (fun h => Bool.noConfusion (hc.1 h) : M.crossingC ∉ M.blockState false
          (true, false) B),
      M.image_blockState, Prod.swap_prod_mk, if_true, Option.map_some]
    have hS : insert (M.samePlace M.crossingB)
        (((M.blockState false (true, false) B).image M.samePlace).erase
          (M.samePlace M.crossingA)) = M.blockState' false (true, false) B := by
      rw [M.image_blockState]; exact M.insert_erase_middle B
    exact pointSurface_congr k hD' hD
      (fun q p h => ⟨q, p, ⟨Eq.mp (congrArg (fun X => markedCircle _ X = markedCircle q X) hS) h.1,
        fun e => h.2 (e.trans hbt.symm)⟩, rfl, rfl⟩)
      fun q p h => ⟨q, p, ⟨Eq.mp (congrArg (fun X => markedCircle _ X = markedCircle q X) hS.symm)
        h.1, fun e => h.2 (e.trans hbt)⟩, rfl, rfl⟩
  · rintro (x | j)
    · obtain ⟨x' | j, hx', hS, hU⟩ := hm.exists_off_small_empty (inl x)
      · exact ⟨inl x', markedCircle_ne_of_closed hD' (hm.not_mem _ _) B hcut.closed hx',
          (markedCircle_eq_of_local hD' B hS).symm, (markedCircle_eq_of_local hD' B hU).symm⟩
      · exact j.elim0
    · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
  · simp only [IsTriangleMove.collapseCircle, Category.assoc]
    rfl

/-- Nothing links the middle state to a state of the slid square other than the two in which `a`
and `b` differ. -/
theorem linkEntry_flip_rightLink_corner (hq : q.1 = q.2) :
    linkEntry k hD' hD (M.blockState' false q B) (M.blockState false (true, false) B)
      ((M.rightLink (M.blockState false (true, false) B) (M.blockState' false q B)).map flip) =
        0 := by
  have hc := (M.mem_blockState (i := false) (q := (true, false)) (B := B)).2.2.2
  obtain ⟨-, ha, hb, -⟩ := M.mem_blockState' (i := false) (q := q) (B := B)
  have key : ∀ q' : Bool × Bool, q'.1 ≠ q'.2 →
      M.blockState' false q B ≠ M.blockState' false q' B := fun q' h e => h <| by
    obtain ⟨-, ha', hb', -⟩ := M.mem_blockState' (i := false) (q := q') (B := B)
    rw [← e] at ha' hb'
    exact (Bool.eq_iff_iff.2 (hb'.symm.trans hb)).trans
      (hq.trans (Bool.eq_iff_iff.2 (ha.symm.trans ha')))
  rw [rightLink]
  simp only [M.insert_erase_middle, M.image_blockState, Prod.swap_prod_mk,
    if_neg (fun h => Bool.noConfusion (hc.1 h) : M.crossingC ∉ M.blockState false (true, false) B),
    if_neg (key (true, false) (by decide)), if_neg (key (false, true) (by decide))]
  rfl

/-- A row at a block of states of the slid diagram is the row at the state. -/
theorem blockInclusion'_comp_apply {N : Mat_ (UndottedCob k 0)} (G : allStates k hD' ⟶ N)
    (B : Finset M.Outer) (C : N.ι) :
    (M.blockInclusion' k hD' i q ≫ G) B C = G (M.blockState' i q B) C := by
  have e : M.blockInclusion' k hD' i q = Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD'
      (M.blockState' i q B)⟩ : UndottedCob k 0)) ≫ M.blockInclusion' k hD' i q :=
    ((congrArg (· ≫ _) (Mat_.diagonal_id _)).trans (Category.id_comp _)).symm
  have h : ∀ S, M.blockState' i q B ≠ S → (Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD'
      (M.blockState' i q B)⟩ : UndottedCob k 0)) ≫ M.blockInclusion' k hD' i q) B S = 0 :=
    fun _ hS => diagonal_comp_layer_ι_of_ne
      (L := fun j => triangleState M.slidCornerEmb M.slidBase j) (q := q)
      (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool)) _ B hS
  rw [e]
  refine (Mat_.comp_apply_of_unique_left _ G (M.blockState' i q B) fun S hS =>
    h S (Ne.symm hS)).trans ?_
  refine (congrArg (· ≫ G (M.blockState' i q B) C) (diagonal_comp_layer_ι
      (L := fun j => triangleState M.slidCornerEmb M.slidBase j) (q := q)
      (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool)) _ B
      M.blockSign_blockState.2)).trans ?_
  exact Category.id_comp _

/-- The states linked from a state by the inclusion differ from it at `a` and `b` only. -/
theorem mem_of_leftLink {S A : Finset (Fin D.numCrossings)} (h : M.leftLink S A ≠ none)
    {x : Fin D.numCrossings} (ha : x ≠ M.crossingA) (hb : x ≠ M.crossingB) : x ∈ A ↔ x ∈ S := by
  rw [leftLink] at h
  split_ifs at h with h₁ h₂
  · rw [h₁]
  · rw [h₂.2]
    simp [ha, hb]
  · exact absurd rfl h

/-- A map given by the rows at the kept layer and, below it, by the projection of the slid square
and the row of the middle state has the inverse kept entries wherever it does not raise `c`. -/
theorem apply_eq_inverseKeptEntry {G : allStates k hD' ⟶ allStates k hD}
    {ξ : ∀ q, blockStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase true q) ⟶
      allStates k hD}
    {η : blockStates M.outerEmb' k hD'
      (triangleState M.slidCornerEmb M.slidBase false (true, false)) ⟶ allStates k hD}
    (hξ : ∀ q B A, ξ q B A =
      linkEntry k hD' hD (M.blockState' true q B) (M.blockState true q.swap B)
          ((M.rightLink (M.blockState true q.swap B) (M.blockState' true q B)).map flip) ≫
        linkEntry k hD hD (M.blockState true q.swap B) A
          (M.leftLink (M.blockState true q.swap B) A))
    (hη : ∀ B A, η B A =
      (M.isTriangleMove.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).inv ≫
        linkEntry k hD hD (M.blockState false (true, false) B) A
          (M.leftLink (M.blockState false (true, false) B) A))
    (h₁ : ∀ q, M.blockInclusion' k hD' true q ≫ G = ξ q)
    (h₀ : ∀ q B A, (∀ a, ξ a B A = 0) → (M.blockInclusion' k hD' false q ≫ G) B A =
      ((layerStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase false)).ι q ≫
        M.isTriangleMove.symm.squareProjection hD' k ≫ η) B A)
    {C : Finset (Fin D'.numCrossings)} {A : Finset (Fin D.numCrossings)}
    (hCA : M.samePlace M.crossingC ∈ C ∨ M.crossingC ∉ A ∨ ¬M.AgreeOutside A C) :
    G C A = M.inverseKeptEntry k hD hD' C A := by
  have hord : ∀ l ∈ triangleState M.slidCornerEmb M.slidBase false (false, false),
      M.slidCornerEmb 0 < l ∧ M.slidCornerEmb 1 < l := fun l hl => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hl
    have h := M.isTriangleMove.symm.mem_iff (i := false) (q := (false, false))
    have hs : ∀ j, M.slidCornerEmb j = M.samePlace (M.corner (Equiv.swap 0 1 j)) := fun j =>
      congrArg (Fin.cast M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 j)
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · exact absurd (h.1.1 hl) (by simp)
    · exact absurd (h.2.1.1 hl) (by simp)
    · rw [hs, hs, hs]
      exact ⟨M.corner_lt_corner (j := 1) (k := 2) (by decide),
        M.corner_lt_corner (j := 0) (k := 2) (by decide)⟩
  obtain ⟨hid, hcollapse, hzero⟩ :=
    M.isTriangleMove.symm.ι_comp_squareProjection (k := k) hD' hord
  obtain ⟨⟨i, q, B⟩, e⟩ :=
    (M.isTriangleMove.symm.bijective_triangleState (Equiv.refl Bool)).surjective C
  obtain rfl : M.blockState' i q B = C := e
  obtain ⟨ho, ha, hb, hcC⟩ := M.mem_blockState' (i := i) (q := q) (B := B)
  rw [← M.blockInclusion'_comp_apply k hD' G B A, inverseKeptEntry, inverseMiddle_blockState',
    inverseCollapseSign]
  cases i
  swap
  · refine (congrFun (congrFun (h₁ q) B) A).trans ((hξ q B A).trans ?_)
    rw [if_pos rfl, if_pos (.inl (hcC.2 rfl)), one_smul]
  refine (h₀ q B A fun a => (hξ a B A).trans ?_).trans ?_
  · refine (congrArg (_ ≫ linkEntry k hD hD (M.blockState true a.swap B) A ·)
      (?_ : M.leftLink (M.blockState true a.swap B) A = none)).trans Limits.comp_zero
    by_contra hne
    have hmem := fun x => M.mem_of_leftLink (x := x) hne
    rcases hCA with h | h | h
    · simpa using hcC.1 h
    · exact h ((hmem _ M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm).2
        (M.mem_blockState.2.2.2.2 rfl))
    · exact h fun x hx => ((ho ⟨x, hx⟩).trans (M.mem_blockState.1 ⟨x, hx⟩).symm).trans
        (hmem x (Ne.symm (hx 0)) (Ne.symm (hx 1))).symm
  rw [if_neg (by simp : ¬(false = true)), if_congr (or_iff_right fun h => by simpa using hcC.1 h)
    rfl rfl]
  have hker : ∀ q : Bool × Bool, q.1 = q.2 →
      ((layerStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase false)).ι q ≫
        M.isTriangleMove.symm.squareProjection hD' k ≫ η) = 0 := fun q hq => by
    rw [reassoc_of% hzero q hq, Limits.zero_comp]
  obtain ⟨_ | _, _ | _⟩ := q
  · refine (congrFun (congrFun (hker _ rfl) B) A).trans ?_
    rw [M.linkEntry_flip_rightLink_corner k hD hD' (q := (false, false)) rfl, Limits.zero_comp,
      smul_zero]
    rfl
  · rw [if_neg fun h => h (ha.2 rfl), M.linkEntry_flip_rightLink_small k hD hD', neg_one_smul,
      Category.assoc]
    refine (congrFun (congrFun (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ η) hcollapse)).trans (Preadditive.neg_comp _ _)) B) A).trans ?_
    exact congrArg Neg.neg
      ((Mat_.diagonal_comp (M.isTriangleMove.symm.collapseCircle hD' k) η B A).trans
        (congrArg (M.isTriangleMove.symm.collapseCircle hD' k B ≫ ·) (hη B A)))
  · rw [if_pos fun h => by simpa using ha.1 h, M.linkEntry_flip_rightLink_middle k hD hD', one_smul]
    exact (congrFun (congrFun (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hid)).trans
      (Category.id_comp η)) B) A).trans (hη B A)
  · refine (congrFun (congrFun (hker _ rfl) B) A).trans ?_
    rw [M.linkEntry_flip_rightLink_corner k hD hD' (q := (true, true)) rfl, Limits.zero_comp,
      smul_zero]
    rfl

open Classical in
/-- The inverse of Bar-Natan's map of a third move can be chosen to keep the smoothings away from
the triangle and the `1`-smoothing of `c`; where it keeps the smoothing of `c` its entries are the
inverse kept ones. -/
theorem exists_inverse_kept_map :
    ∃ (φ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD)
      (G : allStates k hD' ⟶ allStates k hD),
    IsDegreeZero k hD' hD G ∧
      (∀ r S S', chainEntry k hD' hD φ r S S' = G (layerState S) (layerState S')) ∧
      (ReidemeisterMove.three M).IsFormalInverseMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
      ∀ C A, (M.samePlace M.crossingC ∈ C ∨ M.crossingC ∉ A ∨ ¬M.AgreeOutside A C) →
        G C A = M.inverseKeptEntry k hD hD' C A := by
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨-, hg⟩, hf', -⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩, P, Q,
      hPQ⟩ :=
    exists_common_retraction_even (k := k) M.isTriangleMove hD hD' M.numNegative_eq
      M.triangleBase_two
  obtain ⟨layer, mid⟩ := M.linkEntry_rows k hD hD' hX hX' hY hY'
  let θ := M.isTriangleMove.layersIso hD hD' k
  let μ := M.isTriangleMove.middleIso hD hD' k
  obtain ⟨p, hc, hgp, hps, hph, hp₁, hp₀⟩ := exists_filtered_projection M.isTriangleMove.symm hD'
    (M.isTriangleMove.third.trans M.triangleBase_two) R' hR'.supported_f hf'
    (X := θ.inv ≫ X) (Y := μ.inv ≫ Y)
    ((Category.assoc _ _ _).trans ((congrArg (θ.inv ≫ ·) hX').trans (Iso.inv_hom_id_assoc _ _)))
    ((Category.assoc _ _ _).trans ((congrArg (μ.inv ≫ ·) hY').trans (Iso.inv_hom_id_assoc _ _)))
    (P := P ≫ θ.hom) (Q := Q ≫ μ.hom) (by simpa using hPQ)
  have hG : IsDegreeZero k hD' hD (p ≫ R.g) := hps.comp hR.supported_g (add_zero 0)
  have hcomm : ∀ {A C E : Mat_ (UndottedCob k 0)} {d : A ⟶ A} {p : A ⟶ C} {dC : C ⟶ C}
      {g : C ⟶ E} {d' : E ⟶ E}, d ≫ p = p ≫ dC → dC ≫ g = g ≫ d' → d ≫ p ≫ g = (p ≫ g) ≫ d' :=
    fun h h' => by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hG (hcomm hc R.comm_g)
  have row : ∀ S, M.InSummand S → ∃ u : ∀ z, (⟨stateSmoothing hD S⟩ : UndottedCob k 0) ⟶ Z.X z,
      (∀ A, linkEntry k hD hD S A (M.leftLink S A) = ∑ z, u z ≫ R.g z A) ∧
      ∀ A, linkEntry k hD hD' S A (M.rightLink S A) = ∑ z, u z ≫ R'.g z A := by
    intro S hS
    obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := M.exists_blockState_eq hS
    · subst hi
      exact ⟨fun z => ((layerStates M.outerEmb k hD _).ι q ≫ X) B z,
        fun A => ((layer q B).1 A).symm.trans (Mat_.comp_apply _ _ _ _),
        fun A => ((layer q B).2 A).symm.trans (Mat_.comp_apply _ _ _ _)⟩
    · subst hi hq
      exact ⟨fun z => Y B z, fun A => ((mid B).1 A).symm.trans (Mat_.comp_apply _ _ _ _),
        fun A => ((mid B).2 A).symm.trans (Mat_.comp_apply _ _ _ _)⟩
  refine ⟨φ, p ≫ R.g, hG, hφ, fun r S S₁ hS => ?_,
    fun r S S' => (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr
      ((hph.comp_eq (c := 0) hg : IsHomogeneousMatrix 0 _) _ _), fun C A hCA => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := row _ hS
    exact sum_layer_comp_of_rows u hr hl (by rw [← Category.assoc, hgp, Category.id_comp])
      (fun A hA => (M.stateDegree_eq_of_rightLink k hD hD' hS hA).trans S.2) (layerState S₁)
  refine M.apply_eq_inverseKeptEntry k hD hD'
    (ξ := fun q => (layerStates M.outerEmb' k hD' _).ι q ≫ (θ.inv ≫ X) ≫ R.g)
    (η := (μ.inv ≫ Y) ≫ R.g) (fun q B A => ?_) (fun B A => ?_)
    (fun q => ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ R.g) (hp₁ q))).trans
      (Category.assoc _ _ _))
    (fun q B A h => hp₀ _ R.g q B A h) hCA
  · obtain ⟨q, rfl⟩ : ∃ q' : Bool × Bool, q'.swap = q := ⟨q.swap, q.swap_swap⟩
    rw [Prod.swap_swap]
    have e : (layerStates M.outerEmb' k hD' (triangleState M.slidCornerEmb M.slidBase true)).ι
          q.swap ≫ θ.inv =
        (M.isTriangleMove.layerIso hD hD' k q).inv ≫
          (layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase true)).ι q := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Limits.Bicone.ι_comp_isoOfEquiv_hom
        (F := fun q => blockStates M.outerEmb k hD (triangleState M.cornerEmb
            M.triangleBase true q))
        (F' := fun q => blockStates M.outerEmb' k hD'
          (triangleState M.slidCornerEmb M.slidBase true q))
        (Mat_.sigmaBicone_total _) (Mat_.sigmaBicone_total _) (Equiv.prodComm Bool Bool)
        (fun q => M.isTriangleMove.layerIso hD hD' k q) q).symm
    have hinv : invertedPairs (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
        (D' := (ofLinkDiagram D').toUnorientedVirtualTangleDiagram)
        (finCongr M.numCrossings_eq) (triangleState M.cornerEmb M.triangleBase true q) = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2)
    refine (congrFun (congrFun (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ R.g) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X) e).trans
        (Category.assoc _ _ _))))).trans (Category.assoc _ _ _)) B) A).trans ?_
    have hlayer : (M.isTriangleMove.layerIso hD hD' k q).inv = Mat_.diagonal fun B =>
        ((M.isTriangleMove.layerEquiv q).localMatch.iso₀ (k := k) hD hD' B).inv :=
      (congrArg (fun m => ((M.isTriangleMove.layerEquiv q).localMatch.signedIso hD hD' k m).inv)
        hinv).trans (M.signedIso_zero_inv k hD hD' _)
    refine (congrFun (congrFun (congrArg (· ≫ _) hlayer) B) A).trans
      ((Mat_.diagonal_comp _ _ B A).trans ?_)
    rw [M.linkEntry_flip_rightLink_layer k hD hD']
    exact congrArg (_ ≫ ·) ((layer q B).1 A)
  · refine (congrFun (congrFun (Category.assoc _ _ _) B) A).trans ?_
    show ((M.isTriangleMove.middleIso hD hD' k).inv ≫ Y ≫ R.g) B A = _
    have hmid : (M.isTriangleMove.middleIso hD hD' k).inv = Mat_.diagonal fun B =>
        (M.isTriangleMove.middleEquiv.localMatch.iso₀ (k := k) hD hD' B).inv :=
      (congrArg (fun m => (M.isTriangleMove.middleEquiv.localMatch.signedIso hD hD' k m).inv)
        (if_pos M.triangleBase_two)).trans (M.signedIso_zero_inv k hD hD' _)
    exact (congrFun (congrFun (congrArg (· ≫ _) hmid) B) A).trans
      ((Mat_.diagonal_comp _ _ B A).trans (congrArg (_ ≫ ·) ((mid B).1 A)))

end Canon.LinkHomology.ReidemeisterThreeData
