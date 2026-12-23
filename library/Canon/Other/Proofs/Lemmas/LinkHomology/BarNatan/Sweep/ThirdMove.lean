import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.CapSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SquareRows

/-!
# The part of a third move that keeps the kept corner

Bar-Natan's map of a third move can be chosen so that it keeps the smoothings away from the
triangle and never turns the `1`-smoothing of the kept corner `c` into the `0`-smoothing. Where it
keeps the smoothing of `c` it passes through a single state of the common retract: back along the
inclusion on the one side, forth along that on the other.

## Main definitions

* `ReidemeisterThreeData.middle`, `ReidemeisterThreeData.keptEntry`.

## Main results

* `ReidemeisterThreeData.exists_kept_map`: the map with these entries.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram exists_common_retraction_even exists_filtered_projection)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The state of the common retract with the smoothing of a state at `c` and away from the
triangle: the state itself if `c` is `1`-smoothed, `100` otherwise. -/
def middle (B : Finset (Fin D.numCrossings)) : Finset (Fin D.numCrossings) :=
  if M.crossingC ∈ B then B else insert M.crossingA (B.erase M.crossingB)

/-- The sign of the way back to the retract: the death of the small circle is negated. -/
def collapseSign (B : Finset (Fin D.numCrossings)) : k :=
  if M.crossingC ∈ B ∨ M.crossingA ∈ B then 1 else -1

/-- The entry of a third move between states with one smoothing at `c`. -/
def keptEntry (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    StateHom k hD hD' B B' :=
  M.collapseSign k B • (linkEntry k hD hD B (M.middle B) ((M.leftLink (M.middle B) B).map flip) ≫
    linkEntry k hD hD' (M.middle B) B' (M.rightLink (M.middle B) B'))

variable {i : Bool} {q : Bool × Bool} {B : Finset M.Outer}

theorem middle_blockState : M.middle (M.blockState i q B) =
    if i then M.blockState true q B else M.blockState false (true, false) B := by
  obtain ⟨ho, -, -, hc⟩ := M.mem_blockState (i := i) (q := q) (B := B)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  cases i
  · rw [middle, if_neg fun h => by simpa using hc.1 h, if_neg (by simp)]
    refine M.eq_blockState (fun x => ?_) ?_ ?_ ?_
    · simp [ho x, show x.1 ≠ M.crossingA from Ne.symm (x.2 0),
        show x.1 ≠ M.crossingB from Ne.symm (x.2 1)]
    · simp
    · simp [hab.symm]
    · simp [hc, hac.symm, hbc.symm]
  · rw [middle, if_pos (hc.2 rfl), if_pos rfl]

/-- The link of a state of the retract to itself, turned round, is the identity. -/
theorem linkEntry_flip_leftLink_self (S : Finset (Fin D.numCrossings)) :
    linkEntry k hD hD S S ((M.leftLink S S).map flip) = 𝟙 _ := by
  rw [leftLink, if_pos rfl]
  refine (pointSurface_congr k hD hD (R' := Eq) ?_ ?_).trans (pointSurface_eq_id k hD S)
  all_goals exact fun p q h => ⟨p, q, h.symm, rfl, rfl⟩

include hD in
/-- The marked side of the small circle is on the circle that the cut closes. -/
theorem markedCircle_small_corner (B : Finset M.Outer) :
    markedCircle (inl (M.crossingB, M.t)) (M.blockState false (false, true) B) =
      markedCircle (inl (M.cornerEmb 0, M.triangleBase 0 + orientSlot M.clockwise 0))
        (M.blockState false (false, true) B) := by
  refine markedCircle_eq_of_local hD B (.symm _ _ ?_)
  have e : cornerPlace (D := (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
      M.clockwise M.cornerEmb M.triangleBase (1, 0) = inl (M.crossingB, M.t) :=
    (M.cornerPlace_eq (1, 0)).trans (congrArg inl M.localSlot_eq.2.2.2.2.2.1)
  exact e ▸ M.isTriangleMove.small_corner.2

/-- Going back along the inclusion from the state with the small circle is the death of that
circle followed by the saddle. -/
theorem linkEntry_flip_leftLink_small (B : Finset M.Outer) :
    linkEntry k hD hD (M.blockState false (false, true) B) (M.blockState false (true, false) B)
        ((M.leftLink (M.blockState false (true, false) B)
          (M.blockState false (false, true) B)).map flip) =
      M.isTriangleMove.collapseCircle hD k B := by
  have hm := M.isTriangleMove
  obtain ⟨ho, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hne : M.blockState false (false, true) B ≠ M.blockState false (true, false) B := fun e => by
    have h := (M.mem_blockState (i := false) (q := (false, true)) (B := B)).2.1
    rw [e] at h
    simpa using h.1 (ha.2 rfl)
  have hsmall : insert M.crossingB ((M.blockState false (true, false) B).erase M.crossingA) =
      M.blockState false (false, true) B := by
    refine M.eq_blockState (fun x => ?_) ?_ ?_ ?_
    · simp [ho x, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
    · simp [hab]
    · simp
    · simp [hc, hac.symm, hbc.symm]
  rw [leftLink, if_neg hne, if_pos ⟨fun h => Bool.noConfusion (hc.1 h), hsmall.symm⟩]
  have hcut := hm.isCuts.2.1
  refine Eq.trans ?_ (Eq.trans (cap_comp_saddle_comp_relabel k hD hD
    (joinState_covBy_of_local (hm.not_mem _ _) hm.covBy_first.1 B) (φ := id)
    (B := M.blockState false (true, false) B) (Equiv.refl _) (fun _ => rfl)
    (Cobordism.matching_eq_of_isEmpty _ _)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).circleEquiv hD hD B)
    ((hcut.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).matching_eq hD hD B)
    (inl (M.cornerEmb 0, M.triangleBase 0 + orientSlot M.clockwise 0))
    (fun z hz => hcut.circleEquiv_of_ne (hm.not_mem _ _) (hm.not_mem _ _) hD B hz)
    ?_).symm ?_)
  · refine pointSurface_congr k hD hD (fun p z h => ?_) fun p z h => ?_
    · obtain ⟨rfl, hz⟩ := h
      exact ⟨p, p, ⟨rfl, fun e => hz (e.trans (M.markedCircle_small_corner hD B).symm)⟩, rfl, rfl⟩
    · exact ⟨p, p, ⟨rfl, fun e => h.2 (e.trans (M.markedCircle_small_corner hD B))⟩, rfl,
        ((closedCircleOf_eq_iff_markedCircle hD _ _).2 h.1).symm⟩
  · rintro (x | j)
    · obtain ⟨x' | j, hx', hS, hU⟩ := hm.exists_off_small_empty (inl x)
      · exact ⟨inl x', markedCircle_ne_of_closed hD (hm.not_mem _ _) B hcut.closed hx',
          (markedCircle_eq_of_local hD B hS).symm, (markedCircle_eq_of_local hD B hU).symm⟩
      · exact j.elim0
    · exact ⟨inr j, markedCircle_inr_ne_inl _ _ _, rfl, rfl⟩
  · refine congrArg (_ ≫ _ ≫ ·) ?_
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _)
    exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))

/-- From the other two states of the square there is no way back to the middle one. -/
theorem linkEntry_flip_leftLink_corner (hq : q.1 = q.2) :
    linkEntry k hD hD (M.blockState false q B) (M.blockState false (true, false) B)
      ((M.leftLink (M.blockState false (true, false) B) (M.blockState false q B)).map flip) =
        0 := by
  obtain ⟨-, ha, hb, hc⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  obtain ⟨-, ha', hb', -⟩ := M.mem_blockState (i := false) (q := q) (B := B)
  obtain ⟨hab, -, -⟩ := M.crossing_ne
  rw [leftLink, if_neg, if_neg]
  · rfl
  · rintro ⟨-, e⟩
    rw [e] at ha' hb'
    simp only [Finset.mem_insert, Finset.mem_erase, hab, ne_eq, not_true_eq_false, false_and,
      or_false, false_iff, Bool.not_eq_true, true_or, true_iff] at ha' hb'
    simp [ha', hb'] at hq
  · intro e
    rw [e] at ha' hb'
    simp only [ha, hb, true_iff, Bool.false_eq_true, false_iff, Bool.not_eq_true] at ha' hb'
    simp [ha', hb'] at hq

/-- A row at a block of states is the row at the state. -/
theorem blockInclusion_comp_apply {N : Mat_ (UndottedCob k 0)} (G : allStates k hD ⟶ N)
    (B : Finset M.Outer) (C : N.ι) :
    (M.blockInclusion k hD i q ≫ G) B C = G (M.blockState i q B) C := by
  have e : M.blockInclusion k hD i q = Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD
      (M.blockState i q B)⟩ : UndottedCob k 0)) ≫ M.blockInclusion k hD i q :=
    ((congrArg (· ≫ _) (Mat_.diagonal_id _)).trans (Category.id_comp _)).symm
  rw [e]
  refine (Mat_.comp_apply_of_unique_left _ G (M.blockState i q B) fun S hS =>
    (M.diagonal_comp_blockInclusion k hD _ B).2 S (Ne.symm hS)).trans ?_
  rw [(M.diagonal_comp_blockInclusion k hD _ B).1]
  exact Category.id_comp _

/-- The middle state differs from a state at `a` and `b` only. -/
theorem mem_middle {B : Finset (Fin D.numCrossings)} {x : Fin D.numCrossings}
    (ha : x ≠ M.crossingA) (hb : x ≠ M.crossingB) : x ∈ M.middle B ↔ x ∈ B := by
  unfold middle
  split_ifs
  · rfl
  · rw [Finset.mem_insert, Finset.mem_erase]; tauto

/-- The states linked from a middle state keep the smoothings away from the triangle, and that of
`c` if it is `1`. -/
theorem agreeOutside_of_rightLink {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)} (h : M.rightLink (M.middle B) C ≠ none) :
    M.AgreeOutside B C ∧ (M.samePlace M.crossingC ∈ C ↔ M.crossingC ∈ B) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hmid : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB → (x ∈ M.middle B ↔ x ∈ B) :=
    fun _ => M.mem_middle
  suffices hC : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB →
      (M.samePlace x ∈ C ↔ x ∈ M.middle B) from
    ⟨fun x hx => (hC x (Ne.symm (hx 0)) (Ne.symm (hx 1))).trans
        (hmid x (Ne.symm (hx 0)) (Ne.symm (hx 1))),
      (hC _ hac.symm hbc.symm).trans (hmid _ hac.symm hbc.symm)⟩
  intro x hxa hxb
  simp only [rightLink] at h
  split_ifs at h with h₁ h₂ h₃ h₄ <;> first | exact absurd rfl h | subst C
  all_goals simp only [Finset.mem_insert, Finset.mem_erase, M.samePlace_injective.eq_iff, hxa, hxb,
    M.samePlace_injective.mem_finset_image, false_or, ne_eq, not_false_eq_true, true_and]

/-- A map given by the rows at the kept layer and, below it, by the projection of the square and
the row of the middle state has the kept entries wherever it does not raise `c`. -/
theorem apply_eq_keptEntry {F : allStates k hD ⟶ allStates k hD'}
    {ξ : ∀ q, blockStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase true q) ⟶
      allStates k hD'}
    {η : blockStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase false
        (true, false)) ⟶
      allStates k hD'}
    (hξ : ∀ q B C, ξ q B C = linkEntry k hD hD' (M.blockState true q B) C
      (M.rightLink (M.blockState true q B) C))
    (hη : ∀ B C, η B C = linkEntry k hD hD' (M.blockState false (true, false) B) C
      (M.rightLink (M.blockState false (true, false) B) C))
    (h₁ : ∀ q, M.blockInclusion k hD true q ≫ F = ξ q)
    (h₀ : ∀ q B C, (∀ a, ξ a B C = 0) → (M.blockInclusion k hD false q ≫ F) B C =
      ((layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase false)).ι q ≫
        M.isTriangleMove.squareProjection hD k ≫ η) B C)
    {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hSC : M.crossingC ∈ S ∨ M.samePlace M.crossingC ∉ C ∨ ¬M.AgreeOutside S C) :
    F S C = M.keptEntry k hD hD' S C := by
  have hord : ∀ l ∈ triangleState M.cornerEmb M.triangleBase false (false, false),
      M.cornerEmb 0 < l ∧ M.cornerEmb 1 < l := fun l hl => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hl
    have h := M.isTriangleMove.mem_iff (i := false) (q := (false, false))
    obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
    · exact absurd (h.1.1 hl) (by simp)
    · exact absurd (h.2.1.1 hl) (by simp)
    · exact ⟨M.corner_lt_corner (by decide), M.corner_lt_corner (by decide)⟩
  obtain ⟨hid, hcollapse, hzero⟩ := M.isTriangleMove.ι_comp_squareProjection (k := k) hD hord
  obtain ⟨⟨i, q, B⟩, e⟩ :=
    (M.isTriangleMove.bijective_triangleState (Equiv.refl Bool)).surjective S
  obtain rfl : M.blockState i q B = S := e
  obtain ⟨ho, ha, hb, hcC⟩ := M.mem_blockState (i := i) (q := q) (B := B)
  rw [← M.blockInclusion_comp_apply k hD F B C, keptEntry,
    middle_blockState, collapseSign]
  cases i
  swap
  · refine (congrFun (congrFun (h₁ q) B) C).trans ((hξ q B C).trans ?_)
    rw [if_pos rfl, if_pos (.inl (hcC.2 rfl)), M.linkEntry_flip_leftLink_self k hD,
      Category.id_comp, one_smul]
  refine (h₀ q B C fun a => (hξ a B C).trans ?_).trans ?_
  · refine (congrArg (linkEntry k hD hD' (M.blockState true a B) C)
      (?_ : M.rightLink (M.blockState true a B) C = none)).trans rfl
    by_contra hne
    obtain ⟨hag, hCC⟩ := M.agreeOutside_of_rightLink (B := M.blockState true a B) (C := C)
      (by rwa [middle_blockState, if_pos rfl])
    rcases hSC with h | h | h
    · simpa using hcC.1 h
    · exact h (hCC.2 (M.mem_blockState.2.2.2.2 rfl))
    · exact h fun x hx => (hag x hx).trans
        ((M.mem_blockState.1 ⟨x, hx⟩).trans (M.mem_blockState.1 ⟨x, hx⟩).symm)
  rw [if_neg (by simp : ¬(false = true)), if_congr (or_iff_right fun h => by simpa using hcC.1 h)
    rfl rfl]
  have hker : ∀ q : Bool × Bool, q.1 = q.2 →
      ((layerStates M.outerEmb k hD (triangleState M.cornerEmb M.triangleBase false)).ι q ≫
        M.isTriangleMove.squareProjection hD k ≫ η) = 0 := fun q hq => by
    rw [reassoc_of% hzero q hq, Limits.zero_comp]
  obtain ⟨_ | _, _ | _⟩ := q
  · refine (congrFun (congrFun (hker _ rfl) B) C).trans ?_
    rw [M.linkEntry_flip_leftLink_corner k hD (q := (false, false)) rfl, Limits.zero_comp,
      smul_zero]
    rfl
  · rw [if_neg fun h => by simpa using ha.1 h, M.linkEntry_flip_leftLink_small k hD, neg_one_smul]
    refine (congrFun (congrFun (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ η) hcollapse)).trans (Preadditive.neg_comp _ _)) B) C).trans ?_
    exact congrArg Neg.neg ((Mat_.diagonal_comp (M.isTriangleMove.collapseCircle hD k) η B C).trans
      (congrArg (M.isTriangleMove.collapseCircle hD k B ≫ ·) (hη B C)))
  · rw [if_pos (ha.2 rfl), M.linkEntry_flip_leftLink_self k hD, Category.id_comp, one_smul]
    exact (congrFun (congrFun (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hid)).trans
      (Category.id_comp η)) B) C).trans (hη B C)
  · refine (congrFun (congrFun (hker _ rfl) B) C).trans ?_
    rw [M.linkEntry_flip_leftLink_corner k hD (q := (true, true)) rfl, Limits.zero_comp,
      smul_zero]
    rfl

open Classical in
/-- Bar-Natan's map of a third move can be chosen to keep the smoothings away from the triangle
and the `1`-smoothing of `c`; where it keeps the smoothing of `c` its entries are the kept
ones. -/
theorem exists_kept_map : ∃ (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
      (F : allStates k hD ⟶ allStates k hD'),
    IsDegreeZero k hD hD' F ∧
      (∀ r S S', chainEntry k hD hD' φ r S S' = F (layerState S) (layerState S')) ∧
      (ReidemeisterMove.three M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
      ∀ S C, (M.crossingC ∈ S ∨ M.samePlace M.crossingC ∉ C ∨ ¬M.AgreeOutside S C) →
        F S C = M.keptEntry k hD hD' S C := by
  obtain ⟨Z, dZ, deg, R, R', ⟨hR, hR'⟩, ⟨⟨hf, -⟩, -, hg'⟩, X, Y, ⟨hX, hX'⟩, ⟨hY, hY'⟩, P, Q,
      hPQ⟩ :=
    exists_common_retraction_even (k := k) M.isTriangleMove hD hD' M.numNegative_eq
      M.triangleBase_two
  obtain ⟨layer, mid⟩ := M.linkEntry_rows k hD hD' hX hX' hY hY'
  obtain ⟨p, hc, hgp, hps, hph, hp₁, hp₀⟩ := exists_filtered_projection M.isTriangleMove hD
    M.triangleBase_two R hR.supported_f hf hX hY hPQ
  have hF : IsDegreeZero k hD hD' (p ≫ R'.g) := hps.comp hR'.supported_g (add_zero 0)
  have hcomm : ∀ {A C E : Mat_ (UndottedCob k 0)} {d : A ⟶ A} {p : A ⟶ C} {dC : C ⟶ C}
      {g : C ⟶ E} {d' : E ⟶ E}, d ≫ p = p ≫ dC → dC ≫ g = g ≫ d' → d ≫ p ≫ g = (p ≫ g) ≫ d' :=
    fun h h' => by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hF (hcomm hc R'.comm_g)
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
  refine ⟨φ, p ≫ R'.g, hF, hφ, fun r S S' hS => ?_,
    fun r S S' => (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r S S')).mpr
      ((hph.comp_eq (c := 0) hg' : IsHomogeneousMatrix 0 _) _ _), fun S C hSC => ?_⟩
  · simp only [hφ]
    obtain ⟨u, hl, hr⟩ := row _ hS
    exact sum_layer_comp_of_rows u hl hr (by rw [← Category.assoc, hgp, Category.id_comp])
      (fun A hA => (M.stateDegree_eq_of_leftLink k hD hS hA).trans S.2) (layerState S')
  exact M.apply_eq_keptEntry k hD hD'
    (ξ := fun q => (layerStates M.outerEmb k hD _).ι q ≫ X ≫ R'.g) (η := Y ≫ R'.g)
    (fun q B C => (congrFun (congrFun (Category.assoc _ _ _).symm B) C).trans ((layer q B).2 C))
    (fun B C => (mid B).2 C)
    (fun q => ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ R'.g) (hp₁ q))).trans
      (Category.assoc _ _ _))
    (fun q B C h => hp₀ _ R'.g q B C h) hSC

end Canon.LinkHomology.ReidemeisterThreeData
