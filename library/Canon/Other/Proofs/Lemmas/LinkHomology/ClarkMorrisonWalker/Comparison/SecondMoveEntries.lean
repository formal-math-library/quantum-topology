import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.InverseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.BigonJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionCounts
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleColours

/-!
# The formal entries of a second move are units times its surfaces

Let two coloured comparisons have colours that agree off the bigon. Then the surface of a second
move into either state over an old one is coloured, and its labels are constant on the circles that
the formal entry links, so it is a unit times what the comparisons make of that entry.

## Main results

* `ClarkMorrisonWalker.isColouredBy_bigonSurface`,
  `ClarkMorrisonWalker.isLabelledBy_bigonSurface_iff`, `ClarkMorrisonWalker.degree_bigonLink`;
* `ClarkMorrisonWalker.FormalComparison.IsColouredAt.exists_unit_bigon`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') {B : Finset (Fin D.numCrossings)}
  {x : Fin D'.numCrossings}

/-- The colours at a crossing follow from that of its first slot. -/
theorem colour_slot_eq {k : PointColouring D'}
    (hk : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k)
    (c : Fin D'.numCrossings) (u : Fin 4) :
    k (inl (c, u)) = (k (inl (c, 0)) ^^
      if D'.isPositive c then decide (u = 2 ∨ u = 3) else decide (u = 1 ∨ u = 2)) := by
  have h₀ := hk.smoothPartner (c, 0)
  have h₂ := hk.smoothPartner (c, 2)
  have hne := hk.ne c
  cases hp : D'.isPositive c <;> fin_cases u <;>
    simp_all [UnorientedDiagram.smoothPartner, Bool.eq_not] <;>
    exact Ne.symm hne

/-- A strand keeps its colour through the bigon. -/
theorem colour_bigon_outer {k : PointColouring D'}
    (hk : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k)
    (e : k (inl (M.crossingA, M.s)) = k (inl (M.crossingB, M.t))) :
    k (inl (M.crossingA, M.s + 1)) = k (inl (M.crossingB, M.t + 3)) ∧
      k (inl (M.crossingA, M.s + 2)) = k (inl (M.crossingB, M.t + 2)) := by
  have hs := M.s_even
  rw [colour_slot_eq hk M.crossingA M.s, colour_slot_eq hk M.crossingB M.t] at e
  rw [colour_slot_eq hk M.crossingA (M.s + 1), colour_slot_eq hk M.crossingA (M.s + 2),
    colour_slot_eq hk M.crossingB (M.t + 3), colour_slot_eq hk M.crossingB (M.t + 2)]
  rw [t_eq_s_add_two M, isPositive_crossingB M] at e ⊢
  revert e hs
  generalize M.s = u
  generalize D'.isPositive M.crossingA = p
  generalize k (inl (M.crossingA, 0)) = α
  generalize k (inl (M.crossingB, 0)) = β
  revert u p α β
  decide

/-- The surface of a second move keeps colours that agree off the bigon. -/
theorem isColouredBy_bigonSurface {k : PointColouring D} {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : M.AgreesOffBigon k k') (hx : x = M.crossingA ∨ x = M.crossingB) :
    (stateSurface (isSeamPairing_bigonMate M B (insert x (B.image M.old)))
      (bigonJoin M)).IsColouredBy
          (stateColour k B) (stateColour k' (insert x (B.image M.old))) := by
  refine isColouredBy_stateSurface_of_forall _ hk hk' (fun z z' h => ?_) fun z => ?_
  · obtain ⟨P, Q, rfl, rfl, hQ, hc⟩ := bigonJoin_spec h
    exact (hkk _ hk.toIsColoured P Q hQ (hc _)).symm
  · have e₀ := hk'.edge (M.crossingA, M.s)
    have e₃ := hk'.edge (M.crossingA, M.s + 3)
    rw [M.edge_s] at e₀
    rw [M.edge_s_add_three] at e₃
    refine (Setoid.ker_def.1 (rel_bigonMate hx (r := Setoid.ker (Sum.elim k k'))
      (fun c u => (hkk.hold hk.toIsColoured (c, u)).symm) e₀.symm e₃.symm
      (colour_bigon_outer M hk' e₀.symm).1 (colour_bigon_outer M hk' e₀.symm).2 z)).symm

variable (B x) in
/-- The links of the formal entry of a second move into the state with the `1`-smoothing at
`x`. -/
def bigonLink (p : MarkedPoint D.toUnorientedDiagram) (q : MarkedPoint D'.toUnorientedDiagram) :
    Prop :=
  if x = M.crossingB then q = M.identify p else
    markedCircle (M.identify p) (M.liftState B) = markedCircle q (M.liftState B) ∧
      ¬M.IsInnerPoint q

theorem formalEntry_eq_pointSurface {R : Type} [CommRing R] {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} (hx : x = M.crossingA ∨ x = M.crossingB) :
    M.formalEntry R hD hD' B (insert x (B.image M.old)) =
      pointSurface R hD hD' B (insert x (B.image M.old)) (bigonLink M B x) := by
  have hne : insert M.crossingA (B.image M.old) ≠ insert M.crossingB (B.image M.old) :=
    fun e => M.crossingA_ne_crossingB (bigonState_injective M (.inl rfl) (.inr rfl) e).1
  rw [ReidemeisterTwoData.formalEntry]
  rcases hx with rfl | rfl
  · simp only [if_neg hne, if_true]
    congr 1
    funext p q
    rw [bigonLink, if_neg M.crossingA_ne_crossingB, M.liftState_eq]
    refine propext (and_congr Iff.rfl (not_congr ?_))
    exact M.markedCircle_small (Finset.mem_insert_self _ _)
      (by simp [M.crossingA_ne_crossingB.symm, M.old_ne_crossingB])
  · simp only [if_true]
    congr 1
    funext p q
    simp only [bigonLink, if_true]
    rfl

variable {M}

section planar

variable {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- A point off the bigon is linked to the points on its circle where the strands pass through. -/
theorem linkClass_eq_of_outer (hx : x = M.crossingA ∨ x = M.crossingB)
    {P : MarkedPoint D.toUnorientedDiagram} {Q : MarkedPoint D'.toUnorientedDiagram}
    (hQ : ¬M.IsInnerPoint Q)
    (h : markedCircle (M.identify P) (M.liftState B) = markedCircle Q (M.liftState B)) :
    Cobordism.linkClass (circleLink hD hD' (bigonLink M B x))
        (endCircle hD hD' (B := B) (B' := insert x (B.image M.old)) (inl P)) =
      Cobordism.linkClass (circleLink hD hD' (bigonLink M B x))
        (endCircle hD hD' (inr Q)) := by
  rcases hx with rfl | rfl
  · exact linkClass_eq_of_rel _
      (show bigonLink M B M.crossingA P Q by
        rw [bigonLink, if_neg M.crossingA_ne_crossingB]; exact ⟨h, hQ⟩)
  · refine (linkClass_eq_of_rel _ (show bigonLink M B M.crossingB P (M.identify P) by
      rw [bigonLink, if_pos rfl])).trans (congrArg (fun C => Cobordism.linkClass _ (inr (inl C)))
        ((closedCircleOf_eq_iff_markedCircle _ _ _).2 ?_))
    rwa [← M.liftState_eq]

/-- Points joined by the surface lie on linked circles. -/
theorem regionPoints_bigon_le (hx : x = M.crossingA ∨ x = M.crossingB) :
    regionPoints B (insert x (B.image M.old))
        (seamJoin (bigonMate M B (insert x (B.image M.old))) (bigonJoin M)) ≤
      Setoid.ker fun z => Cobordism.linkClass (circleLink hD hD' (bigonLink M B x))
        (endCircle hD hD' (B := B) (B' := insert x (B.image M.old)) z) := by
  set L := circleLink hD hD' (B := B) (B' := insert x (B.image M.old)) (bigonLink M B x)
  set r := Setoid.ker fun z => Cobordism.linkClass L
    (endCircle hD hD' (B := B) (B' := insert x (B.image M.old)) z)
  have hlow : ∀ {P P'}, closedCircleOf hD B P = closedCircleOf hD B P' → r (inl P) (inl P') :=
    fun h => congrArg (fun C => Cobordism.linkClass L (inl C)) h
  have hupp : ∀ {Q Q'}, closedCircleOf hD' (insert x (B.image M.old)) Q =
      closedCircleOf hD' (insert x (B.image M.old)) Q' → r (inr Q) (inr Q') :=
    fun h => congrArg (fun C => Cobordism.linkClass L (inr (inl C))) h
  have hjoin : ∀ {z z'}, bigonJoin M z z' → r z z' := fun h => by
    obtain ⟨P, Q, rfl, rfl, hQ, hc⟩ := bigonJoin_spec h
    exact linkClass_eq_of_outer hx hQ (hc B)
  have houter : ∀ {Q Q'}, ¬M.IsInnerPoint Q → ¬M.IsInnerPoint Q' →
      markedCircle Q (M.liftState B) = markedCircle Q' (M.liftState B) → r (inr Q) (inr Q') :=
    fun {Q Q'} hQ hQ' h => by
      obtain ⟨P, hP⟩ := M.exists_identify Q
      have hP := hP _ (M.crossingA_not_mem_liftState B) (M.crossingB_mem_liftState B)
      exact (linkClass_eq_of_outer hx hQ hP.symm).symm.trans
        (linkClass_eq_of_outer hx hQ' (hP.symm.trans h))
  have hedge : ∀ y, r (inr (inl y)) (inr (inl (D'.edge y))) := fun y =>
    hupp (closedCircleOf_eq_of_cutSetoid (cutSetoid_edge y))
  obtain ⟨-, -, h₁, h₂⟩ := stateSetoid_bigonPairs (M := M) B
  have hout : ∀ {u : Fin D'.numCrossings × Fin 4}, ¬M.IsInner u →
      ¬M.IsInnerPoint (inl u) := fun hu ⟨w, e, hw⟩ => hu (inl_injective e ▸ hw)
  have hb₃ : ¬M.IsInner (M.crossingB, M.t + 3) := by
    rw [M.isInner_crossingB_iff]
    generalize M.t = u
    revert u; decide
  refine regionPoints_le_iff.2 ⟨⟨fun y => hlow (closedCircleOf_eq_of_cutSetoid (cutSetoid_edge y)),
    fun y hy => hlow (closedCircleOf_orientedPartner hy).symm⟩,
    ⟨hedge, fun y hy => hupp (closedCircleOf_orientedPartner hy).symm⟩, ?_⟩
  rintro z z' (h | ⟨s, rfl, rfl⟩)
  · exact hjoin h
  · refine rel_bigonMate hx (fun c u => hjoin (.inl rfl)) ?_ ?_
      (houter (hout M.not_isInner_a₁) (hout hb₃) ((markedCircle_inl_eq_iff _).2 h₁))
      (houter (hout M.not_isInner_a₂) (hout M.not_isInner_b₂)
        ((markedCircle_inl_eq_iff _).2 h₂)) s
    · rw [← M.edge_s]; exact hedge _
    · rw [← M.edge_s_add_three]; exact hedge _

/-- Linked circles have joined points. -/
theorem exists_regionPoints_of_bigonLink (hx : x = M.crossingA ∨ x = M.crossingB)
    {C : (stateSmoothing hD B).Circle}
    {C' : (stateSmoothing hD' (insert x (B.image M.old))).Circle}
    (h : circleLink hD hD' (bigonLink M B x) C C') :
    ∃ e e' P Q, regionPoints B (insert x (B.image M.old))
        (seamJoin (bigonMate M B (insert x (B.image M.old))) (bigonJoin M)) e e' ∧
      lowerEnd (D := D) (D' := D') e = some P ∧ upperEnd e' = some Q ∧
      closedCircleOf hD B P = C ∧ closedCircleOf hD' (insert x (B.image M.old)) Q = C' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  obtain ⟨Q, hQ, hpQ, hcirc⟩ : ∃ Q, ¬M.IsInnerPoint Q ∧
      markedCircle (M.identify p) (M.liftState B) = markedCircle Q (M.liftState B) ∧
      markedCircle Q (insert x (B.image M.old)) = markedCircle q (insert x (B.image M.old)) := by
    rcases hx with rfl | rfl
    · rw [bigonLink, if_neg M.crossingA_ne_crossingB] at hpq
      exact ⟨q, hpq.2, hpq.1, rfl⟩
    · rw [bigonLink, if_pos rfl] at hpq
      subst hpq
      obtain ⟨Q, hQ, hc⟩ := M.exists_not_inner (M.identify p)
      have hc := hc _ (M.crossingA_not_mem_liftState B)
      exact ⟨Q, hQ, hc.symm, by rw [← M.liftState_eq]; exact hc⟩
  obtain ⟨P, hP⟩ := exists_bigonJoin hQ
  refine ⟨inl P, inr Q, P, Q,
    .rel _ _ (.inr (.inr ⟨_, _, isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, .inl hP⟩)), rfl, rfl, ?_,
    (closedCircleOf_eq_iff_markedCircle _ _ _).2 hcirc⟩
  obtain ⟨P', Q', e, e', -, hc⟩ := bigonJoin_spec hP
  obtain rfl := Sum.inl_injective e
  obtain rfl := Sum.inr_injective e'
  exact (closedCircleOf_eq_iff_markedCircle _ _ _).2
    ((M.circlesAgree_identify B _ _).1 ((hc B).trans hpQ.symm))

/-- Labels of the ends extend over the surface exactly if they are constant on linked circles. -/
theorem isLabelledBy_bigonSurface_iff (hx : x = M.crossingA ∨ x = M.crossingB)
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool)
    (b : (disorientedSmoothing D' (insert x (B.image M.old))).Circle ⊕
      StateMark D' (insert x (B.image M.old)) → Bool) :
    (stateSurface (isSeamPairing_bigonMate M B (insert x (B.image M.old)))
        (bigonJoin M)).IsLabelledBy a b ↔
      ∀ c c', Cobordism.linkClass (circleLink hD hD' (bigonLink M B x))
            (cellCircle hD hD' (B := B) (B' := insert x (B.image M.old)) c) =
          Cobordism.linkClass (circleLink hD hD' (bigonLink M B x)) (cellCircle hD hD' c') →
        Sum.elim (cellLabel a) (cellLabel b) c = Sum.elim (cellLabel a) (cellLabel b) c' := by
  have h := isSeamPairing_bigonMate M B (insert x (B.image M.old))
  rw [← stateSurface_seamJoin h]
  obtain ⟨w, hw⟩ := exists_classWeight_eq
    (regionPoints B (insert x (B.image M.old)) (seamJoin (bigonMate M B _) (bigonJoin M)))
    (regionDegree (mate := bigonMate M B _) _)
  refine (isPointSurface_stateSurface_endPoint h _ regionPoints_seam hw).isLabelledBy_iff _
    (fun e e' z z' he hz hz' => ?_) (fun C C' hC => exists_regionPoints_of_bigonLink hx hC) a b
  rw [isEndAt_iff] at hz hz'
  subst hz hz'
  exact Setoid.ker_def.1 (regionPoints_bigon_le hx he)

/-- The links of a formal entry span a surface of degree zero. -/
theorem degree_bigonLink (M : ReidemeisterTwoData D D') (hx : x = M.crossingA ∨ x = M.crossingB) :
    (linkSurface (hD := hD) (hD' := hD') B (insert x (B.image M.old))
      (bigonLink M B x)).degree = 0 := by
  obtain ⟨⟨φ, hφ, hdeg⟩, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  have hmem : pointSurface ℤ hD hD' B (insert x (B.image M.old)) (bigonLink M B x) ∈
      UndottedCob.homDegree ℤ 0 _ _ := by
    have h := hdeg _ ⟨B, rfl⟩ ⟨_, stateHeight_bigonState M hx B⟩
    exact (congrArg (· ∈ UndottedCob.homDegree ℤ 0 _ _)
      ((hφ _ ⟨B, rfl⟩ ⟨_, stateHeight_bigonState M hx B⟩).trans
        (formalEntry_eq_pointSurface M hx))).mp h
  refine Eq.trans ?_ (degree_spanned_eq_of_mem hmem)
  refine congrArg Cobordism.degree (congrArg (Cobordism.spanned _) (funext fun a => ?_))
  rcases a with a | a | a <;> simp
  exact Finset.eq_empty_of_forall_notMem fun q hq =>
    absurd (Finset.mem_filter.1 hq).1 (Finset.notMem_empty _)

end planar

namespace FormalComparison.IsColouredAt

variable {R : Type} [CommRing R] {ω : Rˣ} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {κ : FormalComparison (plainFunctor R ω) hD}
  {κ' : FormalComparison (plainFunctor R ω) hD'} {k : PointColouring D} {k' : PointColouring D'}

/-- The formal entries of a second move are units times its surfaces. -/
theorem exists_unit_bigon (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : M.AgreesOffBigon k k') (hκ : κ.IsColouredAt k B)
    (hx : x = M.crossingA ∨ x = M.crossingB)
    (hκ' : κ'.IsColouredAt k' (insert x (B.image M.old)))
    (hchi : (stateSurface (isSeamPairing_bigonMate M B (insert x (B.image M.old)))
      (bigonJoin M)).eulerChar = 0) :
    ∃ u : Rˣ, κ.entry κ' (M.formalEntry R hD hD' B (insert x (B.image M.old))) =
      (u : R) • bigonHom M B x R ω := by
  obtain ⟨u, h⟩ := exists_unit_smul hω hκ hκ'
    (isUndotted_ofLinks (isSeamPairing_bigonMate M B (insert x (B.image M.old))) _)
    (spans_stateSurface (h := isSeamPairing_bigonMate M B (insert x (B.image M.old))))
    (isColouredBy_bigonSurface M hk hk' hkk hx) (bigonLink M B x)
    (isLabelledBy_bigonSurface_iff hx) hchi (degree_bigonLink M hx)
    (s := 1) (t := 1) isUnit_one isUnit_one
  rw [one_smul, one_smul] at h
  refine ⟨u⁻¹, ?_⟩
  rw [formalEntry_eq_pointSurface M hx, show bigonHom M B x R ω = _ from h, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

end FormalComparison.IsColouredAt

end Canon.ClarkMorrisonWalker

end
