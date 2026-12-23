import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.KinkSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# The surfaces of a first move and the old edges

A saddle at an old crossing after the surface of a first move is homeomorphic to the surface after
the saddle, and the two saddles carry the same sign, as the new crossing comes last and is
resolved in the oriented way.

## Main results

* `ClarkMorrisonWalker.KinkPoints.kinkHom_comp_edgeMap`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan Function LinkHomology Sum DisorientedSurface CategoryTheory

/-- In a stack a seam goes on along a seam of the lower surface. -/
theorem stackedSeamAt_mate_lower {S T U : DisorientedSmoothing} {f : DisorientedSurface S T}
    {g : DisorientedSurface T U} {a b : S.Mark ⊕ T.Mark} (h : f.mate a = b) :
    stackedSeamAt f g (inl a) = stackedSeamAt f g (inl b) :=
  (stackedSeamAt_stackMate f g (inl a)).symm.trans
    (congrArg (fun x => stackedSeamAt f g (inl x)) h)

/-- In a stack a seam goes on along a seam of the upper surface. -/
theorem stackedSeamAt_mate_upper {S T U : DisorientedSmoothing} {f : DisorientedSurface S T}
    {g : DisorientedSurface T U} {a b : T.Mark ⊕ U.Mark} (h : g.mate a = b) :
    stackedSeamAt f g (inr a) = stackedSeamAt f g (inr b) :=
  (stackedSeamAt_stackMate f g (inr a)).symm.trans
    (congrArg (fun x => stackedSeamAt f g (inr x)) h)

/-- If each seam of the lower surface starts below, each seam of the stack has an end. -/
theorem surjective_stackedSeamOf_of_lower {S T U : DisorientedSmoothing}
    {f : DisorientedSurface S T} {g : DisorientedSurface T U} (hg : Surjective g.seamOf)
    (hf : ∀ z, ∃ m, f.seamOf (inl m) = z) : Surjective (stackedSeamOf f g) := by
  intro z
  induction z using Quot.ind with | mk z => ?_
  rcases z with z | z
  · obtain ⟨m, hm⟩ := hf z
    exact ⟨inl m, congrArg (fun z => Quot.mk _ (inl z)) hm⟩
  · obtain ⟨m | m, rfl⟩ := hg z
    · obtain ⟨n, hn⟩ := hf (f.seamOf (inr m))
      refine ⟨inl n, (congrArg (fun z => Quot.mk _ (inl z)) hn).trans ?_⟩
      exact (stackedSeamAt_otherCopy f g (inl (inr m))).symm
    · exact ⟨inr m, rfl⟩

/-- If each seam of the upper surface ends above, each seam of the stack has an end. -/
theorem surjective_stackedSeamOf_of_upper {S T U : DisorientedSmoothing}
    {f : DisorientedSurface S T} {g : DisorientedSurface T U} (hf : Surjective f.seamOf)
    (hg : ∀ z, ∃ m, g.seamOf (inr m) = z) : Surjective (stackedSeamOf f g) := by
  intro z
  induction z using Quot.ind with | mk z => ?_
  rcases z with z | z
  · obtain ⟨m | m, rfl⟩ := hf z
    · exact ⟨inl m, rfl⟩
    · obtain ⟨n, hn⟩ := hg (g.seamOf (inl m))
      refine ⟨inr n, (congrArg (fun z => Quot.mk _ (inr z)) hn).trans ?_⟩
      exact stackedSeamAt_otherCopy f g (inl (inr m))
  · obtain ⟨m, hm⟩ := hg z
    exact ⟨inr m, congrArg (fun z => Quot.mk _ (inr z)) hm⟩

namespace KinkPoints

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')
  (B C : Finset (Fin D.numCrossings))

theorem kinkState_subset_iff : kinkState M B ⊆ kinkState M C ↔ B ⊆ C := by
  refine ⟨fun h c hc => (old_mem_kinkState_iff M C c).1 (h ((old_mem_kinkState_iff M B c).2 hc)),
    fun h c hc => ?_⟩
  by_cases hca : c = M.crossing
  · subst hca
    rw [crossing_mem_kinkState_iff] at hc ⊢
    exact hc
  · obtain ⟨d, rfl⟩ := exists_old_eq M hca
    exact (old_mem_kinkState_iff M C d).2 (h ((old_mem_kinkState_iff M B d).1 hc))

theorem card_kinkState :
    (kinkState M B).card = B.card + if D'.isPositive M.crossing = true then 0 else 1 := by
  unfold kinkState
  split
  · rw [Finset.card_image_of_injective _ (old_injective M), add_zero]
  · rw [Finset.card_insert_of_notMem (by simp [old_ne M]),
      Finset.card_image_of_injective _ (old_injective M)]

theorem isEdge_kinkState_iff : IsEdge (kinkState M B) (kinkState M C) ↔ IsEdge B C := by
  rw [IsEdge, IsEdge, kinkState_subset_iff, card_kinkState, card_kinkState]
  refine and_congr_right fun _ => ?_
  omega

/-- The kink changes no sign of an old edge. -/
theorem edgeSign_kinkState : edgeSign D' (kinkState M B) (kinkState M C) = edgeSign D B C := by
  have hdiff : kinkState M C \ kinkState M B = (C \ B).image M.old := by
    ext c
    by_cases hca : c = M.crossing
    · subst hca
      simp [crossing_mem_kinkState_iff, old_ne M]
    · obtain ⟨d, rfl⟩ := exists_old_eq M hca
      simp [old_mem_kinkState_iff, (old_injective M).eq_iff]
  rw [edgeSign, edgeSign, laterDisoriented, laterDisoriented, hdiff,
    Finset.sum_image (old_injective M).injOn]
  refine congrArg ((-1 : ℤ) ^ ·) (Finset.sum_congr rfl fun c _ => ?_)
  refine Eq.trans ?_ (Finset.card_image_of_injective _ (old_injective M))
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hlt, hx⟩
    obtain ⟨d, rfl⟩ := exists_old_eq M fun h : x = M.crossing =>
      not_isDisorientedAt_crossing M B (h ▸ hx)
    exact ⟨d, ⟨M.old_strictMono.lt_iff_lt.1 hlt, (isDisorientedAt_old_iff M B d).1 hx⟩, rfl⟩
  · rintro ⟨d, ⟨hlt, hd⟩, rfl⟩
    exact ⟨M.old_strictMono hlt, (isDisorientedAt_old_iff M B d).2 hd⟩

/-- An old slot as a point of the new diagram. -/
abbrev oldSlot (x : Fin D.numCrossings × Fin 4) : MarkedPoint D'.toUnorientedDiagram :=
  .inl (Prod.map M.old id x)

/-- The old diagram carried to itself, read on the new points. -/
theorem isCarried_oldAt :
    IsCarried (Equiv.refl _) (oldAt M) (oldAt M) (oldSlot M) where
  isPositive_eq _ := rfl
  edge_eq _ := rfl
  lower_eq _ _ := (oldAt_eq_some_iff M).trans eq_comm
  upper_eq _ _ := (oldAt_eq_some_iff M).trans eq_comm
  existsUnique_lower P :=
    ⟨M.curlPoint P, (oldAt_eq_some_iff M).2 rfl, fun _ he => ((oldAt_eq_some_iff M).1 he).symm⟩
  existsUnique_upper P :=
    ⟨M.curlPoint P, (oldAt_eq_some_iff M).2 rfl, fun _ he => ((oldAt_eq_some_iff M).1 he).symm⟩

/-- The saddle of the old diagram, on the new points. -/
theorem isPointSurface_oldEdge :
    IsPointSurface (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D))
      (oldAt M) (oldAt M)
      (carriedStrands (oldSlot M) fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c)
      (cylinderWeight (Equiv.refl _) (oldAt M) (oldAt M) B C) :=
  (isCarried_oldAt M).isPointSurface B C fun z z' => by
    constructor
    · rintro ⟨P, rfl, rfl⟩
      exact ⟨M.curlPoint P, P, P, rfl, rfl, (oldAt_eq_some_iff M).2 rfl,
        (oldAt_eq_some_iff M).2 rfl⟩
    · rintro ⟨e, P, Q, rfl, rfl, hP, hQ⟩
      obtain rfl := Option.some.inj (hP.symm.trans hQ)
      exact ⟨P, rfl, rfl⟩

/-- The saddle of the new diagram on its own points. -/
theorem isPointSurface_newEdge :
    IsPointSurface
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (kinkState M B) (kinkState M C))
        (samePoint D'))
      some some
      (carriedStrands Sum.inl fun c =>
        IsDisorientedAt D' (kinkState M B) c ∧ IsDisorientedAt D' (kinkState M C) c)
      (cylinderWeight (Equiv.refl _) some some (kinkState M B) (kinkState M C)) :=
  (isCarried_self D').isPointSurface _ _ fun z z' => by
    constructor
    · rintro ⟨P, rfl, rfl⟩
      exact ⟨P, P, P, rfl, rfl, rfl, rfl⟩
    · rintro ⟨e, P, Q, rfl, rfl, hP, hQ⟩
      obtain rfl := Option.some.inj (hP.symm.trans hQ)
      exact ⟨P, rfl, rfl⟩

theorem seamOf_kinkSurface_lower (z) : ∃ m, (kinkSurface M B).seamOf (inl m) = z := by
  obtain ⟨m | m, rfl⟩ := (isPointSurface_kinkSurface M B).seamOf_surjective z
  · exact ⟨m, rfl⟩
  · exact ⟨(markEquiv M B).symm m, (isSeamPairing_kinkMate M B).seamOf_mate (inr m)⟩

theorem seamOf_kinkSurface_upper (z) : ∃ m, (kinkSurface M B).seamOf (inr m) = z := by
  obtain ⟨m | m, rfl⟩ := (isPointSurface_kinkSurface M B).seamOf_surjective z
  · exact ⟨markEquiv M B m, (isSeamPairing_kinkMate M B).seamOf_mate (inl m)⟩
  · exact ⟨m, rfl⟩

/-- The marks at the two ends of a surface from an old state to a state over another. -/
def endMarks : StateMark D B ⊕ StateMark D C ≃ StateMark D B ⊕ StateMark D' (kinkState M C) :=
  (Equiv.refl _).sumCongr (markEquiv M C)

theorem endMarks_mate_ne (m : StateMark D B ⊕ StateMark D C) :
    endMarks M B C (crossingMate (Equiv.refl _) B C m) ≠ endMarks M B C m := fun h => by
  have := (isSeamPairing_crossingMate (Equiv.refl _) B C).2 m
  rw [(endMarks M B C).injective h] at this
  revert this
  cases isEntry (disorientedSmoothing D B) (disorientedSmoothing D C) m <;> decide

/-- After the kink surface a saddle joins the marks as before it. -/
theorem mate_kink_stack_edge (m : StateMark D B ⊕ StateMark D C) :
    ((kinkSurface M B).stack
      (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (kinkState M B) (kinkState M C))
        (samePoint D'))).mate (endMarks M B C m) =
      endMarks M B C (crossingMate (Equiv.refl _) B C m) := by
  set f := kinkSurface M B
  set g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (kinkState M B) (kinkState M C))
    (samePoint D')
  have hg : ∀ {a b}, crossingMate (Equiv.refl _) (kinkState M B) (kinkState M C) a = b →
      stackedSeamAt f g (inr a) = stackedSeamAt f g (inr b) := fun {a b} h =>
    stackedSeamAt_mate_upper ((mate_stateSurface _ _ a).trans h)
  have hf : ∀ n : StateMark D B, stackedSeamAt f g (inl (inl n)) =
      stackedSeamAt f g (inr (inl (markEquiv M B n))) := fun n =>
    (stackedSeamAt_mate_lower (mate_stateSurface _ _ _)).trans
      (stackedSeamAt_otherCopy f g (inl (inr (markEquiv M B n)))).symm
  have hseam : stackedSeamOf f g (endMarks M B C (crossingMate (Equiv.refl _) B C m)) =
      stackedSeamOf f g (endMarks M B C m) := by
    rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · have hc' := (isDisorientedAt_old_iff M B c).2 hc
      by_cases hC : IsDisorientedAt D C c
      · rw [crossingMate_inl_of_dis hc hC]
        exact ((hg (crossingMate_inl_of_dis (σ := Equiv.refl _) hc'
          ((isDisorientedAt_old_iff M C c).2 hC) t)).symm.trans (hf (⟨c, hc⟩, t)).symm)
      · rw [crossingMate_inl_of_not hc hC]
        refine (hf (⟨c, hc⟩, !t)).trans (Eq.trans ?_ (hf (⟨c, hc⟩, t)).symm)
        exact (hg (crossingMate_inl_of_not (σ := Equiv.refl _) hc'
          (fun h => hC ((isDisorientedAt_old_iff M C c).1 h)) t)).symm
    · have hc' := (isDisorientedAt_old_iff M C c).2 hc
      by_cases hB : IsDisorientedAt D B c
      · refine (congrArg (fun z => stackedSeamOf f g (endMarks M B C z))
          (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hB t)).trans ?_
        exact (hf (⟨c, hB⟩, t)).trans (hg (crossingMate_inl_of_dis (σ := Equiv.refl _)
          ((isDisorientedAt_old_iff M B c).2 hB) hc' t))
      · refine (congrArg (fun z => stackedSeamOf f g (endMarks M B C z))
          (crossingMate_inr_of_not (σ := Equiv.refl _) hc hB t)).trans ?_
        exact (hg (crossingMate_inr_of_not (σ := Equiv.refl _) hc'
          (fun h => hB ((isDisorientedAt_old_iff M B c).1 h)) t)).symm
  exact (((f.stack g).seamOf_eq_iff).1 hseam |>.resolve_left (endMarks_mate_ne M B C m)).symm

/-- Before the kink surface a saddle joins the marks as it does alone. -/
theorem mate_edge_stack_kink (m : StateMark D B ⊕ StateMark D C) :
    ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)).stack
      (kinkSurface M C)).mate (endMarks M B C m) =
      endMarks M B C (crossingMate (Equiv.refl _) B C m) := by
  set f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)
  set g := kinkSurface M C
  have hf : ∀ {a b}, crossingMate (Equiv.refl _) B C a = b →
      stackedSeamAt f g (inl a) = stackedSeamAt f g (inl b) := fun {a b} h =>
    stackedSeamAt_mate_lower ((mate_stateSurface _ _ a).trans h)
  have hg : ∀ n : StateMark D C, stackedSeamAt f g (inr (inr (markEquiv M C n))) =
      stackedSeamAt f g (inl (inr n)) := fun n =>
    ((stackedSeamAt_mate_upper (mate_stateSurface _ _ (inl n))).symm).trans
      (stackedSeamAt_otherCopy f g (inl (inr n)))
  have hseam : stackedSeamOf f g (endMarks M B C (crossingMate (Equiv.refl _) B C m)) =
      stackedSeamOf f g (endMarks M B C m) := by
    rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · by_cases hC : IsDisorientedAt D C c
      · rw [crossingMate_inl_of_dis hc hC]
        exact (hg (⟨c, hC⟩, t)).trans (hf (crossingMate_inl_of_dis hc hC t)).symm
      · rw [crossingMate_inl_of_not hc hC]
        exact (hf (crossingMate_inl_of_not hc hC t)).symm
    · by_cases hB : IsDisorientedAt D B c
      · refine (congrArg (fun z => stackedSeamOf f g (endMarks M B C z))
          (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hB t)).trans ?_
        exact (hf (crossingMate_inl_of_dis (σ := Equiv.refl _) hB hc t)).trans
          (hg (⟨c, hc⟩, t)).symm
      · refine (congrArg (fun z => stackedSeamOf f g (endMarks M B C z))
          (crossingMate_inr_of_not (σ := Equiv.refl _) hc hB t)).trans ?_
        exact (hg (⟨c, hc⟩, !t)).trans ((hf (crossingMate_inr_of_not (σ := Equiv.refl _) hc hB
          t)).symm.trans (hg (⟨c, hc⟩, t)).symm)
  exact (((f.stack g).seamOf_eq_iff).1 hseam |>.resolve_left (endMarks_mate_ne M B C m)).symm

/-- The regions of the surfaces in both orders. -/
theorem kink_edge_classes :
    kinkSetoid M B ⊔ carriedStrands Sum.inl (fun c =>
        IsDisorientedAt D' (kinkState M B) c ∧ IsDisorientedAt D' (kinkState M C) c) =
      carriedStrands (oldSlot M) (fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c) ⊔
        kinkSetoid M C := by
  rw [carriedStrands_inl]
  set P := fun c => IsDisorientedAt D' (kinkState M B) c ∧ IsDisorientedAt D' (kinkState M C) c
  set P₀ := fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c
  have hP : ∀ c, P (M.old c) ↔ P₀ c := fun c =>
    and_congr (isDisorientedAt_old_iff M B c) (isDisorientedAt_old_iff M C c)
  have ha : ¬P M.crossing := fun h => not_isDisorientedAt_crossing M B h.1
  have hloop : ∀ E, loopJoin M ≤ kinkSetoid M E := fun E => le_sup_right
  refine le_antisymm (sup_le (sup_le ?_ ((hloop C).trans le_sup_right)) ?_)
    (sup_le ?_ (sup_le ?_ ((hloop B).trans le_sup_left)))
  rotate_left
  · refine cutSetoid_le_iff.2 ⟨fun x => (le_sup_right (α := Setoid _))
      ((le_sup_left : cutSetoid D' _ ≤ kinkSetoid M C) (cutSetoid_edge x)), fun x hx => ?_⟩
    by_cases hC : IsDisorientedAt D' (kinkState M C) x.1
    · obtain ⟨c, hc⟩ := exists_old_eq M fun h : x.1 = M.crossing =>
        not_isDisorientedAt_crossing M C (h ▸ hC)
      obtain ⟨u, rfl⟩ : ∃ u, x = Prod.map M.old id (c, u) := ⟨x.2, Prod.ext hc.symm rfl⟩
      refine (le_sup_left (α := Setoid _)) ?_
      rw [orientedPartner_old]
      exact carriedStrands_rel (cutSetoid_orientedPartner fun h => hx ((hP _).2 h))
    · exact (le_sup_right (α := Setoid _))
        ((le_sup_left : cutSetoid D' _ ≤ kinkSetoid M C) (cutSetoid_orientedPartner hC))
  · refine (carriedStrands_le_iff.2 ⟨fun x => ?_, fun x hx => ?_⟩).trans le_sup_right
    · exact cutSetoid_oldPoint M hP ha (p := .inl x) (cutSetoid_edge x)
    · exact cutSetoid_oldPoint M hP ha (p := .inl x) (cutSetoid_orientedPartner hx)
  · exact (cutSetoid_mono fun c h => h.2).trans le_sup_right
  · refine cutSetoid_le_iff.2 ⟨fun x => (le_sup_right (α := Setoid _))
      ((le_sup_left : cutSetoid D' _ ≤ kinkSetoid M C) (cutSetoid_edge x)), fun x hx => ?_⟩
    by_cases hC : IsDisorientedAt D' (kinkState M C) x.1
    · obtain ⟨c, hc⟩ := exists_old_eq M fun h : x.1 = M.crossing =>
        not_isDisorientedAt_crossing M C (h ▸ hC)
      obtain ⟨u, rfl⟩ : ∃ u, x = Prod.map M.old id (c, u) := ⟨x.2, Prod.ext hc.symm rfl⟩
      refine (le_sup_left (α := Setoid _)) ?_
      rw [orientedPartner_old]
      exact carriedStrands_rel (cutSetoid_orientedPartner fun h =>
        hx ((isDisorientedAt_old_iff M B c).2 h.1))
    · exact (le_sup_right (α := Setoid _))
        ((le_sup_left : cutSetoid D' _ ≤ kinkSetoid M C) (cutSetoid_orientedPartner hC))

/-- The weights of the two saddles agree. -/
theorem cylinderWeight_newEdge (e : MarkedPoint D'.toUnorientedDiagram) :
    cylinderWeight (Equiv.refl _) some some (kinkState M B) (kinkState M C) e =
      cylinderWeight (Equiv.refl _) (oldAt M) (oldAt M) B C e := by
  unfold cylinderWeight
  rcases hp : oldAt M e with _ | (x | i)
  · rcases e with ⟨c, u⟩ | i
    · rcases eq_or_ne c M.crossing with rfl | hc
      · simp [not_isDisorientedAt_crossing]
      · obtain ⟨d, rfl⟩ := exists_old_eq M hc
        exact absurd (hp.symm.trans ((oldAt_eq_some_iff M (x := .inl (d, u))).2 rfl))
          (Option.some_ne_none _).symm
    · simp
  · obtain rfl := (oldAt_eq_some_iff M).1 hp
    simp [ReidemeisterOneData.curlPoint, mapPoint, isDisorientedAt_old_iff]
    congr
  · obtain rfl := (oldAt_eq_some_iff M).1 hp
    by_cases hi : (i : ℕ) < D'.numFreeCircles <;>
      simp [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint, hi, UnorientedDiagram.opposite,
        not_isDisorientedAt_crossing]

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The surface of a first move commutes with the old edges. -/
theorem kinkHom_comp_edgeMap :
    kinkHom M B R ω ≫ edgeMap ω D' (kinkState M B) (kinkState M C) =
      edgeMap ω D B C ≫ kinkHom M C R ω := by
  by_cases hedge : IsEdge B C
  swap
  · rw [edgeMap, if_neg (mt (isEdge_kinkState_iff M B C).1 hedge), edgeMap, if_neg hedge,
      Limits.comp_zero, Limits.zero_comp]
  rw [edgeMap, if_pos ((isEdge_kinkState_iff M B C).2 hedge), edgeMap, if_pos hedge,
    Linear.comp_smul, Linear.smul_comp, edgeSign_kinkState]
  refine congrArg _ (Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).trans
    (Eq.trans ?_ (DisorientedLocalCob.ofSurface_comp _ _).symm)))
  refine congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2 ?_)
  refine ((isPointSurface_kinkSurface M B).stack (isPointSurface_newEdge M B C)
      (surjective_stackedSeamOf_of_lower (isPointSurface_newEdge M B C).seamOf_surjective
        (seamOf_kinkSurface_lower M B))
      (fun e h => absurd h (Option.some_ne_none e))
      fun e _ => ⟨e, Setoid.refl' _ e, .inr (Option.some_ne_none e)⟩).isHomeomorphic
    ((isPointSurface_oldEdge M B C).stack (isPointSurface_kinkSurface M C)
      (surjective_stackedSeamOf_of_upper (isPointSurface_oldEdge M B C).seamOf_surjective
        (seamOf_kinkSurface_upper M C))
      (fun e he => .inl ⟨he, fun e' hee => ?_⟩)
      fun e _ => ⟨e, Setoid.refl' _ e, .inr (Option.some_ne_none e)⟩)
    (kink_edge_classes M B C)
    (funext fun e => ?_) (seamOf_iff_of_mate fun m => ?_)
  · suffices hslot : ∀ u v, carriedStrands (oldSlot M) (fun c =>
        IsDisorientedAt D B c ∧ IsDisorientedAt D C c) u v →
        u = v ∨ (oldAt M u ≠ none ∧ oldAt M v ≠ none) from
      ((hslot e e' hee).resolve_right fun h => h.1 he).symm
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨x, y, rfl, rfl, -⟩ := h
      simp [(isCarried_oldAt M).lower_slot]
    | refl u => exact .inl rfl
    | symm u v _ ih => exact ih.imp Eq.symm And.symm
    | trans u v w _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      rcases ih' with rfl | ih'
      exacts [.inr ih, .inr ⟨ih.1, ih'.2⟩]
  · simp only [Pi.add_apply, cylinderWeight_newEdge, kinkWeight]
    exact add_comm _ _
  · obtain ⟨m, rfl⟩ := (endMarks M B C).surjective m
    exact (mate_kink_stack_edge M B C m).trans (mate_edge_stack_kink M B C m).symm

end KinkPoints

end Canon.ClarkMorrisonWalker
