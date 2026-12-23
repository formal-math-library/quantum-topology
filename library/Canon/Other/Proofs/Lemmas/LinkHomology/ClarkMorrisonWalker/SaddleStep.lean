import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BandStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BoundaryCurves
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CarriedSteps
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# The map of a saddle

On the points of a diagram with one for each side of the band the surface of a saddle in each
state has the strands before and after, joined across the band, as classes and the weight of a
saddle at the band. It commutes with the edges, so a saddle has a chain map, of degree minus one.

## Main results

* `MovieStep.exists_isDisorientedStepMap_saddle`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum DisorientedSurface CategoryTheory

namespace BandStrands

variable {D : LinkDiagram} (band : D.SaddleBand)

/-- The point before the band, as an end. -/
abbrev lowerPoint (e : BandPoint D) : Option (MarkedPoint D.toUnorientedDiagram) :=
  some (pointBefore band e)

/-- The point after the band, as an end. -/
abbrev upperPoint (e : BandPoint D) : Option (MarkedPoint (D.saddle band).toUnorientedDiagram) :=
  some (pointAfter band e)

/-- The weight of a saddle, at one side of the band. -/
def bandWeight (e : BandPoint D) : ℤ :=
  if e = .inr true then -4 else 0

theorem after_le_joined (P : Fin D.numCrossings → Prop) : after band P ≤ joined band P :=
  fun _ _ h => le_of_eq (joined_eq band P).symm (le_joinPair _ _ _ h)

variable (B : Finset (Fin D.numCrossings))

/-- The links of a saddle generate the strands joined across the band. -/
theorem linkedPoints_saddle :
    linkedPoints (D := D) (D' := D.saddle band) B B (lowerPoint band) (upperPoint band)
      (MovieStep.saddleJoin band) = joined band (IsDisorientedAt D B) := by
  set J := joined band (IsDisorientedAt D B)
  apply le_antisymm
  · intro e e' h
    induction h with
    | rel e e' h =>
      rcases h with ⟨a, a', ha, ha', h⟩ | ⟨a, a', ha, ha', h⟩ | ⟨z, z', hz, hz', hzz⟩
      · obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj ha'
        exact le_joinPair _ _ _ h
      · obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj ha'
        exact after_le_joined band _ h
      · rcases hzz with ⟨x, rfl, rfl⟩ | ⟨hl, hr⟩
        · obtain rfl : pointBefore band e = x := Option.some.inj hz
          have hx : pointAfter band e' = band.point (pointBefore band e) := Option.some.inj hz'
          exact J.trans (le_joinPair _ _ _
              (show cutSetoid D _ (pointBefore band e)
                  (pointBefore band (.inl (pointBefore band e)))
                from Setoid.refl' _ _))
            (after_le_joined band _ (show cutSetoid (D.saddle band) _
              (pointAfter band (.inl (pointBefore band e))) (pointAfter band e') by
                rw [hx]; exact Setoid.refl' _ _))
        · have h₁ : J e (.inr false) := by
            rcases hl with rfl | rfl
            all_goals have hp := Option.some.inj hz
            · exact le_joinPair _ _ _ (show cutSetoid D _ (pointBefore band e) band.ends.1 by
                rw [hp])
            · exact J.trans (le_joinPair _ _ _
                (show cutSetoid D _ (pointBefore band e) (pointBefore band (.inr true)) by
                  rw [hp]; exact Setoid.refl' _ _)) (J.symm (joinPair_rel _ _ _))
          have h₂ : J e' (.inr false) := by
            rcases hr with rfl | rfl
            all_goals have hp := Option.some.inj hz'
            · exact after_le_joined band _
                (show cutSetoid (D.saddle band) _ (pointAfter band e') band.newEnds.1 by
                  rw [hp]; exact Setoid.refl' _ _)
            · exact J.trans (after_le_joined band _
                (show cutSetoid (D.saddle band) _ (pointAfter band e') band.newEnds.2 by
                  rw [hp]; exact Setoid.refl' _ _)) (J.symm (joinPair_rel _ _ _))
          exact J.trans h₁ (J.symm h₂)
    | refl e => exact J.refl e
    | symm _ _ _ ih => exact J.symm ih
    | trans _ _ _ _ _ ih ih' => exact J.trans ih ih'
  · refine joinPair_le (fun e e' h => .rel _ _ (.inl ⟨_, _, rfl, rfl, h⟩)) ?_
    exact .rel _ _ (.inr (.inr ⟨inl band.ends.1, inr band.newEnds.2, rfl, rfl,
      .inr ⟨.inl rfl, .inr rfl⟩⟩))

/-- The label of a point at an end. -/
def endClass (z : EndPoint D (D.saddle band)) :
    Quotient (joined band (IsDisorientedAt D B)) :=
  Quotient.mk _ (Sum.elim Sum.inl (surjInv (pointAfter_surjective band)) z)

theorem endClass_inl (e : BandPoint D) :
    endClass band B (inl (pointBefore band e)) = Quotient.mk _ e :=
  Quotient.sound (le_joinPair _ _ _ (show cutSetoid D _ (pointBefore band _) (pointBefore band e)
    from Setoid.refl' _ _))

theorem endClass_inr (e : BandPoint D) :
    endClass band B (inr (pointAfter band e)) = Quotient.mk _ e :=
  Quotient.sound (after_le_joined band _ (show cutSetoid (D.saddle band) _
    (pointAfter band (surjInv _ (pointAfter band e))) (pointAfter band e) by
      rw [surjInv_eq (pointAfter_surjective band)]))

/-- The curves of the slots are the boundary curves of the surface. -/
theorem curves_iff (ω ω' : BandPoint D ⊕ BandPoint D) :
    curves (IsDisorientedAt D B) (before band (IsDisorientedAt D B))
        (after band (IsDisorientedAt D B)) ω ω' ↔
      curvePoints (D := D) (D' := D.saddle band) B B (crossingMate (Equiv.refl _) B B)
        (Sum.map (pointBefore band) (pointAfter band) ω)
        (Sum.map (pointBefore band) (pointAfter band) ω') := by
  set φ := Sum.map (pointBefore band) (pointAfter band)
  set P := IsDisorientedAt D B
  set cp := curvePoints (D := D) (D' := D.saddle band) B B (crossingMate (Equiv.refl _) B B)
  set cv := curves P (before band P) (after band P)
  constructor
  · refine fun h => (curves_le (t := Setoid.comap φ cp) (fun e e' h => ?_) (fun e e' h => ?_)
      (fun y hy => ?_) : cv ≤ _) h
    · exact .rel _ _ (show CurveLink (D := D) (D' := D.saddle band) B B _ (inl _) (inl _) from
        .inl h)
    · exact .rel _ _ (show CurveLink (D := D) (D' := D.saddle band) B B _ (inr _) (inr _) from
        .inl h)
    · obtain ⟨⟨⟨⟨c, hc⟩, t⟩, b⟩, rfl⟩ := exists_markSlot (D := D) (B := B) hy
      refine .rel _ _ (show CurveLink (D := D) (D' := D.saddle band) B B _ (inl _) (inr _) from
        ⟨(⟨c, hc⟩, t), (⟨c, hc⟩, t), b, crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc t, rfl,
          ?_⟩)
      exact pointAfter_slot band _
  · let t : Setoid (EndPoint D (D.saddle band)) :=
      { r := fun u v => ∀ ω ω', φ ω = u → φ ω' = v → cv ω ω'
        iseqv :=
          { refl := fun u ω ω' h h' => by
              rcases ω with e | e <;> rcases ω' with e' | e' <;>
                have he := h.trans h'.symm
              · refine .rel _ _
                  (show cutSetoid D P (pointBefore band e) (pointBefore band e') from ?_)
                rw [Sum.inl.inj he]
              · exact absurd he inl_ne_inr
              · exact absurd he inr_ne_inl
              · refine .rel _ _ (show cutSetoid (D.saddle band) P (pointAfter band e)
                  (pointAfter band e') from ?_)
                rw [Sum.inr.inj he]
            symm := fun h ω ω' hu hv => cv.symm (h ω' ω hv hu)
            trans := fun {u v w} h h' ω ω' hu hw => by
              obtain ⟨ω'', hv⟩ := ((pointBefore_surjective band).sumMap
                (pointAfter_surjective band)) v
              exact cv.trans (h ω ω'' hu hv) (h' ω'' ω' hv hw) } }
    suffices hle : cp ≤ t from fun h => hle h ω ω' rfl rfl
    intro u v h
    induction h with
    | rel u v h =>
      intro ω ω' hu hv
      rcases u with a | a <;> rcases v with a' | a' <;> rcases ω with e | e <;>
        first | exact absurd hu inr_ne_inl | exact absurd hu inl_ne_inr | skip
      all_goals rcases ω' with e' | e' <;>
        first | exact absurd hv inr_ne_inl | exact absurd hv inl_ne_inr | skip
      · obtain rfl := Sum.inl.inj hu
        obtain rfl := Sum.inl.inj hv
        rcases h with h | ⟨⟨⟨c, hc⟩, s⟩, m', b, hm, -, -⟩
        · exact .rel _ _ h
        · exact absurd ((crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc s).symm.trans hm)
            inr_ne_inl
      · obtain ⟨⟨⟨c, hc⟩, s⟩, m', b, hm, rfl, rfl⟩ := h
        obtain rfl := Sum.inr.inj
          ((crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc s).symm.trans hm)
        have hP : P (markSlot D B (⟨c, hc⟩, s) b).1 := hc
        refine cv.trans (show cv (.inl e) (.inl (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b))))
            from .rel _ _ (show cutSetoid D P (pointBefore band e)
              (.inl (markSlot D B (⟨c, hc⟩, s) b)) by rw [Sum.inl.inj hu]))
          (cv.trans (show cv (.inl (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b))))
              (.inr (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b)))) from
            .rel _ _ ⟨_, hP, rfl, rfl⟩)
            (show cv (.inr (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b)))) (.inr e') from
              .rel _ _ ?_))
        show cutSetoid (D.saddle band) P (pointAfter band _) (pointAfter band e')
        rw [Sum.inr.inj hv]
        erw [pointAfter_slot]
        exact Setoid.refl' _ _
      · exact h.elim
      · obtain rfl := Sum.inr.inj hu
        obtain rfl := Sum.inr.inj hv
        rcases h with h | ⟨⟨⟨c, hc⟩, s⟩, m', b, hm, -, -⟩
        · exact .rel _ _ h
        · exact absurd ((crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc s).symm.trans hm)
            inl_ne_inr
    | refl u => exact t.refl u
    | symm u v _ ih => exact t.symm ih
    | trans u v w _ _ ih ih' => exact t.trans ih ih'

/-- Each side of a mark at either end is a cut slot. -/
theorem card_sides (K : Quotient (joined band (IsDisorientedAt D B))) :
    (Finset.univ.filter fun x : BoundarySide (disorientedSmoothing D B)
        (disorientedSmoothing (D.saddle band) B) => endClass band B (sidePoint x) = K).card =
      2 * cutCount (IsDisorientedAt D B)
        (Finset.univ.filter fun e => Quotient.mk (joined band (IsDisorientedAt D B)) e = K) := by
  set S := Finset.univ.filter fun y : Fin D.numCrossings × Fin 4 => IsDisorientedAt D B y.1 ∧
    .inl (.inl y) ∈ Finset.univ.filter
      (fun e : BandPoint D => Quotient.mk (joined band (IsDisorientedAt D B)) e = K)
  let slot : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing (D.saddle band) B) →
      Bool × (Fin D.numCrossings × Fin 4) := fun x =>
    Sum.elim (fun m : StateMark D B => (true, markSlot D B m x.2))
      (fun m : StateMark D B => (false, markSlot D B m x.2)) x.1
  have hcls : ∀ x, endClass band B (sidePoint x) =
      Quotient.mk _ (.inl (.inl (slot x).2)) := by
    rintro ⟨m | m, b⟩
    · exact endClass_inl band B (.inl (.inl (markSlot D B m b)))
    · refine Eq.trans ?_ (endClass_inr band B (.inl (.inl (markSlot D B m b))))
      exact congrArg (fun z => endClass band B (inr z)) (pointAfter_slot band _).symm
  rw [show cutCount (IsDisorientedAt D B) _ = S.card by
    unfold cutCount
    exact congrArg Finset.card (Finset.ext fun y => by simp [S])]
  refine Eq.trans ?_
    ((Finset.card_product Finset.univ S).trans (congrArg (· * _) Fintype.card_bool))
  refine Finset.card_bij (fun x _ => slot x) (fun x hx => ?_) (fun x _ x' _ h => ?_) fun y hy => ?_
  · refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hcls x).symm.trans (Finset.mem_filter.1 hx).2⟩⟩⟩
    obtain ⟨m | m, b⟩ := x <;> exact m.1.2
  · obtain ⟨m | m, b⟩ := x <;> obtain ⟨m' | m', b'⟩ := x'
    · have := @markSlot_injective D B (m, b) (m', b') (congrArg Prod.snd h)
      exact congrArg (fun z : StateMark D B × Bool => ((inl z.1 : _ ⊕ _), z.2)) this
    · exact Bool.noConfusion (congrArg Prod.fst h : true = false)
    · exact Bool.noConfusion (congrArg Prod.fst h : false = true)
    · have := @markSlot_injective D B (m, b) (m', b') (congrArg Prod.snd h)
      exact congrArg (fun z : StateMark D B × Bool => ((inr z.1 : _ ⊕ _), z.2)) this
  · obtain ⟨u, y⟩ := y
    obtain ⟨-, hS⟩ := Finset.mem_product.1 hy
    obtain ⟨hP, hK⟩ := (Finset.mem_filter.1 hS).2
    obtain ⟨⟨m, b⟩, rfl⟩ := exists_markSlot (D := D) (B := B) hP
    cases u
    exacts [⟨(inr m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hcls (inr m, b)).trans (Finset.mem_filter.1 hK).2⟩, rfl⟩,
      ⟨(inl m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hcls (inl m, b)).trans (Finset.mem_filter.1 hK).2⟩, rfl⟩]

/-- The surface of a saddle in a state. -/
theorem isPointSurface_saddle :
    IsPointSurface (stateSurface (isSeamPairing_crossingMate (D := D) (D' := D.saddle band)
        (Equiv.refl _) B B) (MovieStep.saddleJoin band))
      (lowerPoint band) (upperPoint band) (joined band (IsDisorientedAt D B)) bandWeight := by
  set H := isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B
  set P := IsDisorientedAt D B
  set J := joined band P
  refine isPointSurface_stateSurface H _ (fun a => ⟨.inl a, rfl⟩)
    (fun a => (pointAfter_surjective band a).imp fun e he => congrArg some he)
    (linkedPoints_saddle band B).symm ?own ?seam
    (fun e he => absurd he (Option.some_ne_none _)) fun L hL a => ?deg
  case own =>
    intro e a a' ha ha'
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj ha'
    rcases e with z | (_ | _)
    exacts [.inl ⟨z, rfl, rfl⟩, .inr ⟨.inl rfl, .inl rfl⟩, .inr ⟨.inr rfl, .inr rfl⟩]
  case seam =>
    have hz : ∀ (z : EndPoint D (D.saddle band)) e,
        IsEndAt (lowerPoint band) (upperPoint band) e z →
        endClass band B z = Quotient.mk _ e := by
      rintro (z | z) e he
      · exact (Option.some.inj he) ▸ endClass_inl band B e
      · exact (Option.some.inj he) ▸ endClass_inr band B e
    rintro ⟨⟨⟨c, hc⟩, s⟩ | ⟨⟨c, hc⟩, s⟩, b⟩ e e' he he' <;>
      refine Quotient.exact ((hz _ _ he).symm.trans (Eq.trans ?_ (hz _ _ he')))
    · refine Eq.trans ?_ (congrArg (fun m => endClass band B (sidePoint (m, b)))
        (crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc s)).symm
      refine (endClass_inl band B (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b)))).trans ?_
      refine (endClass_inr band B (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b)))).symm.trans ?_
      exact congrArg (fun z => endClass band B (inr z)) (pointAfter_slot band _)
    · refine Eq.trans ?_ (congrArg (fun m => endClass band B (sidePoint (m, b)))
        (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc s)).symm
      refine Eq.trans ?_ (endClass_inl band B (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b)))).symm
      refine Eq.trans ?_ (endClass_inr band B (.inl (.inl (markSlot D B (⟨c, hc⟩, s) b))))
      exact congrArg (fun z => endClass band B (inr z)) (pointAfter_slot band _).symm
  case deg =>
    have hL' : ∀ {z : EndPoint D (D.saddle band)} {c},
        EndLiesOn (D := D) (D' := D.saddle band) B B z c →
        L (endAtom (D := D) (D' := D.saddle band) B B H.seamOf c) = endClass band B z :=
      fun {z c} hzc => by
      rcases z with z | z
      · exact (hL (.inl z) _ ⟨inl z, c, rfl, hzc, rfl⟩).trans (endClass_inl band B (.inl z)).symm
      · obtain ⟨e, rfl⟩ := pointAfter_surjective band z
        exact (hL e _ ⟨inr (pointAfter band e), c, rfl, hzc, rfl⟩).trans
          (endClass_inr band B e).symm
    obtain ⟨h₁, h₂⟩ := card_boundaryCurve_eq H (endClass band B) L hL' (L a)
    rw [h₁, h₂, card_sides]
    generalize L a = K
    induction K using Quotient.ind with | _ e => ?_
    have hcurves : ((Finset.univ.filter fun z => endClass band B z = Quotient.mk J e).image
        (Quotient.mk (curvePoints (D := D) (D' := D.saddle band) B B
          (crossingMate (Equiv.refl _) B B)))).card =
        curveCount P (before band P) (after band P)
          (Finset.univ.filter fun e' => Quotient.mk J e' = Quotient.mk J e) := by
      let φ : BandPoint D ⊕ BandPoint D → EndPoint D (D.saddle band) :=
        Sum.map (pointBefore band) (pointAfter band)
      let g : Quotient (curves P (before band P) (after band P)) →
          Quotient (curvePoints (D := D) (D' := D.saddle band) B B
            (crossingMate (Equiv.refl _) B B)) :=
        Quotient.map' φ fun ω ω' h => (curves_iff band B ω ω').1 h
      have hg : Injective g := fun x y => by
        induction x using Quotient.ind
        induction y using Quotient.ind
        exact fun h => Quotient.sound ((curves_iff band B _ _).2 (Quotient.exact h))
      have hcls : ∀ ω, endClass band B (φ ω) = Quotient.mk J (proj ω) := by
        rintro (e | e)
        exacts [endClass_inl band B e, endClass_inr band B e]
      rw [curveCount, ← Finset.card_image_of_injective _ hg, Finset.image_image]
      refine congrArg Finset.card ?_
      ext C
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨ω, rfl⟩ :=
          ((pointBefore_surjective band).sumMap (pointAfter_surjective band)) z
        exact ⟨ω, (hcls ω).symm.trans hz, rfl⟩
      · rintro ⟨ω, hω, rfl⟩
        exact ⟨φ ω, (hcls ω).trans hω, rfl⟩
    refine Eq.trans (congrArg (fun n : ℕ => 4 * (2 - (n : ℤ)) - _) hcurves) ?_
    have key := four_mul_card_bandCurves band P e
    rw [classWeight]
    simp only [bandWeight, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    have hb : Quotient.mk J (.inr true) = Quotient.mk J e ↔ J e (.inr true) :=
      ⟨fun h => J.symm (Quotient.exact h), fun h => Quotient.sound (J.symm h)⟩
    simp only [hb]
    generalize curveCount P (before band P) (after band P) _ = n at key ⊢
    generalize cutCount P _ = m at key ⊢
    split_ifs at key ⊢ <;> omega

/-- The weight of an edge on the common points: that of the slot. -/
def edgeWeight (B C : Finset (Fin D.numCrossings)) (e : BandPoint D) : ℤ :=
  Sum.elim (Sum.elim (fun y => cylinderWeight (Equiv.refl _) some some B C
    (Sum.inl y : MarkedPoint D.toUnorientedDiagram)) fun _ => 0) (fun _ => 0) e

/-- The weights of an edge read on the common points. -/
theorem sum_edgeWeight {D' : LinkDiagram} (hn : D'.numCrossings = D.numCrossings)
    (π : BandPoint D → MarkedPoint D'.toUnorientedDiagram)
    (hπ : ∀ y, π (.inl (.inl y)) = .inl (Prod.map (finCongr hn.symm) id y))
    (B C : Finset (Fin D.numCrossings)) (w : MarkedPoint D'.toUnorientedDiagram → ℤ)
    (hw : ∀ y, w (.inl (Prod.map (finCongr hn.symm) id y)) = edgeWeight B C (.inl (.inl y)))
    (hw' : ∀ i, w (.inr i) = 0) (z : MarkedPoint D'.toUnorientedDiagram) :
    ∑ e with π e = z, edgeWeight B C e = w z := by
  rcases z with y | i
  · obtain ⟨y, rfl⟩ := ((finCongr hn.symm).surjective.prodMap (surjective_id (α := Fin 4))) y
    rw [hw, Finset.sum_eq_single_of_mem (.inl (.inl y))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hπ y⟩) fun e he hne => ?_]
    rcases e with (y' | k) | side <;> try rfl
    have h := (hπ y').symm.trans (Finset.mem_filter.1 he).2
    exact absurd (congrArg (fun u => Sum.inl (Sum.inl u))
      (((finCongr hn.symm).injective.prodMap (injective_id (α := Fin 4))) (Sum.inl.inj h))) hne
  · rw [hw']
    refine Finset.sum_eq_zero fun e he => ?_
    rcases e with (y' | k) | side <;> try rfl
    exact absurd ((hπ y').symm.trans (Finset.mem_filter.1 he).2) Sum.inl_ne_inr

variable (C : Finset (Fin D.numCrossings))

/-- An edge before the band, on the common points. -/
theorem isPointSurface_edgeBefore :
    IsPointSurface (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D))
      (lowerPoint band) (lowerPoint band)
      (before band fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c) (edgeWeight B C) := by
  have h := (isCarried_self D).isPointSurface B C (isCarried_self D).samePoint_iff
  rw [carriedStrands_inl] at h
  refine h.comap (pointBefore_surjective band) (fun _ => .inl (Option.some_ne_none _)) fun z => ?_
  convert sum_edgeWeight (D := D) (D' := D) rfl (pointBefore band) (fun _ => rfl) B C
    (cylinderWeight (Equiv.refl _) some some B C) (fun _ => rfl) (fun i => by
      simp [cylinderWeight]) z

/-- An edge after the band, on the common points. -/
theorem isPointSurface_edgeAfter :
    IsPointSurface (stateSurface (isSeamPairing_crossingMate (D := D.saddle band)
        (D' := D.saddle band) (Equiv.refl _) B C) (samePoint (D.saddle band)))
      (upperPoint band) (upperPoint band)
      (after band fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c) (edgeWeight B C) := by
  have h := (isCarried_self (D.saddle band)).isPointSurface B C
    (isCarried_self (D.saddle band)).samePoint_iff
  rw [carriedStrands_inl] at h
  refine h.comap (pointAfter_surjective band) (fun _ => .inl (Option.some_ne_none _)) fun z => ?_
  convert sum_edgeWeight (D := D) (D' := D.saddle band) rfl (pointAfter band)
    (fun y => pointAfter_slot band y) B C
    (cylinderWeight (D := D.saddle band) (D' := D.saddle band) (Equiv.refl _) some some B C)
    (fun _ => rfl) (fun i => by simp [cylinderWeight]) z

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The surfaces of a saddle commute with the edges. -/
theorem stateHom_saddle_comp_edge :
    stateHom R ω (isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B)
        (MovieStep.saddleJoin band) ≫
      stateHom R ω (isSeamPairing_crossingMate (D := D.saddle band) (D' := D.saddle band)
        (Equiv.refl _) B C) (samePoint (D.saddle band)) =
    stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) ≫
      stateHom R ω (isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) C C)
        (MovieStep.saddleJoin band) := by
  set Q := fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D C c
  have hmid : ChangesOnce (D := D) (D' := D.saddle band) (D'' := D.saddle band) (Equiv.refl _)
      (Equiv.refl _) B B C := fun c => .inl Iff.rfl
  have hmid' : ChangesOnce (D := D) (D' := D) (D'' := D.saddle band) (Equiv.refl _)
      (Equiv.refl _) B C C := fun c => .inr Iff.rfl
  have hsome : ∀ {X : Type} (a : X), some a ≠ none := fun _ => Option.some_ne_none _
  refine stateHom_comp_eq_comp hmid hmid'
    (isPointSurface_stack_stateSurface hmid (isPointSurface_saddle band B)
      (isPointSurface_edgeAfter band B C) (fun e he => absurd he (hsome _))
      fun e _ => ⟨e, Setoid.refl' _ _, .inl (hsome _)⟩)
    (isPointSurface_stack_stateSurface hmid' (isPointSurface_edgeBefore band B C)
      (isPointSurface_saddle band C) (fun e he => absurd he (hsome _))
      fun e _ => ⟨e, Setoid.refl' _ _, .inl (hsome _)⟩) rfl ?_ (add_comm _ _)
  have hJ : ∀ {P : Fin D.numCrossings → Prop}, (∀ c, Q c → P c) →
      joined band P ≤ joined band Q := fun h =>
    joinPair_le (fun _ _ hxy => le_joinPair _ _ _ (cutSetoid_mono h hxy)) (joinPair_rel _ _ _)
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · refine (hJ fun c h => h.1).trans (joinPair_le le_sup_left ?_)
    exact (le_sup_right (α := Setoid (BandPoint D))) (joinPair_rel _ _ _)
  · refine (after_le_joined band Q).trans (joinPair_le le_sup_left ?_)
    exact (le_sup_right (α := Setoid (BandPoint D))) (joinPair_rel _ _ _)
  · have : joined band Q ≤ joined band (IsDisorientedAt D B) ⊔ after band Q := by
      rw [joined_eq band Q]
      exact joinPair_le le_sup_right
        ((le_sup_left (α := Setoid (BandPoint D))) (joinPair_rel _ _ _))
    exact (le_joinPair _ _ _).trans this
  · have : joined band Q ≤ joined band (IsDisorientedAt D B) ⊔ after band Q := by
      rw [joined_eq band Q]
      exact joinPair_le le_sup_right
        ((le_sup_left (α := Setoid (BandPoint D))) (joinPair_rel _ _ _))
    exact (hJ fun c h => h.2).trans this

end BandStrands

end Canon.ClarkMorrisonWalker

namespace Canon.LinkHomology.MovieStep

open ClarkMorrisonWalker CategoryTheory Sum

/-- A saddle has a disoriented map of degree minus one. -/
theorem exists_isDisorientedStepMap_saddle {D : LinkDiagram} (band : D.SaddleBand) {R : Type}
    [CommRing R] {ω : Rˣ} (h : IsSquareZero R ω D) (h' : IsSquareZero R ω (D.saddle band)) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex (D.saddle band) h',
      (MovieStep.saddle D band).IsDisorientedStepMap φ ∧ IsHomogeneous φ (-1) := by
  classical
  let x : ∀ (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin (D.saddle band).numCrossings)),
      StateHom R ω B B' := fun B B' =>
    sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B'
  have hx : ∀ B B', B' ≠ B → x B B' = 0 := fun B B' hne =>
    if_neg fun (e : B' = B.image _) => hne (e.trans Finset.image_id)
  have hxx : ∀ B, x B B = stateHom R ω (isSeamPairing_crossingMate (D := D)
      (D' := D.saddle band) (Equiv.refl _) B B) (saddleJoin band) := fun B =>
    if_pos Finset.image_id.symm
  let φ : disorientedComplex D h ⟶ disorientedComplex (D.saddle band) h' :=
    ofEntries x (fun B B' hne => hx B B' fun e => hne (by subst e; rfl)) fun B C _ => by
      refine (Finset.sum_eq_single B (fun B' _ hne => by rw [hx B B' hne, Limits.zero_comp])
        (fun hn => absurd (Finset.mem_univ _) hn)).trans (Eq.trans ?_ (Finset.sum_eq_single C
          (fun A _ hne => by rw [hx A C (Ne.symm hne), Limits.comp_zero])
          (fun hn => absurd (Finset.mem_univ _) hn)).symm)
      erw [hxx B, hxx C]
      by_cases hedge : IsEdge (D := D) B C
      · have e₁ : edgeMap ω D B C = (edgeSign D B C : R) •
            stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D) :=
          if_pos hedge
        have e₂ : edgeMap ω (D.saddle band) B C = (edgeSign D B C : R) •
            stateHom R ω (isSeamPairing_crossingMate (D := D.saddle band) (D' := D.saddle band)
              (Equiv.refl _) B C) (samePoint (D.saddle band)) := if_pos hedge
        refine (congrArg (fun z => _ ≫ z) e₂).trans (Eq.trans ?_ (congrArg (· ≫ _) e₁).symm)
        exact (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg _
          (BandStrands.stateHom_saddle_comp_edge band B C)).trans
            (Linear.smul_comp _ _ _ _ _ _).symm)
      · have e₁ : edgeMap ω D B C = 0 := if_neg hedge
        have e₂ : edgeMap ω (D.saddle band) B C = 0 := if_neg hedge
        refine (congrArg (fun z => _ ≫ z) e₂).trans (Eq.trans ?_ (congrArg (· ≫ _) e₁).symm)
        exact Limits.comp_zero.trans Limits.zero_comp.symm
  refine ⟨φ, fun B B' => mapEntry_ofEntries _ _ _ B B', isHomogeneous_of_mapEntry fun B B' _ => ?_⟩
  rw [show mapEntry φ B B' = x B B' from mapEntry_ofEntries _ _ _ B B']
  by_cases hB : B' = B
  · subst hB
    erw [hxx]
    refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
    have := (BandStrands.isPointSurface_saddle band B').four_mul_eulerChar
    simp only [BandStrands.bandWeight, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    have hs : stateShift (D.saddle band) B' = stateShift D B' := rfl
    omega
  · rw [hx B B' hB]
    exact Submodule.zero_mem _

end Canon.LinkHomology.MovieStep
