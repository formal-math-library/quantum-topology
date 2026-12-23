import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateCylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move

/-!
# The strands before and after a band

The points of a diagram with one for each side of a band carry the strands before and after the
saddle, cut at the same crossings. Joining the two sides makes these two partitions equal. The
slots, taken once before and once after and joined at cut crossings, give the boundary curves of
the surface; as edges and arcs reverse the direction, the band changes their number by one,
whether planar or not. So four times the curves and twice the cut slots of a class are eight,
and four more for the class of the band.

## Main results

* `ClarkMorrisonWalker.BandStrands.four_mul_card_bandCurves`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum Relation

/-- Over a set closed under a merged partition, the finer one has one class more exactly if the
set holds the merged points. -/
theorem card_image_of_isMerge {Ω : Type*} {s s' : Setoid Ω} {a c : Ω} (h : IsMerge s s' a c)
    (S : Finset Ω) (hS : ∀ x y, s' x y → x ∈ S → y ∈ S) :
    (S.image (Quotient.mk s)).card =
      (S.image (Quotient.mk s')).card + if a ∈ S then 1 else 0 := by
  have key : ∀ r : Setoid Ω, Nat.card (Quotient (Setoid.comap ((↑) : S → Ω) r)) =
      (S.image (Quotient.mk r)).card := fun r => by
    refine Eq.trans (Nat.card_congr ((Quotient.congrRight fun x y =>
      (Quotient.eq (r := r)).symm).trans (Setoid.quotientKerEquivRange
        fun x : S => Quotient.mk r (x : Ω)))) ?_
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun K => by simp)
  rw [← key, ← key]
  split_ifs with ha
  · exact (h.comap (π := ((↑) : S → Ω)) (a := ⟨a, ha⟩) (c := ⟨c, hS a c h.rel ha⟩)).card_quotient
  · rw [add_zero]
    refine Nat.card_congr (Quotient.congrRight fun x y => (h.rel_iff_of_not' fun hx => ?_).symm)
    exact ha (hS _ _ hx x.2)

variable {D : LinkDiagram} (band : D.SaddleBand)

namespace BandStrands

/-- The points of a diagram with one for each side of a band. -/
abbrev BandPoint (D : LinkDiagram) : Type :=
  MarkedPoint D.toUnorientedDiagram ⊕ Bool

/-- The points at the ends of a band. -/
def IsBandPoint : BandPoint D → Prop :=
  Sum.elim (fun z => z = band.ends.1 ∨ z = band.ends.2) fun _ => True

theorem point_ends : band.point band.ends.1 = band.newEnds.1 ∧
    (band.point band.ends.2 = band.newEnds.2 ∨ band.ends.2 = band.ends.1) := by
  cases band with
  | betweenEdges x u => exact ⟨rfl, .inl rfl⟩
  | edgeCircle x i => exact ⟨rfl, .inl (dif_pos rfl)⟩
  | onEdge x | onCircle x => exact ⟨rfl, .inr rfl⟩
  | betweenCircles i j h =>
    exact ⟨congrArg Sum.inr (dif_neg h), .inl (congrArg Sum.inr (dif_pos rfl))⟩

/-- Only the ends of a band become one point, and only they reach its sides. -/
theorem eq_or_isBandPoint_of_point_eq {e e' : BandPoint D}
    (h : pointAfter band e = pointAfter band e') :
    e = e' ∨ (IsBandPoint band e ∧ IsBandPoint band e') := by
  have key : (∀ z z', band.point z = band.point z' → z = z' ∨
      (IsBandPoint band (.inl z) ∧ IsBandPoint band (.inl z'))) ∧
      ∀ z, (band.point z = band.newEnds.1 ∨ band.point z = band.newEnds.2) →
        IsBandPoint band (.inl z) := by
    cases band with
    | betweenEdges x u => exact ⟨fun z z' h => .inl h, fun z h => h⟩
    | edgeCircle x i =>
      let b : D.SaddleBand := .edgeCircle x i
      have hp : ∀ z, b.point z = .inl x → z = .inl x ∨ z = .inr i := fun z hz => by
        rcases z with y | j
        · exact .inl (congrArg Sum.inl (Sum.inl.inj hz))
        · by_cases hj : j = i
          · exact .inr (congrArg Sum.inr hj)
          · exact absurd ((dif_neg hj).symm.trans hz) Sum.inr_ne_inl
      refine ⟨fun z z' h => ?_, fun z h => h.elim (hp z) (hp z)⟩
      replace h : b.point z = b.point z' := h
      by_cases hz : b.point z = .inl x
      · exact .inr ⟨hp z hz, hp z' (h.symm.trans hz)⟩
      refine .inl ?_
      have hj : ∀ {j}, b.point (.inr j) ≠ .inl x → j ≠ i := fun hz hj => hz (dif_pos hj)
      rcases z with y | j <;> rcases z' with y' | j'
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact absurd (h.trans (dif_neg (hj (h ▸ hz)))) Sum.inl_ne_inr
      · exact absurd ((dif_neg (hj hz)).symm.trans h) Sum.inr_ne_inl
      · have h' := ((dif_neg (hj hz)).symm.trans h).trans (dif_neg (hj (h ▸ hz)))
        exact congrArg Sum.inr (congrArg Subtype.val ((skipEquiv i).injective (Sum.inr.inj h')))
    | onEdge x | onCircle x =>
      refine ⟨fun z z' h => .inl ((injective_id.sumMap (Fin.castSucc_injective _)) h),
        fun z h => ?_⟩
      rcases h with h | h <;> rcases z with y | j
      all_goals
        first
        | exact .inl h
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h Sum.inr_ne_inl
        | exact absurd (Sum.inr.inj h) (Fin.castSucc_lt_last j).ne
        | exact .inl (congrArg Sum.inl (Sum.inl.inj h))
        | exact .inl (congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj h)))
    | betweenCircles i j ne =>
      let b : D.SaddleBand := .betweenCircles i j ne
      have hp : ∀ k, (hk : k ≠ j) → b.point (.inr k) = .inr (skipEquiv j ⟨k, hk⟩) :=
        fun k hk => congrArg Sum.inr (dif_neg hk)
      have hj : b.point (.inr j) = .inr (skipEquiv j ⟨i, ne⟩) := congrArg Sum.inr (dif_pos rfl)
      have hz : ∀ z, b.point z = .inr (skipEquiv j ⟨i, ne⟩) → z = .inr i ∨ z = .inr j := by
        rintro (y | k) h
        · exact absurd h Sum.inl_ne_inr
        by_cases hk : k = j
        · exact .inr (congrArg Sum.inr hk)
        have h' := Sum.inr.inj ((hp k hk).symm.trans h)
        exact .inl (congrArg Sum.inr (congrArg Subtype.val ((skipEquiv j).injective h')))
      refine ⟨fun z z' h => ?_, fun z h => hz z (h.elim id id)⟩
      replace h : b.point z = b.point z' := h
      by_cases hzj : b.point z = .inr (skipEquiv j ⟨i, ne⟩)
      · exact .inr ⟨hz z hzj, hz z' (h.symm.trans hzj)⟩
      refine .inl ?_
      rcases z with y | k <;> rcases z' with y' | k'
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · have hk : k ≠ j := fun e => hzj (e ▸ hj)
        have hk' : k' ≠ j := fun e => hzj (h.trans (e ▸ hj))
        have h' := Sum.inr.inj (((hp k hk).symm.trans h).trans (hp k' hk'))
        exact congrArg Sum.inr (congrArg Subtype.val ((skipEquiv j).injective h'))
  rcases e with z | side <;> rcases e' with z' | side'
  · exact (key.1 z z' h).imp_left (congrArg Sum.inl)
  · cases side'
    exacts [.inr ⟨key.2 z (.inl h), trivial⟩, .inr ⟨key.2 z (.inr h), trivial⟩]
  · cases side
    exacts [.inr ⟨trivial, key.2 z' (.inl h.symm)⟩, .inr ⟨trivial, key.2 z' (.inr h.symm)⟩]
  · exact .inr ⟨trivial, trivial⟩

variable (P : Fin D.numCrossings → Prop)

/-- The strands before the saddle on the common points. -/
def before : Setoid (BandPoint D) :=
  Setoid.comap (pointBefore band) (cutSetoid D P)

/-- The strands after the saddle on the common points. -/
def after : Setoid (BandPoint D) :=
  Setoid.comap (pointAfter band) (cutSetoid (D.saddle band) P)

/-- The classes of the surface of the saddle. -/
def joined : Setoid (BandPoint D) :=
  joinPair (before band P) (.inr false) (.inr true)

theorem pointAfter_slot (y : Fin D.numCrossings × Fin 4) :
    pointAfter band (.inl (.inl y)) = .inl y :=
  point_inl band y

variable {band P} in
theorem after_slot {y z : Fin (D.saddle band).numCrossings × Fin 4}
    (h : cutSetoid (D.saddle band) P (.inl y) (.inl z)) :
    after band P (.inl (.inl y)) (.inl (.inl z)) := by
  show cutSetoid (D.saddle band) P (pointAfter band _) (pointAfter band _)
  exact ((pointAfter_slot band y).symm ▸ (pointAfter_slot band z).symm ▸ h :)

omit band in
/-- The pull-back of a partition of points by strands is below one that joins along them. -/
theorem comap_cutSetoid_le {D' : LinkDiagram} {F : Type*}
    {π : F → MarkedPoint D'.toUnorientedDiagram}
    (hπ : Surjective π) {Q : Fin D'.numCrossings → Prop} {s : Setoid F}
    {sec : Fin D'.numCrossings × Fin 4 → F} (hsec : ∀ y, π (sec y) = .inl y)
    (hker : ∀ e e', π e = π e' → s e e') (hedge : ∀ y, s (sec y) (sec (D'.edge y)))
    (harc : ∀ y, ¬Q y.1 → s (sec y) (sec (orientedPartner D' y))) :
    Setoid.comap π (cutSetoid D' Q) ≤ s := by
  let t : Setoid (MarkedPoint D'.toUnorientedDiagram) :=
    { r := fun u v => ∀ e e', π e = u → π e' = v → s e e'
      iseqv :=
        { refl := fun u e e' he he' => hker e e' (he.trans he'.symm)
          symm := fun h e e' he he' => s.symm (h e' e he' he)
          trans := fun {u v w} h h' e e' he he' => by
            obtain ⟨g, hg⟩ := hπ v
            exact s.trans (h e g he hg) (h' g e' hg he') } }
  have ht : cutSetoid D' Q ≤ t := cutSetoid_le_iff.2
    ⟨fun y e e' he he' => s.trans (hker e _ (he.trans (hsec y).symm))
      (s.trans (hedge y) (hker _ e' ((hsec _).trans he'.symm))),
    fun y hy e e' he he' => s.trans (hker e _ (he.trans (hsec y).symm))
      (s.trans (harc y hy) (hker _ e' ((hsec _).trans he'.symm)))⟩
  exact fun e e' h => ht h e e' rfl rfl

theorem before_band (e : BandPoint D) (he : IsBandPoint band e) :
    joined band P e (.inr false) := by
  have hab := (joined band P).symm (joinPair_rel (before band P) (.inr false) (.inr true))
  rcases e with z | (_ | _)
  · rcases he with rfl | rfl
    · exact le_joinPair _ _ _ (show cutSetoid D P _ _ from Setoid.refl' _ _)
    · exact (joined band P).trans
        (le_joinPair _ _ _ (show cutSetoid D P (pointBefore band _) (pointBefore band (.inr true))
          from Setoid.refl' _ _)) hab
  · exact Setoid.refl' _ _
  · exact hab

theorem after_band (e : BandPoint D) (he : IsBandPoint band e) :
    joinPair (after band P) (.inr false) (.inr true) e (.inr false) := by
  set J := joinPair (after band P) (.inr false) (.inr true)
  have hab := J.symm (joinPair_rel (after band P) (.inr false) (.inr true))
  have hend : J (.inl band.ends.1) (.inr false) := le_joinPair _ _ _
    (show cutSetoid (D.saddle band) P (band.point band.ends.1) band.newEnds.1 by
      rw [(point_ends band).1]; exact Setoid.refl' _ _)
  rcases e with z | (_ | _)
  · rcases he with rfl | rfl
    · exact hend
    · rcases (point_ends band).2 with h | h
      · exact J.trans (le_joinPair _ _ _
          (show cutSetoid (D.saddle band) P (band.point band.ends.2) band.newEnds.2 by
            rw [h]; exact Setoid.refl' _ _)) hab
      · exact h ▸ hend
  · exact J.refl _
  · exact hab

theorem eq_or_isBandPoint_of_pointBefore_eq {e e' : BandPoint D}
    (h : pointBefore band e = pointBefore band e') :
    e = e' ∨ (IsBandPoint band e ∧ IsBandPoint band e') := by
  rcases e with z | side <;> rcases e' with z' | side'
  · exact .inl (congrArg Sum.inl h)
  · cases side'
    exacts [.inr ⟨.inl h, trivial⟩, .inr ⟨.inr h, trivial⟩]
  · cases side
    exacts [.inr ⟨trivial, .inl h.symm⟩, .inr ⟨trivial, .inr h.symm⟩]
  · exact .inr ⟨trivial, trivial⟩

/-- Joining the sides of the band makes the strands before and after the same. -/
theorem joined_eq : joined band P = joinPair (after band P) (.inr false) (.inr true) := by
  apply le_antisymm <;> refine joinPair_le ?_ (joinPair_rel _ _ _)
  · set J := joinPair (after band P) (.inr false) (.inr true)
    refine comap_cutSetoid_le (pointBefore_surjective band) (sec := fun y => .inl (.inl y))
      (fun _ => rfl) (fun e e' h => ?_) (fun y => ?_) fun y hy => ?_
    · rcases eq_or_isBandPoint_of_pointBefore_eq band h with rfl | ⟨he, he'⟩
      exacts [J.refl e, J.trans (after_band band P e he) (J.symm (after_band band P e' he'))]
    · have hedge : ∀ z, J (.inl (.inl z)) (.inl (.inl ((D.saddle band).edge z))) := fun z =>
        le_joinPair _ _ _ (after_slot (cutSetoid_edge (D := D.saddle band) z))
      revert y
      show ∀ y : Fin D.numCrossings × Fin 4, _
      intro y
      cases band with
      | betweenEdges x u hx hu ne hb =>
        set band : D.SaddleBand := .betweenEdges x u hx hu ne hb
        obtain ⟨hex, heu, hrest⟩ := LinkDiagram.edge_saddle_betweenEdges hx hu ne hb
        have hxu : J (.inl (.inl x)) (.inl (.inl u)) := J.trans (after_band band P _ (.inl rfl))
          (J.symm (after_band band P _ (.inr rfl)))
        have hx' : J (.inl (.inl x)) (.inl (.inl (D.edge x))) :=
          J.trans hxu (heu ▸ hedge u)
        have hu' : J (.inl (.inl u)) (.inl (.inl (D.edge u))) :=
          J.trans (J.symm hxu) (hex ▸ hedge x)
        by_cases h₁ : y = x
        · exact h₁ ▸ hx'
        by_cases h₂ : y = u
        · exact h₂ ▸ hu'
        by_cases h₃ : y = D.edge x
        · subst h₃
          rw [D.edge_edge]
          exact J.symm hx'
        by_cases h₄ : y = D.edge u
        · subst h₄
          rw [D.edge_edge]
          exact J.symm hu'
        exact hrest y h₁ h₂ h₃ h₄ ▸ hedge y
      | _ => exact hedge y
    · exact le_joinPair _ _ _ (after_slot (cutSetoid_orientedPartner (D := D.saddle band) hy))
  · set J := joined band P
    refine comap_cutSetoid_le (pointAfter_surjective band) (sec := fun y => .inl (.inl y))
      (pointAfter_slot band) (fun e e' h => ?_) (fun y => ?_) fun y hy => ?_
    · rcases eq_or_isBandPoint_of_point_eq band h with rfl | ⟨he, he'⟩
      exacts [J.refl e, J.trans (before_band band P e he) (J.symm (before_band band P e' he'))]
    · have hedge : ∀ z, J (.inl (.inl z)) (.inl (.inl (D.edge z))) := fun z =>
        le_joinPair _ _ _ (show cutSetoid D P _ _ from cutSetoid_edge z)
      revert y
      show ∀ y : Fin D.numCrossings × Fin 4, _
      intro y
      cases band with
      | betweenEdges x u hx hu ne hb =>
        set band : D.SaddleBand := .betweenEdges x u hx hu ne hb
        obtain ⟨hex, heu, hrest⟩ := LinkDiagram.edge_saddle_betweenEdges hx hu ne hb
        have hxu : J (.inl (.inl x)) (.inl (.inl u)) := J.trans (before_band band P _ (.inl rfl))
          (J.symm (before_band band P _ (.inr rfl)))
        have hx' : J (.inl (.inl x)) (.inl (.inl (D.edge u))) := J.trans hxu (hedge u)
        have hu' : J (.inl (.inl u)) (.inl (.inl (D.edge x))) := J.trans (J.symm hxu) (hedge x)
        by_cases h₁ : y = x
        · subst h₁
          exact hex.symm ▸ hx'
        by_cases h₂ : y = u
        · subst h₂
          exact heu.symm ▸ hu'
        by_cases h₃ : y = D.edge x
        · subst h₃
          rw [show (D.saddle band).edge (D.edge x) = u from
            heu ▸ (D.saddle band).edge_edge u]
          exact J.symm hu'
        by_cases h₄ : y = D.edge u
        · subst h₄
          rw [show (D.saddle band).edge (D.edge u) = x from
            hex ▸ (D.saddle band).edge_edge x]
          exact J.symm hx'
        rw [show (D.saddle band).edge y = D.edge y from hrest y h₁ h₂ h₃ h₄]
        exact hedge y
      | _ => exact hedge y
    · exact le_joinPair _ _ _ (show cutSetoid D P _ _ from cutSetoid_orientedPartner hy)

/-- One step along a boundary curve: along a strand at either end, or up the seam at a cut slot. -/
def CurveStep (s s' : Setoid (BandPoint D)) :
    BandPoint D ⊕ BandPoint D → BandPoint D ⊕ BandPoint D → Prop
  | .inl e, .inl e' => s e e'
  | .inr e, .inr e' => s' e e'
  | .inl e, .inr e' => ∃ y, P y.1 ∧ e = .inl (.inl y) ∧ e' = .inl (.inl y)
  | .inr _, .inl _ => False

/-- The points on one boundary curve of a surface over two partitions into strands. -/
def curves (s s' : Setoid (BandPoint D)) : Setoid (BandPoint D ⊕ BandPoint D) :=
  EqvGen.setoid (CurveStep P s s')

variable {P} in
theorem curves_le {s s' : Setoid (BandPoint D)} {t : Setoid (BandPoint D ⊕ BandPoint D)}
    (hl : ∀ e e', s e e' → t (.inl e) (.inl e'))
    (hr : ∀ e e', s' e e' → t (.inr e) (.inr e'))
    (hv : ∀ y, P y.1 → t (.inl (.inl (.inl y))) (.inr (.inl (.inl y)))) : curves P s s' ≤ t := by
  intro ω ω' h
  induction h with
  | rel ω ω' h =>
    rcases ω with e | e <;> rcases ω' with e' | e'
    · exact hl e e' h
    · obtain ⟨y, hy, rfl, rfl⟩ := h
      exact hv y hy
    · exact h.elim
    · exact hr e e' h
  | refl _ => exact t.refl _
  | symm _ _ _ ih => exact t.symm ih
  | trans _ _ _ _ _ ih ih' => exact t.trans ih ih'

/-- The point under a point of either end. -/
def proj : BandPoint D ⊕ BandPoint D → BandPoint D :=
  Sum.elim id id

theorem curves_le_joined : curves P (before band P) (after band P) ≤
    Setoid.comap proj (joined band P) :=
  curves_le (fun _ _ h => le_joinPair _ _ _ h)
    (fun e e' h => (show joined band P e e' from (joined_eq band P) ▸ le_joinPair _ _ _ h))
    fun _ _ => (joined band P).refl _

theorem curves_before_le : curves P (before band P) (before band P) ≤
    Setoid.comap proj (before band P) :=
  curves_le (fun _ _ h => h) (fun _ _ h => h) fun _ _ => (before band P).refl _

omit band in
/-- Between two different edges the band joins two boundary curves or divides one. -/
theorem curves_band_iff_of_betweenEdges {x u : Fin D.numCrossings × Fin 4}
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u) (hb : D.CanBand x u) :
    curves P (before (.betweenEdges x u hx hu ne hb) P) (after (.betweenEdges x u hx hu ne hb) P)
        (.inr (.inr false)) (.inr (.inr true)) ↔
      ¬before (.betweenEdges x u hx hu ne hb) P (.inr false) (.inr true) := by
  obtain ⟨hex, heu, hrest⟩ := LinkDiagram.edge_saddle_betweenEdges hx hu ne hb
  set band : D.SaddleBand := .betweenEdges x u hx hu ne hb
  let f : (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) →
      (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) := Sum.elim
    (fun y => if P y.1 then .inr y else .inl (orientedPartner D y))
    (fun y => if P y.1 then .inl y else .inr (orientedPartner D y))
  let g : (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) →
      (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) := Sum.map D.edge D.edge
  let g' : (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) →
      (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) :=
    Sum.map D.edge (D.saddle band).edge
  let ε : (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) → Bool :=
    Sum.elim (fun y => !D.isOutgoing y) D.isOutgoing
  have hout : ∀ y, D.isOutgoing (D.edge y) = !D.isOutgoing y := D.edge_outgoing
  have hout' : ∀ y, D.isOutgoing ((D.saddle band).edge y) = !D.isOutgoing y :=
    (D.saddle band).edge_outgoing
  have key := isMerge_or_isMerge_of_alternating (f := f) (g := g) (g' := g') ε
    (by rintro (y | y) <;> by_cases hy : P y.1 <;>
      simp [f, hy, orientedPartner_involutive y])
    (by rintro (y | y) <;> simp [g, D.edge_edge])
    (by rintro (y | y) <;> by_cases hy : P y.1 <;>
      simp [f, ε, hy, isOutgoing_orientedPartner])
    (by rintro (y | y) <;> simp [g, ε, hout])
    (by rintro (y | y)
        · exact congrArg Sum.inl (D.edge_edge y)
        · exact congrArg Sum.inr ((D.saddle band).edge_edge y))
    (by rintro (y | y)
        · exact congrArg (!·) (hout y)
        · exact hout' y)
    (p := .inr x) (q := .inr u) hx hu (fun e => ne (Sum.inr.inj e))
    (congrArg Sum.inr hex) (congrArg Sum.inr heu) (fun z h₁ h₂ h₃ h₄ => by
      rcases z with z | z
      · rfl
      · exact congrArg Sum.inr (hrest z (fun e => h₁ (congrArg Sum.inr e))
          (fun e => h₂ (congrArg Sum.inr e)) (fun e => h₃ (congrArg Sum.inr e))
          fun e => h₄ (congrArg Sum.inr e)))
  -- the slots of the two ends sit in the points
  let ι : (Fin D.numCrossings × Fin 4) ⊕ (Fin D.numCrossings × Fin 4) → BandPoint D ⊕ BandPoint D :=
    Sum.map (fun y => .inl (.inl y)) fun y => .inl (.inl y)
  have hι : ∀ s' : Setoid (BandPoint D), ∀ g₀, (∀ y, s' (.inl (.inl y)) (.inl (.inl (g₀ y)))) →
      (∀ y, ¬P y.1 → s' (.inl (.inl y)) (.inl (.inl (orientedPartner D y)))) →
      generatedSetoid f (Sum.map D.edge g₀) ≤
        Setoid.comap ι (curves P (before band P) s') := fun s' g₀ he ha => by
    refine generatedSetoid_le_iff.2 ⟨?_, ?_⟩
    · rintro (y | y) <;> by_cases hy : P y.1 <;> simp only [f, hy, Sum.elim_inl, Sum.elim_inr,
        if_true, if_false]
      · exact .rel _ _ ⟨y, hy, rfl, rfl⟩
      · exact .rel _ _ (show cutSetoid D P _ _ from cutSetoid_orientedPartner hy)
      · exact .symm _ _ (.rel _ _ ⟨y, hy, rfl, rfl⟩)
      · exact .rel _ _ (ha y hy)
    · rintro (y | y)
      · exact .rel _ _ (show cutSetoid D P _ _ from cutSetoid_edge y)
      · exact .rel _ _ (he y)
  have hends : ∀ (s' : Setoid (BandPoint D)),
      s' (.inr false) (.inl (.inl x)) → s' (.inr true) (.inl (.inl u)) →
      (curves P (before band P) s' (.inr (.inr false)) (.inr (.inr true)) ↔
        curves P (before band P) s' (ι (.inr x)) (ι (.inr u))) := fun s' h₁ h₂ =>
    have e₁ : curves P (before band P) s' (.inr (.inr false)) (ι (.inr x)) :=
      .rel _ _ (show CurveStep P _ s' (.inr (.inr false)) (ι (.inr x)) from h₁)
    have e₂ : curves P (before band P) s' (.inr (.inr true)) (ι (.inr u)) :=
      .rel _ _ (show CurveStep P _ s' (.inr (.inr true)) (ι (.inr u)) from h₂)
    ⟨fun h => .trans _ _ _ (.symm _ _ e₁) (.trans _ _ _ h e₂),
      fun h => .trans _ _ _ e₁ (.trans _ _ _ h (.symm _ _ e₂))⟩
  refine ⟨fun h hr => ?_, fun hr => ?_⟩
  · -- read the curves on the slots
    rcases key with ⟨hn, -⟩ | ⟨-, hm⟩
    · refine hn ?_
      let t : Setoid (MarkedPoint D.toUnorientedDiagram) :=
        { r := fun a b => a = b ∨ ∃ y z, a = .inl y ∧ b = .inl z ∧
            generatedSetoid f g (.inr y) (.inr z)
          iseqv :=
            { refl := fun a => .inl rfl
              symm := fun h => h.imp Eq.symm fun ⟨y, z, ha, hb, h⟩ =>
                ⟨z, y, hb, ha, (generatedSetoid f g).symm h⟩
              trans := fun h h' => by
                rcases h with rfl | ⟨y, z, rfl, rfl, h⟩
                · exact h'
                rcases h' with rfl | ⟨z', w, hz, rfl, h'⟩
                · exact .inr ⟨y, z, rfl, rfl, h⟩
                · exact .inr ⟨y, w, rfl, rfl,
                    (generatedSetoid f g).trans h (Sum.inl.inj hz ▸ h')⟩ } }
      have ht : cutSetoid D P ≤ t := cutSetoid_le_iff.2
        ⟨fun y => .inr ⟨_, _, rfl, rfl, generatedSetoid_apply_right f g (.inr y)⟩,
          fun y hy => .inr ⟨_, _, rfl, rfl, by
            have := generatedSetoid_apply_left f g (.inr y)
            simpa [f, hy] using this⟩⟩
      rcases ht (show cutSetoid D P (.inl x) (.inl u) from hr) with e | ⟨_, _, e, e', h'⟩
      · exact absurd (Sum.inl.inj e) ne
      · exact Sum.inl.inj e ▸ Sum.inl.inj e' ▸ h'
    · refine hm.not_rel ?_
      let s₁ := generatedSetoid f g'
      let Φ : BandPoint D ⊕ BandPoint D →
          MarkedPoint D.toUnorientedDiagram ⊕ MarkedPoint D.toUnorientedDiagram :=
        Sum.map (pointBefore band) (pointAfter band)
      let σ : MarkedPoint D.toUnorientedDiagram ⊕ MarkedPoint D.toUnorientedDiagram →
          Quotient s₁ ⊕ (Fin D.numFreeCircles ⊕ Fin D.numFreeCircles) :=
        Sum.elim (Sum.elim (fun y => .inl (Quotient.mk s₁ (.inl y))) fun i => .inr (.inl i))
          (Sum.elim (fun y => .inl (Quotient.mk s₁ (.inr y))) fun i => .inr (.inr i))
      have hl : cutSetoid D P ≤ Setoid.comap (fun a => σ (.inl a)) ⊥ := cutSetoid_le_iff.2
        ⟨fun y => congrArg Sum.inl (Quotient.sound (generatedSetoid_apply_right f g' (.inl y))),
          fun y hy => congrArg Sum.inl (Quotient.sound (by
            have := generatedSetoid_apply_left f g' (.inl y)
            simpa [f, hy] using this))⟩
      have hr' : cutSetoid (D.saddle band) P ≤ Setoid.comap (fun a => σ (.inr a)) ⊥ :=
        cutSetoid_le_iff.2
          ⟨fun y => congrArg Sum.inl (Quotient.sound (generatedSetoid_apply_right f g' (.inr y))),
            fun y hy => congrArg Sum.inl (Quotient.sound (by
              have := generatedSetoid_apply_left f g' (.inr y)
              rwa [show f (.inr y) = .inr (orientedPartner D y) from if_neg hy] at this))⟩
      have hcv : curves P (before band P) (after band P) ≤ Setoid.comap (σ ∘ Φ) ⊥ :=
        curves_le (fun _ _ h => hl h) (fun _ _ h => hr' h) fun y hy =>
          congrArg Sum.inl (Quotient.sound (by
            have := generatedSetoid_apply_left f g' (.inl y)
            simpa [f, hy] using this))
      exact Quotient.exact (Sum.inl.inj (hcv h))
  · rcases key with ⟨-, hm⟩ | ⟨hp, -⟩
    · refine (hends _ (show cutSetoid (D.saddle band) P _ _ from Setoid.refl' _ _)
        (show cutSetoid (D.saddle band) P _ _ from Setoid.refl' _ _)).2 ?_
      exact hι _ _ (fun y => after_slot (cutSetoid_edge (D := D.saddle band) y))
        (fun y hy => after_slot (cutSetoid_orientedPartner (D := D.saddle band) hy)) hm.rel
    · refine absurd ?_ hr
      have h := hι (before band P) D.edge
        (fun y => show cutSetoid D P _ _ from cutSetoid_edge y)
        (fun y hy => show cutSetoid D P _ _ from cutSetoid_orientedPartner hy) hp
      exact curves_before_le band P ((hends (before band P)
        (show cutSetoid D P _ _ from Setoid.refl' _ _)
        (show cutSetoid D P _ _ from Setoid.refl' _ _)).2 h)

omit band in
/-- A free circle is a strand by itself. -/
theorem eq_inr_of_cutSetoid {D : LinkDiagram} {Q : Fin D.numCrossings → Prop}
    {a : MarkedPoint D.toUnorientedDiagram} {i : Fin D.numFreeCircles}
    (h : cutSetoid D Q a (.inr i)) : a = .inr i := by
  have : cutSetoid D Q ≤ Setoid.comap (Sum.elim (fun _ => none) some) ⊥ :=
    cutSetoid_le_iff.2 ⟨fun _ => rfl, fun _ _ => rfl⟩
  rcases a with y | k
  · exact absurd (this h) (Option.some_ne_none i).symm
  · exact congrArg Sum.inr (Option.some.inj (this h))

variable {band} in
/-- No curve leads to a side of the band that is a circle cut off. -/
theorem not_curves_of_circle_cut_off {i : Fin band.numFreeCircles}
    (h₂ : band.newEnds.2 = .inr i) (h₁ : band.newEnds.1 ≠ .inr i) :
    ¬curves P (before band P) (after band P) (.inr (.inr false)) (.inr (.inr true)) := by
  intro h
  let isNew : BandPoint D ⊕ BandPoint D → Prop :=
    Sum.elim (fun _ => False) fun e => pointAfter band e = .inr i
  have hslot : ∀ y, pointAfter band (.inl (.inl y)) ≠ .inr i := fun y he =>
    Sum.inl_ne_inr ((pointAfter_slot band y).symm.trans he)
  have hcv : curves P (before band P) (after band P) ≤ Setoid.comap isNew ⊥ := by
    refine curves_le (fun _ _ _ => rfl) (fun e e' h => propext ⟨fun he => ?_, fun he => ?_⟩)
      fun y _ => propext (iff_of_false id (hslot y))
    · replace he : pointAfter band e = .inr i := he
      have h' : cutSetoid (D.saddle band) P (pointAfter band e') (pointAfter band e) :=
        Setoid.symm' _ h
      rw [he] at h'
      exact eq_inr_of_cutSetoid (D := D.saddle band) h'
    · replace he : pointAfter band e' = .inr i := he
      have h' : cutSetoid (D.saddle band) P (pointAfter band e) (pointAfter band e') := h
      rw [he] at h'
      exact eq_inr_of_cutSetoid (D := D.saddle band) h'
  exact h₁ ((iff_of_eq (hcv h)).2 h₂)

/-- The band joins the curves at its sides exactly if the strands at its ends differ. -/
theorem curves_band_iff :
    curves P (before band P) (after band P) (.inr (.inr false)) (.inr (.inr true)) ↔
      ¬before band P (.inr false) (.inr true) := by
  cases band with
  | betweenEdges x u hx hu ne hb => exact curves_band_iff_of_betweenEdges P hx hu ne hb
  | edgeCircle x i =>
    exact iff_of_true (.rel _ _ (show cutSetoid (D.saddle (.edgeCircle x i)) P (.inl x) (.inl x)
      from Setoid.refl' _ _)) fun h => Sum.inl_ne_inr (eq_inr_of_cutSetoid h)
  | betweenCircles i j ne =>
    exact iff_of_true (.rel _ _ (show cutSetoid (D.saddle (.betweenCircles i j ne)) P
      (.inr _) (.inr _) from Setoid.refl' _ _)) fun h => ne (Sum.inr.inj (eq_inr_of_cutSetoid h))
  | onEdge x =>
    exact iff_of_false (not_curves_of_circle_cut_off P rfl Sum.inl_ne_inr)
      (not_not.2 (show cutSetoid D P _ _ from Setoid.refl' _ _))
  | onCircle x =>
    exact iff_of_false (not_curves_of_circle_cut_off P rfl
      fun h => (Fin.castSucc_lt_last x).ne (Sum.inr.inj h))
      (not_not.2 (show cutSetoid D P _ _ from Setoid.refl' _ _))

/-- The number of curves over a set of points. -/
def curveCount (s s' : Setoid (BandPoint D)) (S : Finset (BandPoint D)) : ℕ :=
  ((Finset.univ.filter fun ω : BandPoint D ⊕ BandPoint D => proj ω ∈ S).image
    (Quotient.mk (curves P s s'))).card

/-- The number of cut slots in a set of points. -/
def cutCount (S : Finset (BandPoint D)) : ℕ :=
  (Finset.univ.filter fun y : Fin D.numCrossings × Fin 4 => P y.1 ∧ .inl (.inl y) ∈ S).card

/-- A strand of the product has one curve and two cut slots, or two curves and none. -/
theorem four_mul_curveCount_class (e : BandPoint D) :
    4 * curveCount P (before band P) (before band P)
        (Finset.univ.filter fun e' => Quotient.mk (before band P) e' = Quotient.mk _ e) +
      2 * cutCount P
        (Finset.univ.filter fun e' => Quotient.mk (before band P) e' = Quotient.mk _ e) = 8 := by
  set r := before band P
  have hmem : ∀ e', e' ∈ Finset.univ.filter (fun e' => Quotient.mk r e' = Quotient.mk _ e) ↔
      r e' e := fun e' => by
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact Quotient.eq
  have hcut : ∀ y, r (.inl (.inl y)) e ↔ cutSetoid D P (.inl y) (pointBefore band e) :=
    fun _ => Iff.rfl
  by_cases hy : ∃ y, P y.1 ∧ r (.inl (.inl y)) e
  · obtain ⟨y, hP, hy⟩ := hy
    have h2 : cutCount P (Finset.univ.filter fun e' => Quotient.mk r e' = Quotient.mk _ e) = 2 := by
      obtain ⟨z, hz⟩ : ∃ z, pointBefore band e = .inl z := by
        rcases hz : pointBefore band e with z | i
        · exact ⟨z, rfl⟩
        · exact absurd (eq_inr_of_cutSetoid (hz ▸ (hcut y).1 hy :)) Sum.inl_ne_inr
      refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun w _ => ?_))
        (card_cut_of_mem (P := P) hP (x := z) (Setoid.symm' _ (hz ▸ (hcut y).1 hy :)))
      rw [hmem, hcut, hz]
      exact ⟨fun h => ⟨Setoid.symm' _ h.2, h.1⟩, fun h => ⟨h.2, Setoid.symm' _ h.1⟩⟩
    have h1 : curveCount P r r
        (Finset.univ.filter fun e' => Quotient.mk r e' = Quotient.mk _ e) = 1 := by
      refine Finset.card_eq_one.2 ⟨Quotient.mk _ (.inl (.inl (.inl y))), Finset.ext fun K => ?_⟩
      simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, fun h => ⟨.inl (.inl (.inl y)), Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hmem _).2 hy⟩, h.symm⟩⟩
      rintro ⟨ω, hω, rfl⟩
      have hω' : r (proj ω) (.inl (.inl y)) :=
        r.trans ((hmem _).1 (Finset.mem_filter.1 hω).2) (r.symm hy)
      refine Quotient.sound ?_
      rcases ω with w | w
      · exact .rel _ _ hω'
      · exact .trans _ _ _
          (show curves P r r (.inr w) (.inr (.inl (.inl y))) from .rel _ _ hω')
          (.symm _ _ (show curves P r r (.inl (.inl (.inl y))) (.inr (.inl (.inl y))) from
            .rel _ _ ⟨y, hP, rfl, rfl⟩))
    rw [h1, h2]
  · push Not at hy
    have h0 : cutCount P (Finset.univ.filter fun e' => Quotient.mk r e' = Quotient.mk _ e) = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ h => hy y h.1 ((hmem _).1 h.2))
    let side : BandPoint D ⊕ BandPoint D → Prop := fun ω => ω.isLeft = true ∧ r (proj ω) e
    have hcv : curves P r r ≤ Setoid.comap side ⊥ := by
      refine curves_le (fun a b h => propext ?_) (fun a b h => propext ?_) fun y hP => propext ?_
      · exact and_congr_right fun _ => ⟨r.trans (r.symm h), r.trans h⟩
      · exact iff_of_false (fun h => Bool.noConfusion h.1) fun h => Bool.noConfusion h.1
      · exact iff_of_false (fun h => hy y hP h.2) fun h => Bool.noConfusion h.1
    have h2 : curveCount P r r
        (Finset.univ.filter fun e' => Quotient.mk r e' = Quotient.mk _ e) = 2 := by
      refine Finset.card_eq_two.2 ⟨Quotient.mk _ (.inl e), Quotient.mk _ (.inr e), fun h => ?_,
        Finset.ext fun K => ?_⟩
      · exact Bool.noConfusion ((iff_of_eq (hcv (Quotient.exact h))).1 ⟨rfl, r.refl e⟩).1
      · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ω, hω, rfl⟩
          have hω' : r (proj ω) e := (hmem _).1 (Finset.mem_filter.1 hω).2
          rcases ω with w | w
          exacts [.inl (Quotient.sound (.rel _ _ hω')), .inr (Quotient.sound (.rel _ _ hω'))]
        · rintro (rfl | rfl)
          exacts [⟨.inl e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 (r.refl e)⟩, rfl⟩,
            ⟨.inr e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 (r.refl e)⟩, rfl⟩]
    rw [h0, h2]

/-- Over whole strands of the product, four times the curves and twice the cut slots are eight
for each strand. -/
theorem four_mul_curveCount_before (S : Finset (BandPoint D))
    (hS : ∀ a b, before band P a b → a ∈ S → b ∈ S) :
    4 * curveCount P (before band P) (before band P) S + 2 * cutCount P S =
      8 * (S.image (Quotient.mk (before band P))).card := by
  set r := before band P
  set T := S.image (Quotient.mk r)
  have hfib : ∀ K ∈ T, ∀ a, Quotient.mk r a = K → a ∈ S := fun K hK a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hK
    exact hS b a (r.symm (Quotient.exact ha)) hb
  have hN : curveCount P r r S = ∑ K ∈ T,
      curveCount P r r (Finset.univ.filter fun e' => Quotient.mk r e' = K) := by
    refine (Finset.card_eq_sum_card_fiberwise (f := Quotient.map' proj (curves_before_le band P))
      (t := T) fun c hc => ?_).trans (Finset.sum_congr rfl fun K hK => ?_)
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image.2 ⟨proj ω, (Finset.mem_filter.1 hω).2, rfl⟩
    · rw [Finset.filter_image, Finset.filter_filter]
      refine congrArg Finset.card (congrArg _ (Finset.filter_congr fun ω _ => ?_))
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h.2⟩, fun h => ⟨hfib K hK _ h.2, h.2⟩⟩
  have hM : cutCount P S = ∑ K ∈ T,
      cutCount P (Finset.univ.filter fun e' => Quotient.mk r e' = K) := by
    refine (Finset.card_eq_sum_card_fiberwise
      (f := fun y => Quotient.mk r (.inl (.inl y))) (t := T) fun y hy =>
        Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).2.2).trans
      (Finset.sum_congr rfl fun K hK => ?_)
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, Finset.mem_univ _, h.2⟩,
      fun h => ⟨⟨h.1, hfib K hK _ h.2.2⟩, h.2.2⟩⟩
  rw [hN, hM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  induction K using Quotient.ind with | _ e => ?_
  exact four_mul_curveCount_class band P e

/-- In each class of the saddle four times the curves and twice the cut slots are eight, with four
more in the class of the band. -/
theorem four_mul_card_bandCurves (e : BandPoint D) :
    4 * curveCount P (before band P) (after band P)
        (Finset.univ.filter fun e' => Quotient.mk (joined band P) e' = Quotient.mk _ e) +
      2 * cutCount P
        (Finset.univ.filter fun e' => Quotient.mk (joined band P) e' = Quotient.mk _ e) =
      8 + if joined band P e (.inr true) then 4 else 0 := by
  set r := before band P
  set r' := after band P
  set J := joined band P
  set a : BandPoint D := .inr false
  set b : BandPoint D := .inr true
  set S := Finset.univ.filter fun e' => Quotient.mk J e' = Quotient.mk _ e
  have hmem : ∀ e', e' ∈ S ↔ J e' e := fun e' => by
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact Quotient.eq
  have hS : ∀ x y, J x y → x ∈ S → y ∈ S := fun x y h hx =>
    (hmem y).2 (J.trans (J.symm h) ((hmem x).1 hx))
  have hrJ : r ≤ J := le_joinPair _ _ _
  have hSJ : S.image (Quotient.mk J) = {Quotient.mk J e} := Finset.ext fun K => by
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx, hK⟩ => hK ▸ (Finset.mem_filter.1 hx).2,
      fun hK => ⟨e, (hmem e).2 (J.refl e), hK.symm⟩⟩
  have hcyl := four_mul_curveCount_before band P S fun x y h => hS x y (hrJ h)
  set cv₀ := curves P r r
  set cv := curves P r r'
  -- the curves before and after agree once the sides of the band are joined
  have hpair : joinPair cv₀ (.inr a) (.inr b) = joinPair cv (.inr a) (.inr b) := by
    have up : ∀ (s : Setoid (BandPoint D)) {x y}, joinPair s a b x y →
        joinPair (curves P r s) (.inr a) (.inr b) (.inr x) (.inr y) := fun s x y h =>
      (joinPair_le (s := Setoid.comap Sum.inr (joinPair (curves P r s) (.inr a) (.inr b)))
        (fun x y h => le_joinPair _ _ _ (.rel _ _ h)) (joinPair_rel _ _ _)) h
    apply le_antisymm <;> refine joinPair_le (curves_le
      (fun x y h => le_joinPair _ _ _ (.rel _ _ h)) (fun x y h => up _ ?_)
      fun y hy => le_joinPair _ _ _ (.rel _ _ ⟨y, hy, rfl, rfl⟩)) (joinPair_rel _ _ _)
    · exact le_of_eq (joined_eq band P) (hrJ h)
    · exact le_of_eq (joined_eq band P).symm (le_joinPair _ _ _ h)
  have hSc : ∀ {c : Setoid (BandPoint D ⊕ BandPoint D)}, c ≤ Setoid.comap proj J → ∀ x y, c x y →
      x ∈ Finset.univ.filter (fun ω => proj ω ∈ S) →
      y ∈ Finset.univ.filter (fun ω => proj ω ∈ S) := fun hc x y h hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hS _ _ (hc h) (Finset.mem_filter.1 hx).2⟩
  have ha : ∀ z : BandPoint D, (Sum.inr z : BandPoint D ⊕ BandPoint D) ∈
      Finset.univ.filter (fun ω => proj ω ∈ S) ↔ z ∈ S :=
    fun z => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hab : J a b := joinPair_rel _ _ _
  have hband : (a ∈ S ↔ J e b) ∧ (b ∈ S ↔ J e b) :=
    ⟨(hmem a).trans ⟨fun h => J.trans (J.symm h) hab, fun h => J.trans hab (J.symm h)⟩,
      (hmem b).trans ⟨J.symm, J.symm⟩⟩
  replace hcyl : 4 * ((Finset.univ.filter fun ω : BandPoint D ⊕ BandPoint D => proj ω ∈ S).image
      (Quotient.mk cv₀)).card + 2 * cutCount P S = 8 * (S.image (Quotient.mk r)).card := hcyl
  show 4 * ((Finset.univ.filter fun ω : BandPoint D ⊕ BandPoint D => proj ω ∈ S).image
      (Quotient.mk cv)).card +
    2 * cutCount P S = _
  by_cases hr : r a b
  · have hn : ¬cv (.inr a) (.inr b) := fun h => (curves_band_iff band P).1 h hr
    have hm : IsMerge cv cv₀ (.inr a) (.inr b) :=
      ⟨hn, by rw [← hpair, joinPair_of_rel (show cv₀ (.inr a) (.inr b) from .rel _ _ hr)]⟩
    have hJ : J = r := joinPair_of_rel hr
    have h1 := card_image_of_isMerge hm _ (hSc ((curves_before_le band P).trans fun _ _ h => hrJ h))
    simp only [ha, hband.1] at h1
    have hR : (S.image (Quotient.mk r)).card = 1 := by
      have : ∀ s, s = r → (S.image (Quotient.mk s)).card = (S.image (Quotient.mk r)).card := by
        rintro s rfl
        rfl
      rw [← this J hJ, hSJ, Finset.card_singleton]
    split_ifs at h1 ⊢ with h <;> omega
  · have hn : cv (.inr a) (.inr b) := (curves_band_iff band P).2 hr
    have hn₀ : ¬cv₀ (.inr a) (.inr b) := fun h => hr (curves_before_le band P h)
    have hm : IsMerge cv₀ cv (.inr a) (.inr b) :=
      ⟨hn₀, by rw [hpair, joinPair_of_rel hn]⟩
    have h1 := card_image_of_isMerge hm _ (hSc (curves_le_joined band P))
    simp only [ha, hband.1] at h1
    have h2 := card_image_of_isMerge (⟨hr, rfl⟩ : IsMerge r J a b) S hS
    simp only [hband.1, hSJ, Finset.card_singleton] at h2
    rw [h1, h2] at hcyl
    split_ifs at hcyl ⊢ with h <;> omega

end BandStrands

end Canon.ClarkMorrisonWalker
