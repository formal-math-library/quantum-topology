import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# The circles that the surfaces of two triangles join

A surface between states of two triangles joins circles of the states as the outer points go
across: its seams add nothing. A formal link given at the corners by a map of slots, or after a
saddle at the corners, joins the same circles when a finite condition on the slots holds.

## Main definitions

* `ClarkMorrisonWalker.circleJoins`: the equivalence that circles and links generate.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.circleJoins_sidePoint`;
* `ClarkMorrisonWalker.IsFramedPair.circleJoins_eq_of_keep`,
  `ClarkMorrisonWalker.IsFramedPair.circleJoins_eq_of_resolved`.
-/

noncomputable section

open scoped Classical

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- The steps along the circles of the two local states. -/
def Pair.circleSteps (π : Pair) : List (Place × Place) :=
  (allPlaces.map fun x => (x, (x.1, partner (π.state x.1) x.2))) ++
    allPlaces.map fun x => (x, (x.1, side x.2))

/-- The steps from a way out to where it goes across. -/
def Pair.acrossSteps (π : Pair) : List (Place × Place) :=
  (allPlaces.filter fun x => !x.1 && decide (IsOut x.2)).map fun x => (x, (true, π.across x.2))

/-- The given steps lead from one place to the other. -/
def reaches (L : List (Place × Place)) (x y : Place) : Bool :=
  (classMatrix 24 (L.map fun p => ((Pair.index p.1).val, (Pair.index p.2).val))).testBit
    (24 * (Pair.index x).val + (Pair.index y).val)

theorem rel_of_eqvGen {L : List (Place × Place)} {x y : Place}
    (h : Relation.EqvGen (fun a b => (a, b) ∈ L.map fun p => (Pair.index p.1, Pair.index p.2))
      (Pair.index x) (Pair.index y))
    (s : Setoid Place) (hs : ∀ p ∈ L, s p.1 p.2) : s x y := by
  have hinv := Function.leftInverse_invFun index_injective
  have hle : Relation.EqvGen.setoid
      (fun a b => (a, b) ∈ L.map fun p => (Pair.index p.1, Pair.index p.2)) ≤
        Setoid.comap (Function.invFun Pair.index) s := Setoid.eqvGen_le fun a b hab => by
    obtain ⟨p, hp, hpab⟩ := List.mem_map.1 hab
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpab
    show s _ _
    rw [hinv, hinv]
    exact hs p hp
  have e : s _ _ := hle h
  rwa [hinv, hinv] at e

theorem rel_of_reaches {L : List (Place × Place)} {x y : Place} (h : reaches L x y = true)
    (s : Setoid Place) (hs : ∀ p ∈ L, s p.1 p.2) : s x y :=
  rel_of_eqvGen (eqvGen_of_testBit (by simpa [reaches, List.map_map, Function.comp_def] using h))
    s hs

theorem Frame.stepPairs_eq (π : Pair) : Frame.stepPairs π =
    (π.circleSteps ++ π.acrossSteps).map fun p => (Pair.index p.1, Pair.index p.2) := by
  simp [Frame.stepPairs, Pair.circleSteps, Pair.acrossSteps, Pair.joinPairs, List.map_map,
    Function.comp_def]

end Canon.UnorientedVirtualTangleDiagram.Triangle

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

theorem markedCircle_edge (B : Finset (Fin D.numCrossings)) (z : Fin D.numCrossings × Fin 4) :
    markedCircle (inl (D.edge z)) B = markedCircle (D := D.toUnorientedDiagram) (inl z) B :=
  ((markedCircle_inl_eq_iff B).2 (.rel _ _ (Or.inl rfl))).symm

theorem markedCircle_smoothPartner (B : Finset (Fin D.numCrossings))
    (z : Fin D.numCrossings × Fin 4) :
    markedCircle (inl (D.smoothPartner B z)) B =
      markedCircle (D := D.toUnorientedDiagram) (inl z) B :=
  ((markedCircle_inl_eq_iff B).2 (.rel _ _ (Or.inr rfl))).symm

/-- A map of points that edges and arcs keep is constant on circles. -/
theorem eq_of_markedCircle_eq {α : Type*} (f : MarkedPoint D.toUnorientedDiagram → α)
    (hedge : ∀ z, f (inl (D.edge z)) = f (inl z))
    (harc : ∀ z, f (inl (D.smoothPartner B z)) = f (inl z))
    {P Q : MarkedPoint D.toUnorientedDiagram} (h : markedCircle P B = markedCircle Q B) :
    f P = f Q := by
  rcases P with x | i <;> rcases Q with y | j
  · refine Setoid.ker_def.1 (Setoid.eqvGen_le (s := Setoid.ker fun z => f (inl z)) ?_
      ((markedCircle_inl_eq_iff B).1 h))
    rintro a b (rfl | rfl)
    exacts [(hedge a).symm, (harc a).symm]
  · exact (nomatch h)
  · exact (nomatch h)
  · exact congrArg (f ∘ inr) (inr_injective h)

/-- Two points of one end on one circle. -/
def SameCircle (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    EndPoint D D' → EndPoint D D' → Prop
  | inl P, inl P' => markedCircle P B = markedCircle P' B
  | inr Q, inr Q' => markedCircle Q B' = markedCircle Q' B'
  | _, _ => False

/-- The equivalence that circles of both ends and links generate. -/
def circleJoins (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) :
    Setoid (EndPoint D D') :=
  EqvGen.setoid fun z z' => SameCircle B B' z z' ∨ ∃ P Q, R P Q ∧ z = inl P ∧ z' = inr Q

variable {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}

theorem circleJoins_of_sameCircle {z z' : EndPoint D D'} (h : SameCircle B B' z z') :
    circleJoins B B' R z z' :=
  .rel _ _ (.inl h)

theorem circleJoins_of_link {P : MarkedPoint D.toUnorientedDiagram}
    {Q : MarkedPoint D'.toUnorientedDiagram} (h : R P Q) :
    circleJoins B B' R (inl P) (inr Q) :=
  .rel _ _ (.inr ⟨P, Q, h, rfl, rfl⟩)

theorem circleJoins_le {s : Setoid (EndPoint D D')}
    (hcircle : ∀ z z', SameCircle B B' z z' → s z z') (hlink : ∀ P Q, R P Q → s (inl P) (inr Q)) :
    circleJoins B B' R ≤ s := by
  refine Setoid.eqvGen_le ?_
  rintro z z' (h | ⟨P, Q, h, rfl, rfl⟩)
  exacts [hcircle z z' h, hlink P Q h]

variable {F : Frame} {π : Pair} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}

theorem IsFramedEnd.markedCircle_iterate {h : Bool} (hE : IsFramedEnd D B F π h v base) (n : ℕ)
    (x : Slot) : markedCircle (inl (cornerSlot F.clockwise v base ((step (π.state h))^[n] x))) B =
      markedCircle (D := D.toUnorientedDiagram) (inl (cornerSlot F.clockwise v base x)) B := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold step
    split_ifs with hx
    · rfl
    · rw [← hE.smoothPartner_eq, markedCircle_smoothPartner, ← hE.edge_eq x hx, markedCircle_edge]

/-- The slots that local steps reach lie on one circle. -/
theorem IsFramedEnd.markedCircle_exit {h : Bool} (hE : IsFramedEnd D B F π h v base) (x : Slot) :
    markedCircle (inl (cornerSlot F.clockwise v base (exit (π.state h) x))) B =
      markedCircle (D := D.toUnorientedDiagram) (inl (cornerSlot F.clockwise v base x)) B :=
  hE.markedCircle_iterate 3 x

/-- A ring of sides and arcs at the corners is a circle of its own. -/
theorem IsFramedEnd.markedCircle_eq_ring_iff {h : Bool} (hE : IsFramedEnd D B F π h v base)
    {S : Fin 3 → Bool} (hS : π.state h = S) {x₀ : Slot} (hx₀ : ¬IsOut (exit S x₀))
    (hclosed : ∀ x, ¬IsOut (exit S x) →
      ¬IsOut x ∧ ¬IsOut (exit S (side x)) ∧ ¬IsOut (exit S (partner S x)))
    (hconn : ∀ x, ¬IsOut (exit S x) →
      ∃ n : Fin 4, x = (step S)^[n.val] x₀ ∨ x = partner S ((step S)^[n.val] x₀))
    (P : MarkedPoint D.toUnorientedDiagram) :
    markedCircle P B = markedCircle (inl (cornerSlot F.clockwise v base x₀)) B ↔
      ∃ x, P = inl (cornerSlot F.clockwise v base x) ∧ ¬IsOut (exit S x) := by
  subst hS
  let ring : MarkedPoint D.toUnorientedDiagram → Prop := fun P =>
    ∃ x, P = inl (cornerSlot F.clockwise v base x) ∧ ¬IsOut (exit (π.state h) x)
  constructor
  · intro hc
    refine Eq.mpr (eq_of_markedCircle_eq ring (fun z => propext ?_) (fun z => propext ?_) hc)
      ⟨x₀, rfl, hx₀⟩
    · suffices ∀ z, ring (inl z) → ring (inl (D.edge z)) from
        ⟨fun h => D.edge_edge z ▸ this _ h, this z⟩
      rintro z ⟨x, e, hx⟩
      obtain rfl := Sum.inl.inj e
      exact ⟨side x, congrArg inl (hE.edge_eq x (hclosed x hx).1), (hclosed x hx).2.1⟩
    · suffices ∀ z, ring (inl z) → ring (inl (D.smoothPartner B z)) from
        ⟨fun h => D.smoothPartner_involutive B z ▸ this _ h, this z⟩
      rintro z ⟨x, e, hx⟩
      obtain rfl := Sum.inl.inj e
      exact ⟨_, congrArg inl (hE.smoothPartner_eq x), (hclosed x hx).2.2⟩
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨n, rfl | rfl⟩ := hconn x hx
    · exact hE.markedCircle_iterate n x₀
    · rw [← hE.smoothPartner_eq, markedCircle_smoothPartner]
      exact hE.markedCircle_iterate n x₀

variable {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- The outer points go across. -/
def outerLink (F : Frame) (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
    (G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (P : MarkedPoint D.toUnorientedDiagram) (Q : MarkedPoint D'.toUnorientedDiagram) : Prop :=
  IsJoinedPoint false F v base P ∧ Q = Sum.map G φ P

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
include hP

/-- The point of a place. -/
abbrev placePoint (x : Place) : EndPoint D D' := Sum.map inl inl (hP.placeSlot x)

theorem sameCircle_of_mem_circleSteps {p : Place × Place} (hp : p ∈ π.circleSteps) :
    SameCircle B B' (hP.placePoint p.1) (hP.placePoint p.2) := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨⟨_ | _, x⟩, -, rfl⟩ := List.mem_map.1 h
  · show markedCircle _ B = markedCircle _ B
    rw [← hP.lower.smoothPartner_eq]
    exact (markedCircle_smoothPartner B _).symm
  · show markedCircle _ B' = markedCircle _ B'
    rw [← hP.upper.smoothPartner_eq]
    exact (markedCircle_smoothPartner B' _).symm
  · show markedCircle _ B = markedCircle _ B
    by_cases hx : IsOut x
    · rw [show side x = x from (by decide : ∀ x, IsOut x → side x = x) x hx]
    · rw [← hP.lower.edge_eq x hx]
      exact (markedCircle_edge B _).symm
  · show markedCircle _ B' = markedCircle _ B'
    by_cases hx : IsOut x
    · rw [show side x = x from (by decide : ∀ x, IsOut x → side x = x) x hx]
    · rw [← hP.upper.edge_eq x hx]
      exact (markedCircle_edge B' _).symm

/-- Places that steps lead between are joined, if the ends of the further steps are. -/
theorem circleJoins_of_reaches {L : List (Place × Place)}
    (hL : ∀ p ∈ L, circleJoins B B' R (hP.placePoint p.1) (hP.placePoint p.2)) {x y : Place}
    (h : reaches (π.circleSteps ++ L) x y = true) :
    circleJoins B B' R (hP.placePoint x) (hP.placePoint y) :=
  rel_of_reaches h (Setoid.comap hP.placePoint (circleJoins B B' R)) fun p hp =>
    (List.mem_append.1 hp).elim
      (fun h => circleJoins_of_sameCircle (hP.sameCircle_of_mem_circleSteps h)) (hL p)

theorem circleJoins_acrossSteps {p : Place × Place} (hp : p ∈ π.acrossSteps) :
    circleJoins B B' (outerLink F v base G φ) (hP.placePoint p.1) (hP.placePoint p.2) := by
  obtain ⟨⟨_ | _, x⟩, hx, rfl⟩ := List.mem_map.1 hp
  · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    refine circleJoins_of_link ⟨isJoinedPoint_of_isOut hx.2.2, ?_⟩
    rw [Sum.map_inl, hP.map_corner]
  · simp at hx

/-- Seams at the corners along local strands join no circles that outer points do not. -/
theorem circleJoins_sidePoint {i : Fin 7} (hi : π = Pair.ofMove i) {μ : Mark → Mark}
    (hμ : F.IsMarkPairing π μ)
    (hstrand : ∀ m, F.IsMark π m →
      π.strand (F.markSide π m true) = π.strand (F.markSide π (μ m) true))
    (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    circleJoins B B' (outerLink F v base G φ) (sidePoint (hP.liftMate hμ x.1, x.2))
      (sidePoint x) := by
  have hflip : ∀ (w : StateMark D B ⊕ StateMark D' B') b,
      circleJoins B B' (outerLink F v base G φ) (sidePoint (w, !b)) (sidePoint (w, b)) := by
    rintro (m | m) b <;> refine circleJoins_of_sameCircle ?_
    · show markedCircle _ B = markedCircle _ B
      rw [← smoothPartner_markSlot]
      exact markedCircle_smoothPartner B _
    · show markedCircle _ B' = markedCircle _ B'
      rw [← smoothPartner_markSlot]
      exact markedCircle_smoothPartner B' _
  have htrue : ∀ w, circleJoins B B' (outerLink F v base G φ)
      (sidePoint (hP.liftMate hμ w, true)) (sidePoint (w, true)) := by
    intro w
    rcases hP.mark_cases w with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
    · rw [hP.liftMate_liftedMark hμ, hP.sidePoint_liftedMark, hP.sidePoint_liftedMark]
      subst hi
      have h := Frame.eqvGen_of_strand_eq i (hstrand m.1 m.2)
      rw [Frame.stepPairs_eq] at h
      exact Setoid.symm' _ (rel_of_eqvGen h (Setoid.comap hP.placePoint
        (circleJoins B B' (outerLink F v base G φ))) fun p hp => (List.mem_append.1 hp).elim
          (fun h => circleJoins_of_sameCircle (hP.sameCircle_of_mem_circleSteps h))
          (hP.circleJoins_acrossSteps φ))
    · rw [hP.liftMate_inl hμ hm]
      refine Setoid.symm' _ (circleJoins_of_link ⟨.inr fun x _ h =>
        hm x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm, ?_⟩)
      refine congrArg inl (Eq.trans ?_ (hP.map_outer _ (markSlot D B m true).2 hm).symm)
      exact Prod.ext rfl (by simp [markSlot, hP.isPositive_eq _ hm])
    · rw [hP.liftMate_inr hμ hm]
      have hm' := hP.forall_ne_symm hm
      let w : StateMark D B := (⟨e.symm m.1.1, (hP.isDisorientedAt_iff _ hm').1
        (by simpa using m.1.2)⟩, m.2)
      refine circleJoins_of_link ⟨.inr fun x _ h =>
        hm' x.1 (congrArg Prod.fst (Sum.inl.inj h)).symm, ?_⟩
      refine congrArg inl (Eq.symm ((hP.map_outer _ _ hm').trans
        (Prod.ext (e.apply_symm_apply _) ?_)))
      have := hP.isPositive_eq _ hm'
      rw [e.apply_symm_apply] at this
      simp [markSlot, this]
  obtain ⟨w, b⟩ := x
  cases b
  · exact Setoid.trans' _ (hflip (hP.liftMate hμ w) true)
      (Setoid.trans' _ (htrue w) (Setoid.symm' _ (hflip w true)))
  · exact htrue w

/-- A link given by a map of the slots at the corners, defined where `keep` holds, joins the
circles that outer points join, if local steps say so of the slots. -/
theorem circleJoins_eq_of_keep (ψ : Slot → Slot) (keep : Slot → Bool)
    {f : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hcorner : ∀ x, f (inl (cornerSlot F.clockwise v base x)) =
      inl (cornerSlot F.clockwise v' base' (ψ x)))
    (houter : ∀ P, (∀ x, P ≠ inl (cornerSlot F.clockwise v base x)) → f P = Sum.map G φ P)
    (hR : ∀ P Q, R P Q ↔
      Q = f P ∧ ∀ x, P = inl (cornerSlot F.clockwise v base x) → keep x = true)
    (hinto : ∀ x, keep x = true →
      reaches (π.circleSteps ++ π.acrossSteps) (false, x) (true, ψ x) = true)
    (hback : ∀ y, IsOut y → reaches (π.circleSteps ++
      (((List.finRange 3).product (List.finRange 4)).filter keep).map
        fun x => ((false, x), (true, ψ x))) (false, y) (true, π.across y) = true) :
    circleJoins B B' R = circleJoins B B' (outerLink F v base G φ) := by
  refine le_antisymm (circleJoins_le (fun _ _ h => circleJoins_of_sameCircle h) fun P Q h => ?_)
    (circleJoins_le (fun _ _ h => circleJoins_of_sameCircle h) fun P Q h => ?_)
  · obtain ⟨rfl, hk⟩ := (hR P Q).1 h
    by_cases hc : ∃ x, P = inl (cornerSlot F.clockwise v base x)
    · obtain ⟨x, rfl⟩ := hc
      rw [hcorner]
      exact hP.circleJoins_of_reaches (fun p hp => hP.circleJoins_acrossSteps φ hp)
        (hinto x (hk x rfl))
    · rw [houter P (not_exists.1 hc)]
      exact circleJoins_of_link ⟨.inr fun x _ e => hc ⟨x, e⟩, rfl⟩
  · obtain ⟨hj, rfl⟩ := h
    by_cases hc : ∃ x, P = inl (cornerSlot F.clockwise v base x)
    · obtain ⟨y, rfl⟩ := hc
      have hy : IsOut y := by
        rcases hj with hj | hj
        · exact absurd hj Bool.false_ne_true
        · exact not_not.1 fun h => hj y h rfl
      rw [Sum.map_inl, hP.map_corner]
      refine hP.circleJoins_of_reaches (fun p hp => ?_) (hback y hy)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      refine circleJoins_of_link ((hR _ _).2 ⟨(hcorner x).symm, fun x' h => ?_⟩)
      rw [← cornerSlot_injective (Sum.inl.inj h)]
      exact (List.mem_filter.1 hx).2
    · exact circleJoins_of_link ((hR _ _).2
        ⟨(houter P (not_exists.1 hc)).symm, fun x e => absurd ⟨x, e⟩ hc⟩)

/-- A link from a map of the slots read in another state of the second diagram, onto the circles
with no slot where `keep` fails, joins the circles that outer points join, if local steps say so
of the slots and of the ways out of their strands in that state. -/
theorem circleJoins_eq_of_resolved {π₀ : Pair} {B₀ : Finset (Fin D'.numCrossings)}
    (h₀ : IsFramedEnd D' B₀ F π₀ true v' base')
    (hagree : ∀ c, (∀ j, v' j ≠ c) → (c ∈ B₀ ↔ c ∈ B')) (ψ : Slot → Slot) (keep : Slot → Bool)
    {f : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hcorner : ∀ x, f (inl (cornerSlot F.clockwise v base x)) =
      inl (cornerSlot F.clockwise v' base' (ψ x)))
    (houter : ∀ P, (∀ x, P ≠ inl (cornerSlot F.clockwise v base x)) → f P = Sum.map G φ P)
    (hR : ∀ P Q, R P Q ↔ markedCircle (f P) B₀ = markedCircle Q B₀ ∧
      ∀ x, Q = inl (cornerSlot F.clockwise v' base' x) → keep x = true)
    (hout : ∀ x, IsOut x → keep x = true)
    (hstep : ∀ x, reaches (π.circleSteps ++ π.acrossSteps) (true, exit π₀.upper x)
      (true, exit π₀.upper (partner π₀.upper x)) = true ∧
      reaches (π.circleSteps ++ π.acrossSteps) (true, exit π₀.upper x)
        (true, exit π₀.upper (side x)) = true)
    (hinto : ∀ x, reaches (π.circleSteps ++ π.acrossSteps) (false, x)
        (true, exit π₀.upper (ψ x)) = true ∧
      (keep x = true →
        reaches (π.circleSteps ++ π.acrossSteps) (true, x) (true, exit π₀.upper x) = true))
    (hback : ∀ y, IsOut y → reaches (π.circleSteps ++
      ((((List.finRange 3).product (List.finRange 4)).product
        ((List.finRange 3).product (List.finRange 4))).filter fun x =>
          keep x.2 && decide (exit π₀.upper (ψ x.1) = exit π₀.upper x.2)).map
        fun x => ((false, x.1), (true, x.2))) (false, y) (true, π.across y) = true) :
    circleJoins B B' R = circleJoins B B' (outerLink F v base G φ) := by
  set s := circleJoins B B' (outerLink F v base G φ)
  let slot' := fun x => cornerSlot F.clockwise v' base' x
  -- the way out of the strand of a point in that state
  let τ : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram := fun Q =>
    if h : ∃ x, Q = inl (slot' x) then inl (slot' (exit π₀.upper h.choose)) else Q
  have hτ : ∀ x, τ (inl (slot' x)) = inl (slot' (exit π₀.upper x)) := fun x => by
    have h : ∃ y, (inl (slot' x) : MarkedPoint D'.toUnorientedDiagram) = inl (slot' y) := ⟨x, rfl⟩
    simp only [τ, dif_pos h]
    rw [← cornerSlot_injective (Sum.inl.inj h.choose_spec)]
  have hτ' : ∀ Q, (∀ x, Q ≠ inl (slot' x)) → τ Q = Q := fun Q h =>
    dif_neg (not_exists.2 h)
  have hlocal : ∀ {x y}, reaches (π.circleSteps ++ π.acrossSteps) x y = true →
      s (hP.placePoint x) (hP.placePoint y) :=
    hP.circleJoins_of_reaches fun p hp => hP.circleJoins_acrossSteps φ hp
  -- ways out are kept, and only sides lead from corners to other slots by edges
  have hedge : ∀ z, s (inr (τ (inl (D'.edge z)))) (inr (τ (inl z))) := by
    intro z
    by_cases hz : ∃ x, z = slot' x ∧ ¬IsOut x
    · obtain ⟨x, rfl, hx⟩ := hz
      rw [h₀.edge_eq x hx, hτ, hτ]
      exact Setoid.symm' _ (hlocal (hstep x).2)
    · have hfix : ∀ w, (∀ x, w = slot' x → IsOut x) → τ (inl w) = inl w := fun w hw => by
        by_cases hc : ∃ x, w = slot' x
        · obtain ⟨x, rfl⟩ := hc
          rw [hτ, exit_of_isOut _ (hw x rfl)]
        · exact hτ' _ fun x e => hc ⟨x, Sum.inl.inj e⟩
      rw [hfix z fun x e => not_not.1 fun hx => hz ⟨x, e, hx⟩, hfix (D'.edge z) fun x e =>
        not_not.1 fun hx => hz ⟨side x, ?_, mt isOut_side.1 hx⟩]
      · exact circleJoins_of_sameCircle (markedCircle_edge B' z)
      · show z = cornerSlot _ _ _ _
        rw [← h₀.edge_eq x hx]
        exact (D'.edge_edge z).symm.trans (congrArg D'.edge e)
  have harc : ∀ z, s (inr (τ (inl (D'.smoothPartner B₀ z)))) (inr (τ (inl z))) := by
    intro z
    by_cases hz : ∃ j, v' j = z.1
    · obtain ⟨x, rfl⟩ := exists_cornerSlot_eq F.clockwise v' base' hz.choose_spec
      rw [h₀.smoothPartner_eq x, hτ, hτ]
      exact Setoid.symm' _ (hlocal (hstep x).1)
    · have hfix : ∀ w : Fin D'.numCrossings × Fin 4, w.1 = z.1 → τ (inl w) = inl w :=
        fun w hw => hτ' _ fun x e => hz ⟨x.1, by
          rw [← hw, Sum.inl.inj e]
          rfl⟩
      rw [hfix _ (show (D'.smoothPartner B₀ z).1 = z.1 from rfl), hfix z rfl]
      have : D'.smoothPartner B₀ z = D'.smoothPartner B' z := by
        simp only [UnorientedDiagram.smoothPartner, hagree z.1 (not_exists.1 hz)]
      rw [this]
      exact circleJoins_of_sameCircle (markedCircle_smoothPartner B' z)
  have hsame : ∀ {Q Q'}, markedCircle Q B₀ = markedCircle Q' B₀ → s (inr (τ Q)) (inr (τ Q')) :=
    fun h => Quotient.exact (eq_of_markedCircle_eq (fun Q => Quotient.mk s (inr (τ Q)))
      (fun z => Quotient.sound (hedge z)) (fun z => Quotient.sound (harc z)) h)
  refine le_antisymm (circleJoins_le (fun _ _ h => circleJoins_of_sameCircle h) fun P Q h => ?_)
    (circleJoins_le (fun _ _ h => circleJoins_of_sameCircle h) fun P Q h => ?_)
  · obtain ⟨hc, hk⟩ := (hR P Q).1 h
    have hleft : s (inl P) (inr (τ (f P))) := by
      by_cases hc : ∃ x, P = inl (cornerSlot F.clockwise v base x)
      · obtain ⟨x, rfl⟩ := hc
        rw [hcorner, hτ]
        exact hlocal (hinto x).1
      · rw [houter P (not_exists.1 hc), hτ' _ fun x e => ?_]
        · exact circleJoins_of_link ⟨.inr fun x _ e => hc ⟨x, e⟩, rfl⟩
        · rcases P with z | i
          · obtain ⟨k, hk'⟩ := (hP.corner_iff z.1).1 ⟨x.1, by
              have := congrArg Prod.fst (Sum.inl.inj e)
              by_cases hz : ∀ j, v j ≠ z.1
              · rw [hP.map_outer z.1 z.2 hz] at this
                exact this.symm
              · push Not at hz
                obtain ⟨j, hj⟩ := hz
                exact absurd ⟨_, congrArg inl
                  (exists_cornerSlot_eq F.clockwise v base hj).choose_spec.symm⟩ hc⟩
            exact hc ⟨_, congrArg inl
              (exists_cornerSlot_eq F.clockwise v base hk').choose_spec.symm⟩
          · exact Sum.inr_ne_inl e
    refine Setoid.trans' _ hleft (Setoid.trans' _ (hsame hc) ?_)
    by_cases hq : ∃ x, Q = inl (slot' x)
    · obtain ⟨x, rfl⟩ := hq
      rw [hτ]
      exact Setoid.symm' _ (hlocal ((hinto x).2 (hk x rfl)))
    · rw [hτ' Q (not_exists.1 hq)]
  · obtain ⟨hj, rfl⟩ := h
    by_cases hc : ∃ x, P = inl (cornerSlot F.clockwise v base x)
    · obtain ⟨y, rfl⟩ := hc
      have hy : IsOut y := by
        rcases hj with hj | hj
        · exact absurd hj Bool.false_ne_true
        · exact not_not.1 fun h => hj y h rfl
      rw [Sum.map_inl, hP.map_corner]
      refine hP.circleJoins_of_reaches (fun p hp => ?_) (hback y hy)
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hb, he⟩ := by simpa using (List.mem_filter.1 hab).2
      refine circleJoins_of_link ((hR _ _).2 ⟨?_, fun x' h => ?_⟩)
      · rw [hcorner, ← h₀.markedCircle_exit (ψ a), ← h₀.markedCircle_exit b]
        exact congrArg (fun z => markedCircle (inl (cornerSlot F.clockwise v' base' z)) B₀) he
      · rw [← cornerSlot_injective (Sum.inl.inj h)]
        exact hb
    · refine circleJoins_of_link ((hR _ _).2 ⟨congrArg (markedCircle · B₀)
        (houter P (not_exists.1 hc)), fun x e => hout x ?_⟩)
      rcases P with z | i
      · exfalso
        by_cases hz : ∀ j, v j ≠ z.1
        · rw [Sum.map_inl, hP.map_outer z.1 z.2 hz] at e
          exact hP.forall_ne_map hz x.1 (congrArg Prod.fst (Sum.inl.inj e)).symm
        · push Not at hz
          obtain ⟨j, hj⟩ := hz
          exact hc ⟨_, congrArg inl
            (exists_cornerSlot_eq F.clockwise v base hj).choose_spec.symm⟩
      · exact (Sum.inr_ne_inl e).elim

end IsFramedPair

end Canon.ClarkMorrisonWalker
