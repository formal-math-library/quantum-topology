import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateCylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleRegions

/-!
# The surfaces of a third move are local

With the seams that pair the marks at the corners on local strands and are vertical elsewhere,
each surface between states of the two triangles of a third move has Euler characteristic zero,
that of the cylinder on its first state, so it is one of the allowed surfaces of the move.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.isMinimalSeamSurface`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- The cylinder on a state has Euler characteristic zero. -/
theorem eulerChar_stateCylinder (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D)).eulerChar = 0 := by
  have h : IsCarried (Equiv.refl (Fin D.numCrossings))
      (E := MarkedPoint D.toUnorientedDiagram) (D := D) (D' := D) some some inl :=
    ⟨fun _ => rfl, fun _ => rfl, fun z x => by simp, fun z x => by simp,
      fun P => ⟨P, rfl, fun _ h => Option.some.inj h⟩,
      fun P => ⟨P, rfl, fun _ h => Option.some.inj h⟩⟩
  have hpoint := h.isPointSurface B B (join := samePoint D) fun z z' =>
    ⟨fun ⟨x, hz, hz'⟩ => ⟨x, x, x, hz, hz', rfl, rfl⟩,
      fun ⟨x, P, Q, hz, hz', hP, hQ⟩ => ⟨x, by simp_all, by simp_all⟩⟩
  have h4 := hpoint.four_mul_eulerChar
  rw [Finset.sum_eq_zero fun P _ => ?_] at h4
  · omega
  · rcases P with x | i <;> simp [cylinderWeight]

namespace IsFramedPair

/-- The cylinder on the first state is read by the frame. -/
theorem still (hE : IsFramedEnd D B F π false v base) :
    IsFramedPair D D B B F π.still v base v base (Equiv.refl _) (Equiv.refl _) where
  lower := ⟨hE.isOutgoing_eq, hE.edge_eq, hE.state_eq⟩
  upper := ⟨fun x => (hE.isOutgoing_eq x).trans (by simp [Frame.outgoingAt, Pair.still]),
    hE.edge_eq, hE.state_eq⟩
  corner_iff _ := Iff.rfl
  map_edge _ := rfl
  map_corner _ := rfl
  map_outer _ _ _ := rfl
  isPositive_eq _ _ := rfl
  isDisorientedAt_iff _ _ := Iff.rfl

theorem liftMate_still (hE : IsFramedEnd D B F π false v base) :
    (still hE).liftMate (F.isMarkPairing_vertical π) = crossingMate (Equiv.refl _) B B := by
  funext z
  rcases (still hE).mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · rw [liftMate_liftedMark]
    obtain ⟨⟨_ | _, k, t⟩, hk⟩ := m <;>
      simp [liftedMark, vertical, crossingMate, (hE.isDisorientedAt_iff k).2 hk]
  · rw [liftMate_inl _ _ hm]
    simp [crossingMate, m.1.2]
  · rw [liftMate_inr _ _ hm]
    simp [crossingMate, m.1.2]

variable {i : Fin 7}
  (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
include φ hjoin

/-- The seams given by the frame make a surface of Euler characteristic zero. -/
theorem eulerChar_eq_zero :
    (stateSurface (hP.isSeamPairing_liftMate (F.isMarkPairing_mate i)) join).eulerChar = 0 := by
  obtain ⟨E, hinv, hflip, hclass, hstop⟩ := hP.lower.exists_wayPairing
  have h := hP.four_mul_eulerChar φ (F.isMarkPairing_mate i) hclass hstop false hjoin
  have h₀ := (still hP.lower).four_mul_eulerChar (Equiv.refl _)
    (F.isMarkPairing_vertical (Pair.ofMove i)) hclass hstop true (join := samePoint D)
    fun z z' => by
    simp [joinedPoints, IsJoinedPoint, samePoint]
  rw [F.bracket_eq i hinv hflip] at h
  have hcyl : (stateSurface ((still hP.lower).isSeamPairing_liftMate
      (F.isMarkPairing_vertical (Pair.ofMove i))) (samePoint D)).eulerChar = 0 := by
    simp only [liftMate_still hP.lower]
    exact eulerChar_stateCylinder D B
  omega

omit hjoin in
/-- Nothing on the other side is linked to a slot at a corner exactly if the slot starts a side. -/
theorem forall_not_joinedPoints_left_iff (x : Slot) :
    (∀ q, ¬hP.joinedPoints φ false (inl (inl (cornerSlot F.clockwise v base x))) q) ↔
      ¬IsOut x := by
  refine ⟨fun h hx => h _ ⟨_, isJoinedPoint_of_isOut hx, rfl, rfl⟩, ?_⟩
  rintro hx q ⟨P, hout, hz, -⟩
  exact hout.resolve_left Bool.false_ne_true x hx (inl_injective hz).symm

omit hjoin in
/-- The same for a slot at a corner of the second diagram. -/
theorem forall_not_joinedPoints_right_iff (x : Slot) :
    (∀ p, ¬hP.joinedPoints φ false p (inr (inl (cornerSlot F.clockwise v' base' x)))) ↔
      ¬IsOut x := by
  obtain ⟨y, rfl⟩ : ∃ y, (Pair.ofMove i).across y = x := by
    unfold Pair.across
    split_ifs
    exacts [⟨slide x, slide_slide x⟩, ⟨x, rfl⟩]
  have hout : IsOut ((Pair.ofMove i).across y) ↔ IsOut y := by
    unfold Pair.across
    split_ifs
    exacts [isOut_slide, Iff.rfl]
  rw [hout]
  refine ⟨fun h hy => h _ ⟨_, isJoinedPoint_of_isOut hy, rfl, by simp [hP.map_corner]⟩, ?_⟩
  rintro hy p ⟨P, hP', -, hz⟩
  refine hP'.resolve_left Bool.false_ne_true y hy ?_
  rcases P with z | k
  · rw [Sum.map_inl, ← hP.map_corner] at hz
    exact congrArg inl (G.injective (inl_injective (inr_injective hz).symm))
  · simp at hz

/-- It is an allowed local surface. -/
theorem isMinimalSeamSurface {K : Set (Fin D.numCrossings)} (hK : ∀ c, c ∈ K ↔ ∃ k, v k = c) :
    IsMinimalSeamSurface e K join B B'
      (stateSurface (hP.isSeamPairing_liftMate (F.isMarkPairing_mate i)) join) := by
  have hK' : ∀ c, c ∈ e '' K ↔ ∃ k, v' k = c := fun c => by
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ => (hP.corner_iff c).2 (e.injective h ▸ (hK x).1 hx),
      fun h => ⟨c, (hK c).2 ((hP.corner_iff c).1 h), rfl⟩⟩
  have hKv : ∀ k, v k ∈ K := fun k => (hK _).2 ⟨k, rfl⟩
  have hKv' : ∀ k, v' k ∈ e '' K := fun k => (hK' _).2 ⟨k, rfl⟩
  refine ⟨_, hP.isSeamPairing_liftMate (F.isMarkPairing_mate i),
    hP.isVerticalOn_liftMate (F.isMarkPairing_mate i) hK, fun n hn => ?_, fun z hz => ?_, rfl,
    hP.eulerChar_eq_zero φ hjoin⟩
  · have hne : ∀ k, v' k ≠ n.1.1 := fun k hk => hn ((hK' _).2 ⟨k, hk⟩)
    exact ⟨_, hP.liftMate_inr (F.isMarkPairing_mate i) hne⟩
  rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  rotate_left
  · obtain ⟨k, hk⟩ := (hK _).1 hz
    exact absurd hk (hm k)
  · obtain ⟨k, hk⟩ := (hK' _).1 hz
    exact absurd hk (hm k)
  rw [hP.liftMate_liftedMark, hP.map_markSlot_liftedMark m true,
    hP.map_markSlot_liftedMark ⟨F.mate (Pair.ofMove i) m.1,
      (F.isMarkPairing_mate i m.1 m.2).1⟩ true]
  suffices H : ∀ p q, EqvGen (fun a b => (a, b) ∈ Frame.stepPairs (Pair.ofMove i)) p q →
      ∀ x y, Pair.index x = p → Pair.index y = q →
        EqvGen (LocalStep K (e '' K) join B B') (hP.placeSlot x) (hP.placeSlot y) from
    H _ _ (Frame.eqvGen_of_strand_eq i (F.mate_spec i m.1 m.2).1.2.2.1) _ _ rfl rfl
  intro p q hpq
  induction hpq with
  | rel p q hpq =>
    rintro x y rfl rfl
    rcases List.mem_append.1 hpq with hpq | hpq
    · rcases List.mem_append.1 hpq with hpq | hpq <;> obtain ⟨w, -, hw⟩ := List.mem_map.1 hpq <;>
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw <;> obtain rfl := index_injective h₁ <;>
        obtain rfl := index_injective h₂ <;> obtain ⟨_ | _, s⟩ := w
      · exact .rel _ _ ⟨hKv _, .inl (hP.lower.smoothPartner_eq s).symm⟩
      · exact .rel _ _ ⟨hKv' _, .inl (hP.upper.smoothPartner_eq s).symm⟩
      all_goals
        by_cases hs : IsOut s
        · rw [show side s = s from (by decide : ∀ x : Slot, IsOut x → side x = x) s hs]
          exact .refl _
      · exact .rel _ _ ⟨hKv _, .inr ⟨fun q hq =>
          (hP.forall_not_joinedPoints_left_iff φ s).2 hs q ((hjoin _ _).1 hq),
          (hP.lower.edge_eq s hs).symm⟩⟩
      · exact .rel _ _ ⟨hKv' _, .inr ⟨fun p hp =>
          (hP.forall_not_joinedPoints_right_iff φ s).2 hs p ((hjoin _ _).1 hp),
          (hP.upper.edge_eq s hs).symm⟩⟩
    · obtain ⟨⟨l, s⟩, hs, hw⟩ := List.mem_map.1 hpq
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
      obtain rfl := index_injective h₁
      obtain rfl := index_injective h₂
      simp only [List.mem_filter, mem_allPlaces, true_and, Bool.and_eq_true, Bool.not_eq_true',
        Bool.false_or, decide_eq_true_eq] at hs
      obtain ⟨rfl, hs⟩ := hs
      refine .rel _ _
        ⟨hKv _, (hjoin _ _).2 ⟨inl (cornerSlot F.clockwise v base s), .inr ?_, rfl, ?_⟩⟩
      · exact fun x hx h => hx (cornerSlot_injective (Sum.inl.inj h) ▸ hs)
      · simp [hP.map_corner]
  | refl p => exact fun x y hx hy => index_injective (hx.trans hy.symm) ▸ .refl _
  | symm p q _ ih => exact fun x y hx hy => .symm _ _ (ih y x hy hx)
  | trans p q r _ _ ih ih' =>
    exact fun x y hx hy => .trans _ _ _ (ih x _ hx (placeEquiv.apply_symm_apply q))
      (ih' _ y (placeEquiv.apply_symm_apply q) hy)

end IsFramedPair

end Canon.ClarkMorrisonWalker
