import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCriterion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MarklessValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.EmptyMovie
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CurlStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SlideUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveSeams

/-!
# The values of the maps of steps at the oriented resolutions

At the oriented resolutions there are no marks, so the surfaces of steps there are seamless
regions of genus zero, worth one at the first colours. Hence a relabelling, a birth, a death, a
saddle, a first or second move, and a third move whose isotopy layer is oriented have maps of
value one between the oriented resolutions at the first colours.

## Main results

* `ClarkMorrisonWalker.IsOrientedState.eq`;
* `ClarkMorrisonWalker.homColour_stateHom`;
* `ClarkMorrisonWalker.homColour_eq_one_of_relabel` and the same for each of the other steps;
* `ClarkMorrisonWalker.IsFramedPair.exists_joinedPoints`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan Sum DisorientedSurface
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair Slot IsOut partner side slide)

variable {D D' : LinkDiagram} {B B₁ : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The state resolves every crossing in the oriented way. -/
abbrev IsOrientedState (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) : Prop :=
  ∀ c, ¬IsDisorientedAt D B c

/-- At an oriented state the negative crossings have the `1`-smoothing. -/
theorem IsOrientedState.mem_iff (hB : IsOrientedState D B) (c : Fin D.numCrossings) :
    c ∈ B ↔ D.isPositive c = false := by
  have := hB c
  cases hp : D.isPositive c <;> simp_all [IsDisorientedAt]

/-- There is one oriented state. -/
theorem IsOrientedState.eq (hB : IsOrientedState D B) (hB₁ : IsOrientedState D B₁) : B = B₁ :=
  Finset.ext fun c => (hB.mem_iff c).trans (hB₁.mem_iff c).symm

/-- The oriented resolution of the formal bracket is the oriented state. -/
theorem isOrientedState_orientedState (D : LinkDiagram) :
    IsOrientedState D (VirtualTangleDiagram.ofLinkDiagram D).orientedState := fun c h => by
  replace h : decide (c ∈ Finset.univ.filter fun c : Fin D.numCrossings => D.isPositive c = false) =
      D.isPositive c := h
  cases hp : D.isPositive c <;> simp [hp] at h

/-- An oriented state has no marks. -/
theorem IsOrientedState.isEmpty_mark (hB : IsOrientedState D B) :
    IsEmpty (disorientedSmoothing D B).Mark :=
  ⟨fun m => hB _ m.1.2⟩

/-- A copy of the oriented state along crossings of the same signs is oriented. -/
theorem IsOrientedState.image (hB : IsOrientedState D B)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (he : ∀ c, D'.isPositive (e c) = D.isPositive c) : IsOrientedState D' (B.image e) := by
  intro c
  obtain ⟨c, rfl⟩ := e.surjective c
  simpa [IsDisorientedAt, he] using hB c

/-- Between markless ends the surface of a state with any joined points is worth one at the first
colours. -/
theorem homColour_stateHom [IsEmpty (disorientedSmoothing D B).Mark]
    [IsEmpty (disorientedSmoothing D' B').Mark]
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) :
    homColour (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) (fun _ => false) (fun _ => false)
      (stateHom GaussianInt gaussianUnitI h join) = 1 :=
  localColour_stateSurface h join

/-- Between markless ends such a surface is worth zero at the first colours before and others
after, if on every circle after lies a point joined to one before. -/
theorem seamedColour_stateSurface_eq_zero [IsEmpty (disorientedSmoothing D B).Mark]
    [IsEmpty (disorientedSmoothing D' B').Mark]
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ s, ∃ p q, join (inl p) (inr q) ∧ LiesOn D' B' q (inl s))
    {y : (disorientedSmoothing D' B').Circle → Bool} (hy : y ≠ fun _ => false) :
    (stateSurface h join).seamedColour (fun _ => false) y = 0 := by
  classical
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hy
  obtain ⟨p, q, hpq, hq⟩ := hjoin s
  obtain ⟨a, ha⟩ := exists_liesOn B p
  rcases a with a | a
  swap
  · exact isEmptyElim (α := (disorientedSmoothing D B).Mark) a.1
  unfold stateSurface ofLinks
  rw [seamedColour_ofPieces]
  refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero
    (Finset.mem_image.2 ⟨inl a, Finset.mem_univ _, rfl⟩)
    (pieceColour_eq_zero 0 (a := inl a) (a' := inr (inl s)) rfl ?_ (Ne.symm hs)))
  have hstep : Relation.EqvGen (fun u v => IntervalStep h.seamOf u v ∨ ∃ p q a b,
      join p q ∧ EndLiesOn B B' p a ∧ EndLiesOn B B' q b ∧ endAtom B B' h.seamOf a = u ∧
        endAtom B B' h.seamOf b = v) (inl a) (inr (inl s)) :=
    .rel _ _ (.inr ⟨_, _, inl (inl a), inr (inl s), hpq, ha, hq, rfl, rfl⟩)
  ext b
  simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hb => .trans _ _ _ hstep hb, fun hb => .trans _ _ _ (.symm _ _ hstep) hb⟩

/-- A map whose entry between the oriented states is such a surface is worth one there. -/
theorem homColour_eq_one_of_mapEntry {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI D'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {a : StateLayer D 0} {a' : StateLayer D' 0} [IsEmpty (disorientedSmoothing D a.1).Mark]
    [IsEmpty (disorientedSmoothing D' a'.1).Mark]
    {mate : StateMark D a.1 ⊕ StateMark D' a'.1 → StateMark D a.1 ⊕ StateMark D' a'.1}
    {hm : IsSeamPairing (S := disorientedSmoothing D a.1) (T := disorientedSmoothing D' a'.1) mate}
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hx : mapEntry φ a.1 a'.1 = stateHom GaussianInt gaussianUnitI hm join) :
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 :=
  (congrArg _ ((EmptyMovie.mapEntry_eq a.2 a'.2).symm.trans hx)).trans (homColour_stateHom hm join)

/-- In the layer of the isotopy an oriented triangle slides to an oriented one, and there one
step along an arc, or a side and an arc, leads to a way out. -/
theorem oriented_triangle : ∀ (F : Frame) (i : Fin 7), (Pair.ofMove i).lower 2 = true →
    (∀ k, ¬F.IsDisoriented (Pair.ofMove i) false k) →
      (∀ k, ¬F.IsDisoriented (Pair.ofMove i) true k) ∧ (Pair.ofMove i).slid = true ∧
        ∀ x : Slot, IsOut x ∨ IsOut (partner (Pair.ofMove i).upper x) ∨
          IsOut (partner (Pair.ofMove i).upper (side x)) := by
  decide +kernel

namespace IsFramedPair

variable {F : Frame} {i : Fin 7} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
  (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' e G)
  (h₂ : (Pair.ofMove i).lower 2 = true) (hB : IsOrientedState D B)
include hP h₂ hB

/-- An oriented state of the layer of the isotopy slides to an oriented state. -/
theorem isOrientedState_upper : IsOrientedState D' B' := by
  intro c hc
  obtain ⟨d, rfl⟩ := e.surjective c
  by_cases hd : ∃ k, v k = d
  · obtain ⟨k, hk⟩ := (hP.corner_iff d).2 hd
    exact (oriented_triangle F i h₂ fun j hj => hB _ ((hP.lower.isDisorientedAt_iff j).2 hj)).1 k
      ((hP.upper.isDisorientedAt_iff k).1 (hk ▸ hc))
  · exact hB d ((hP.isDisorientedAt_iff d fun k hk => hd ⟨k, hk⟩).1 hc)

/-- On every circle after the slide lies the image of a point that is not on a side. -/
theorem exists_joinedPoints (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (s : (disorientedSmoothing D' B').Circle) :
    ∃ p q, hP.joinedPoints φ false (inl p) (inr q) ∧ LiesOn D' B' q (inl s) := by
  obtain ⟨-, hslid, hnear⟩ :=
    oriented_triangle F i h₂ fun j hj => hB _ ((hP.lower.isDisorientedAt_iff j).2 hj)
  rcases s with ⟨S, hS⟩ | m
  swap
  · exact ⟨inr (φ.symm m), inr (φ (φ.symm m)),
      ⟨_, .inr fun x _ => by simp, rfl, rfl⟩, congrArg inr (φ.apply_symm_apply m)⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
  suffices ∃ z, IsJoinedPoint false F v base (inl z) ∧
      Relation.EqvGen (StrandStep D' B') x (G z) by
    obtain ⟨z, hz, hxz⟩ := this
    exact ⟨inl z, inl (G z), ⟨_, hz, rfl, rfl⟩, G z, mem_closure_of_strandStep hxz, rfl⟩
  by_cases hc : ∃ k, v' k = x.1
  · obtain ⟨k, hk⟩ := hc
    obtain ⟨w, rfl⟩ := exists_cornerSlot_eq F.clockwise v' base' hk
    suffices ∃ y, IsOut y ∧ Relation.EqvGen (StrandStep D' B')
        (cornerSlot F.clockwise v' base' w) (cornerSlot F.clockwise v' base' y) by
      obtain ⟨y, hy, hwy⟩ := this
      obtain ⟨y₀, hy₀, hyy⟩ := (by decide : ∀ x : Slot, IsOut x → ∃ y, IsOut y ∧ slide y = x) y hy
      refine ⟨cornerSlot F.clockwise v base y₀, .inr fun u hu he => hu
        (cornerSlot_injective (Sum.inl.inj he) ▸ hy₀), ?_⟩
      rwa [hP.map_corner, Pair.across, if_pos hslid, hyy]
    have harc : ∀ u, Relation.EqvGen (StrandStep D' B') (cornerSlot F.clockwise v' base' u)
        (cornerSlot F.clockwise v' base' (partner (Pair.ofMove i).upper u)) := fun u =>
      .rel _ _ (.inr ((if_neg (hP.isOrientedState_upper h₂ hB _)).trans
        (hP.upper.smoothPartner_eq u)))
    by_cases hw : IsOut w
    · exact ⟨w, hw, .refl _⟩
    rcases (hnear w).resolve_left hw with h' | h'
    · exact ⟨_, h', harc w⟩
    · exact ⟨_, h', .trans _ _ _ (.rel _ _ (.inl (hP.upper.edge_eq w hw))) (harc _)⟩
  · obtain ⟨z, rfl⟩ := G.surjective x
    refine ⟨z, .inr fun u hu he => hc ⟨((Pair.ofMove i).across u).1, ?_⟩, .refl _⟩
    rw [Sum.inl.inj he, hP.map_corner]
    rfl

end IsFramedPair

variable {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}

/-- A relabelling is worth one at the oriented states. -/
theorem homColour_eq_one_of_relabel {M : D.Relabelling D'}
    (hφ : (MovieStep.relabel M).IsDisorientedStepMap φ) {a : StateLayer D 0} {a' : StateLayer D' 0}
    (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  refine homColour_eq_one_of_mapEntry (hm := isSeamPairing_crossingMate M.crossing a.1 a'.1)
    (join := alongMap M.point) ((hφ a.1 a'.1).trans ?_)
  have hsign : MovieStep.relabelSign M.crossing a.1 = 1 := by
    have : Finset.univ.filter (IsDisorientedAt D a.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c _ => ha c
    rw [MovieStep.relabelSign, this]
    simp [inversionsOn]
  rw [MovieStep.disorientedRelabelEntry, if_pos (ha'.eq (ha.image _ M.isPositive_eq)), hsign,
    Int.cast_one, one_smul]

/-- The map of a step that keeps the crossings is worth one at the oriented states. -/
theorem homColour_eq_one_of_sameState (hn : D.numCrossings = D'.numCrossings)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hφ : ∀ B B', mapEntry φ B B' =
      MovieStep.sameStateEntry GaussianInt gaussianUnitI hn join B B')
    (hsign : ∀ c, D'.isPositive (finCongr hn c) = D.isPositive c)
    {a : StateLayer D 0} {a' : StateLayer D' 0} (ha : IsOrientedState D a.1)
    (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  exact homColour_eq_one_of_mapEntry (hm := isSeamPairing_crossingMate (finCongr hn) a.1 a'.1)
    ((hφ a.1 a'.1).trans (if_pos (ha'.eq (ha.image _ hsign))))

/-- A first move is worth one at the oriented states. -/
theorem homColour_eq_one_of_one {M : ReidemeisterOneData D D'}
    (hφ : (ReidemeisterMove.one M).IsDisorientedMoveMap φ) {a : StateLayer D 0}
    {a' : StateLayer D' 0} (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  have hx := hφ.2 a.1 a'.1
  rw [IsKinkEntry, if_pos] at hx
  · obtain ⟨mate, hm, -, hx⟩ := hx
    exact homColour_eq_one_of_mapEntry hx
  · refine ha'.eq fun c => ?_
    have hold : ∀ d, D'.isPositive (M.old d) = D.isPositive d := fun d => (M.isPositive_eq d).symm
    have hmem : ∀ d, M.old d ∈ a.1.image M.old ↔ d ∈ a.1 := fun d =>
      (KinkPoints.old_injective M).mem_finset_image
    have hnot : M.crossing ∉ a.1.image M.old := by
      simp [fun d => KinkPoints.old_ne M d]
    by_cases hc : c = M.crossing
    · subst hc
      cases hp : D'.isPositive M.crossing <;> simp [IsDisorientedAt, hp, hnot]
    · obtain ⟨d, rfl⟩ := KinkPoints.exists_old_eq M hc
      have hd := ha d
      simp only [IsDisorientedAt, hold] at hd ⊢
      split <;> simpa [hmem, hc] using hd

/-- A second move is worth one at the oriented states. -/
theorem homColour_eq_one_of_two {M : ReidemeisterTwoData D D'}
    (hφ : (ReidemeisterMove.two M).IsDisorientedMoveMap φ) {a : StateLayer D 0}
    {a' : StateLayer D' 0} (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  have hx := hφ.2 a.1 a'.1
  have hab : D'.isPositive M.crossingB = !D'.isPositive M.crossingA :=
    LinkDiagram.isPositive_of_isBigon M.isBigon
  rw [IsBigonEntry, if_pos] at hx
  · obtain ⟨u, -, mate, hm, -, -, hu, hx⟩ := hx
    rw [hu (ha' _), one_smul] at hx
    exact homColour_eq_one_of_mapEntry hx
  · have hold : ∀ d, D'.isPositive (M.old d) = D.isPositive d := fun d => (M.isPositive_eq d).symm
    have hstate : ∀ x, (x = M.crossingA ∨ x = M.crossingB) → D'.isPositive x = false →
        IsOrientedState D' (insert x (a.1.image M.old)) := by
      intro x hx hp c
      by_cases hA : c = M.crossingA
      · subst hA
        rcases hx with rfl | rfl
        · simp [IsDisorientedAt, hp]
        · have : D'.isPositive M.crossingA = true := by simpa [hp] using hab.symm
          simp [IsDisorientedAt, this, M.crossingA_ne_crossingB, M.old_ne_crossingA]
      · by_cases hB : c = M.crossingB
        · subst hB
          rcases hx with rfl | rfl
          · have : D'.isPositive M.crossingB = true := by simpa [hp] using hab
            simp [IsDisorientedAt, this, M.crossingA_ne_crossingB.symm, M.old_ne_crossingB]
          · simp [IsDisorientedAt, hp]
        · obtain ⟨d, rfl⟩ := M.exists_old_of_ne hA hB
          have hd := ha d
          have hxd : M.old d ≠ x := by
            rcases hx with rfl | rfl
            exacts [hA, hB]
          simpa [IsDisorientedAt, hold, hxd, M.old_injective.mem_finset_image] using hd
    cases hp : D'.isPositive M.crossingA
    · exact .inr (ha'.eq (hstate _ (.inl rfl) hp))
    · exact .inl (ha'.eq (hstate _ (.inr rfl) (by rw [hab, hp]; rfl)))

/-- The oriented state is the normal state of an oriented isotopy layer. -/
theorem Triangle.isNormalState_of_isOrientedState {T : Triangle D D'}
    (hc : D.isPositive T.c = !T.isotopyAt) (hB : IsOrientedState D B) : T.IsNormalState B := by
  refine ⟨?_, ?_⟩
  · have hd := hB T.c
    simp only [IsDisorientedAt, hc] at hd
    show decide (T.c ∈ B) = T.isotopyAt
    cases hi : T.isotopyAt <;> simp_all
  · rw [if_neg (by rw [hc]; cases T.isotopyAt <;> decide)]
    exact ⟨hB _, hB _⟩

namespace Triangle

variable {T : Triangle D D'}

/-- An inclusion from a state of the isotopy layer is one at that state alone. -/
theorem retractEntry_eq (hB : T.InIsotopyLayer B) {A : Finset (Fin D.numCrossings)}
    {c : GaussianInt}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D A)}
    (hf : T.IsRetractEntry GaussianInt B A c f) : A = B := by
  unfold IsRetractEntry at hf
  by_contra hne
  rw [if_neg hne, if_neg fun h' => ?_] at hf
  · exact hf
  · exact absurd (hB.symm.trans h'.1.1) (by cases T.isotopyAt <;> decide)

/-- A component from a state of the isotopy layer goes to its image alone. -/
theorem slideEntry_eq (hB : T.InIsotopyLayer B) {A : Finset (Fin D'.numCrossings)} {c : GaussianInt}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' A)}
    (hf : T.IsSlideEntry GaussianInt B A c f) : A = B.image T.position := by
  unfold IsSlideEntry at hf
  by_contra hne
  rw [if_neg fun h' => hne h'.2, if_neg fun h' => ?_] at hf
  · exact hf
  · exact absurd (hB.symm.trans h'.1.1) (by cases T.isotopyAt <;> decide)

/-- The only slide entry at a normal state of an oriented isotopy layer. -/
theorem slideEntry_normal (hc : D.isPositive T.c = !T.isotopyAt) (hB : IsOrientedState D B)
    {c : GaussianInt} {f : DisorientedSurface (disorientedSmoothing D B)
      (disorientedSmoothing D' (B.image T.position))} :
    T.IsSlideEntry GaussianInt B (B.image T.position) c f ↔
      c = 1 ∧ f = stateSurface (T.isSeamPairing_normalMate B (B.image T.position))
          T.slideOuter := by
  have hn := isNormalState_of_isOrientedState hc hB
  have hne : D.isPositive T.c ≠ T.isotopyAt := by rw [hc]; cases T.isotopyAt <;> decide
  simp [IsSlideEntry, normalSurface, hn.1, hn, hne]

variable (hc : D.isPositive T.c = !T.isotopyAt) {a : StateLayer D 0} {a' : StateLayer D' 0}
  (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1)
  (himage : IsOrientedState D' (a.1.image T.position))
include hc ha ha' himage

/-- Carrying inclusions gives value one at the oriented states of an oriented isotopy layer. -/
theorem homColour_eq_one_of_carriesInclusions
    {M : ReidemeisterThreeData D D'} (hT : T = ofThree M)
    (hφ : Triangle.CarriesInclusions GaussianInt gaussianUnitI M φ) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  classical
  subst hT
  obtain ⟨A', hA'⟩ := a'
  obtain rfl : A' = a.1.image (ofThree M).position := IsOrientedState.eq ha' himage
  have := ha.isEmpty_mark
  have := himage.isEmpty_mark
  obtain ⟨g, g', hg, hg', -, hcar⟩ := hφ
  set T := ofThree M
  have hB := isNormalState_of_isOrientedState hc ha
  have hS : T.InSummand a.1 := .inl hB.1
  have hsum := hcar a.1 (a.1.image T.position) hS
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _) fun A _ hA => ?_] at hsum
  swap
  · rcases hg a.1 A hS with ⟨c, f, hf, -⟩ | ⟨-, hx⟩
    · exact absurd (retractEntry_eq hB.1 hf) hA
    · exact (congrArg (· ≫ _) hx).trans Limits.zero_comp
  have hgid : g a.1 a.1 = stateHom GaussianInt gaussianUnitI
      (isSeamPairing_crossingMate (Equiv.refl _) a.1 a.1) (samePoint D) := by
    rcases hg a.1 a.1 hS with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
    · simp only [IsRetractEntry, if_true] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact hx.trans (one_smul _ _)
    · exact absurd (by unfold IsRetractEntry; rw [if_pos rfl]; exact ⟨rfl, rfl⟩)
          (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) a.1 a.1) (samePoint D)))
  have hnormal : g' a.1 (a.1.image T.position) = stateHom GaussianInt gaussianUnitI
      (T.isSeamPairing_normalMate a.1 (a.1.image T.position)) T.slideOuter := by
    rcases hg' a.1 _ hS with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
    · obtain ⟨rfl, rfl⟩ := (slideEntry_normal hc ha).1 hf
      exact hx.trans (one_smul _ _)
    · exact absurd ((slideEntry_normal hc ha).2 ⟨rfl, rfl⟩) (hno 1 _)
  have key := congrArg (homColour (fun _ => false) (fun _ => false)) hsum
  rw [homColour_comp, hnormal, homColour_stateHom, hgid] at key
  refine (congrArg _ (EmptyMovie.mapEntry_eq a.2 hA').symm).trans (Eq.trans ?_ key)
  refine Eq.symm ((Finset.sum_eq_single (fun _ => false) (fun y _ hy => mul_eq_zero_of_left
    ((localColour_ofSurface _ _ _).trans
      (seamedColour_stateSurface_eq_zero _ (fun s => ?_) hy)) _)
    fun hn => absurd (Finset.mem_univ _) hn).trans
      ((congrArg (· * _) (homColour_stateHom _ _)).trans (one_mul _)))
  obtain ⟨p, hp⟩ := exists_point (inl s)
  exact ⟨p, p, ⟨p, rfl, rfl⟩, hp⟩

/-- Carrying projections gives value one at the oriented states of an oriented isotopy layer, if
every circle after the slide meets the image of a point that is not on a side. -/
theorem homColour_eq_one_of_carriesProjections
    (hcov : ∀ s, ∃ p q, T.slideOuter (inl p) (inr q) ∧
      LiesOn D' (a.1.image T.position) q (inl s))
    {M : ReidemeisterThreeData D.mirror D'.mirror} (hT : T = ofMirrorThree M)
    (hφ : Triangle.CarriesProjections GaussianInt gaussianUnitI M φ) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  classical
  subst hT
  obtain ⟨A', hA'⟩ := a'
  obtain rfl : A' = a.1.image (ofMirrorThree M).position := IsOrientedState.eq ha' himage
  have := ha.isEmpty_mark
  have := himage.isEmpty_mark
  obtain ⟨g, g', hg, hg', -, -, hcar⟩ := hφ
  set T := ofMirrorThree M
  have hB := isNormalState_of_isOrientedState hc ha
  have hS : T.InSummand a.1 := .inl hB.1
  have hsum := hcar a.1 a.1 hS
  rw [Finset.sum_eq_single_of_mem (a.1.image T.position) (Finset.mem_univ _) fun A _ hA => ?_]
    at hsum
  swap
  · rcases hg' A a.1 hS with ⟨c, f, hf, -⟩ | ⟨-, hx⟩
    · exact absurd (slideEntry_eq hB.1 hf) hA
    · exact (congrArg (_ ≫ ·) hx).trans Limits.comp_zero
  have hone : homColour (fun _ => false) (fun _ => false) (g a.1 a.1) = 1 := by
    rcases hg a.1 a.1 hS with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
    · simp only [IsRetractEntry, if_true] at hf
      obtain ⟨rfl, rfl⟩ := hf
      rw [hx, one_smul]
      refine (localColour_ofSurface _ _ _).trans ((seamedColour_reverse _ _ _).trans ?_)
      exact (localColour_ofSurface _ _ _).symm.trans (homColour_stateHom
        (isSeamPairing_crossingMate (Equiv.refl _) a.1 a.1) (samePoint D))
    · exact absurd (by unfold IsRetractEntry; rw [if_pos rfl]; exact ⟨rfl, rfl⟩)
          (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) a.1 a.1) (samePoint D)))
  rcases hg' _ a.1 hS with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
  swap
  · exact absurd ((slideEntry_normal hc ha).2 ⟨rfl, rfl⟩) (hno 1 _)
  obtain ⟨rfl, rfl⟩ := (slideEntry_normal hc ha).1 hf
  have key := congrArg (homColour (fun _ => false) (fun _ => false)) hsum
  rw [homColour_comp, hone, hx, one_smul] at key
  refine (congrArg _ (EmptyMovie.mapEntry_eq a.2 hA').symm).trans (Eq.trans ?_ key)
  refine Eq.symm ((Finset.sum_eq_single (fun _ => false) (fun y _ hy => mul_eq_zero_of_right _
    ((localColour_ofSurface _ _ _).trans ((seamedColour_reverse _ _ _).trans
      (seamedColour_stateSurface_eq_zero _ hcov hy))))
    fun hn => absurd (Finset.mem_univ _) hn).trans
      ((congrArg (_ * ·) ((localColour_ofSurface _ _ _).trans ((seamedColour_reverse _ _ _).trans
        ((localColour_ofSurface _ _ _).symm.trans (homColour_stateHom _ _))))).trans (mul_one _)))

end Triangle

/-- A third move of the first configuration is worth one at the oriented states, if the layer of
the isotopy is oriented. -/
theorem homColour_eq_one_of_three {M : ReidemeisterThreeData D D'}
    (hc : D.isPositive M.crossingC = false)
    (hφ : Triangle.CarriesInclusions GaussianInt gaussianUnitI M φ) {a : StateLayer D 0}
    {a' : StateLayer D' 0} (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have hmem : M.crossingC ∈ a.1 := (ha.mem_iff _).2 hc
  obtain ⟨i, hP⟩ := M.exists_isFramedPair_of_inIsotopyLayer (B := a.1) (decide_eq_true hmem)
  have h₂ : (Pair.ofMove i).lower 2 = true := (hP.lower.state_eq 2).2
    (iff_of_true hmem M.triangleBase_parity.2.2)
  exact Triangle.homColour_eq_one_of_carriesInclusions (T := Triangle.ofThree M) hc ha ha'
    (hP.isOrientedState_upper h₂ ha) rfl hφ

/-- A third move of the second configuration is worth one at the oriented states, if the layer of
the isotopy is oriented. -/
theorem homColour_eq_one_of_mirrorThree {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hc : D.isPositive M.crossingC = true)
    (hφ : Triangle.CarriesProjections GaussianInt gaussianUnitI M φ) {a : StateLayer D 0}
    {a' : StateLayer D' 0} (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  have hmem : M.crossingC ∉ a.1 := fun h => by simp [(ha.mem_iff _).1 h] at hc
  obtain ⟨i, hP⟩ := M.exists_isFramedPair_mirror_of_inIsotopyLayer (B := a.1)
    (decide_eq_false hmem)
  have h₂ : (Pair.ofMove i).lower 2 = true := (hP.lower.state_eq 2).2
    (iff_of_false hmem (by rw [M.mirrorBase_parity.2.2]; decide))
  exact Triangle.homColour_eq_one_of_carriesProjections (T := Triangle.ofMirrorThree M) hc ha ha'
    (hP.isOrientedState_upper h₂ ha)
    (fun s => by
      obtain ⟨p, q, hpq, hq⟩ := hP.exists_joinedPoints h₂ ha (finCongr M.numFreeCircles_eq) s
      exact ⟨p, q, (M.mirror_slideOuter_iff hP _ _).2 hpq, hq⟩) rfl hφ

end Canon.ClarkMorrisonWalker

end
