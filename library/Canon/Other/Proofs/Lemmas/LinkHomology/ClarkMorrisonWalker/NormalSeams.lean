import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SlideEdges

/-!
# The seams of the normalised component are those of the frame

At a normal state of a third move the seams prescribed for the normalised component, caps at a
cyclic triangle and else along the prescribed positions, are the seams that jump the triangle on
local strands. So the normalised surface is local, of Euler characteristic zero.

## Main results

* `Canon.ClarkMorrisonWalker.exists_normalMate_three`, `exists_normalMate_mirrorThree`;
* `Canon.ClarkMorrisonWalker.eulerChar_normal_three`, `eulerChar_normal_mirrorThree`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

open Equiv

/-- The corner of the slid triangle to which the seam from a corner leads at a normal state that is
disoriented at the third corner if `disor`; the first corner on the sliding strand is `a`. -/
def slideIndex (disor : Bool) (a : Fin 3) : Perm (Fin 3) :=
  (if disor then (swap a 2).trans (swap 0 1) else Equiv.refl _).trans (swap 0 1)

namespace Frame

variable (F : Frame) (π : Pair) (a : Fin 3)

/-- The prescribed seams of the normalised component, as a map of local marks. -/
def normalSeam : Mark → Mark
  | (h, k, t) =>
    if F.IsDisoriented π false 2 ∧ ¬F.IsDisoriented π false a then
      if F.IsDisoriented π h (swap (swap 0 1 a) 2 k) then (h, swap (swap 0 1 a) 2 k, !t)
      else (h, k, !t)
    else
      let d := decide (F.IsDisoriented π false 2)
      let k' := if h then (slideIndex d a).symm k else slideIndex d a k
      if F.IsDisoriented π (!h) k' then (!h, k', t) else (h, k, !t)

/-- The pair is that of a normal state. -/
def IsNormalAt : Prop :=
  if F.IsDisoriented π false 2 then
    π.lower = corners true (decide (a = 1), decide (a = 1)) ∧ π.upper = π.lower
  else ¬F.IsDisoriented π false 0 ∧ ¬F.IsDisoriented π false 1

instance : Decidable (F.IsNormalAt π a) := by unfold IsNormalAt; infer_instance

set_option synthInstance.maxSize 1024 in
-- the nested quantifiers over frames, pairs and marks make a large instance
/-- At a normal state the seams on local strands are the prescribed ones. -/
theorem mate_eq_normalSeam : ∀ (F : Frame) (i : Fin 7) (a : Fin 3) (m : Mark), a ≠ 2 →
    (Pair.ofMove i).slid = true → (Pair.ofMove i).lower 2 = true →
    F.IsNormalAt (Pair.ofMove i) a → F.IsMark (Pair.ofMove i) m →
      F.mate (Pair.ofMove i) m = F.normalSeam (Pair.ofMove i) a m := by
  decide +kernel

end Frame

end Canon.UnorientedVirtualTangleDiagram.Triangle

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Sum

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The key of the lift of a local mark. -/
theorem IsFramedPair.markKey_liftedMark {F : Frame} {π : Pair} {v : Fin 3 ↪ Fin D.numCrossings}
    {base : Fin 3 → Fin 4} {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
    (hP : IsFramedPair D D' B B' F π v base v' base' e G) (m : {m : Mark // F.IsMark π m}) :
    markKey (hP.liftedMark m) =
      (if m.1.1 then inr (v' m.1.2.1) else inl (v m.1.2.1), m.1.2.2) := by
  obtain ⟨⟨_ | _, k, t⟩, hm⟩ := m <;> rfl

open scoped Classical in
/-- The key of the prescribed seam at a mark. -/
theorem markKey_cyclicMate (T : ClarkMorrisonWalker.Triangle D D')
    (o : StateMark D B ⊕ StateMark D' B')
    (hcorner : Sum.elim (fun c => c = T.a ∨ c = T.b ∨ c = T.c)
      (fun c => c = T.position T.a ∨ c = T.position T.b ∨ c = T.position T.c) (markKey o).1) :
    markKey (T.cyclicMate B B' o) = Sum.elim
      (fun c => if IsDisorientedAt D B (Equiv.swap T.b T.c c) then
        (inl (Equiv.swap T.b T.c c), !(markKey o).2) else (inl c, !(markKey o).2))
      (fun c => if IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) c) then
        (inr (Equiv.swap (T.position T.a) (T.position T.c) c), !(markKey o).2)
        else (inr c, !(markKey o).2)) (markKey o).1 := by
  rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
    simp only [markKey, Sum.elim_inl, Sum.elim_inr] at hcorner ⊢
  · simp only [ClarkMorrisonWalker.Triangle.cyclicMate, Sum.elim_inl, if_pos hcorner]
    by_cases h : IsDisorientedAt D B (Equiv.swap T.b T.c c) <;> simp [h]
  · simp only [ClarkMorrisonWalker.Triangle.cyclicMate, Sum.elim_inr, if_pos hcorner]
    by_cases h : IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) c) <;>
      simp [h]

/-- The prescribed seams are those of the frame, where the pair is that of a normal state. -/
theorem IsFramedPair.normalMate_eq_liftMate {F : Frame} {i : Fin 7}
    {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4} {v' : Fin 3 ↪ Fin D'.numCrossings}
    {base' : Fin 3 → Fin 4} {T : ClarkMorrisonWalker.Triangle D D'}
    {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
    (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' T.position G)
    {a : Fin 3} (ha : a ≠ 2) (hva : v a = T.a) (hvb : v (Equiv.swap 0 1 a) = T.b)
    (hvc : v 2 = T.c) (hv' : ∀ k, v' k = T.position (v (Equiv.swap 0 1 k)))
    (hslid : (Pair.ofMove i).slid = true) (hlayer : (Pair.ofMove i).lower 2 = true)
    (hdisor : D.isPositive T.c = T.isotopyAt ↔ F.IsDisoriented (Pair.ofMove i) false 2)
    (hcyc : T.IsCyclic ↔ F.IsDisoriented (Pair.ofMove i) false 2 ∧
      ¬F.IsDisoriented (Pair.ofMove i) false a)
    (hn : F.IsNormalAt (Pair.ofMove i) a) :
    T.normalMate B B' = hP.liftMate (F.isMarkPairing_mate i) := by
  classical
  funext z
  have hab : Equiv.swap a (Equiv.swap 0 1 a) = Equiv.swap 0 1 :=
    (by decide : ∀ b : Fin 3, b ≠ 2 → Equiv.swap b (Equiv.swap 0 1 b) = Equiv.swap 0 1) a ha
  have hτ : ∀ k, T.seamPosition (v k) =
      v' (slideIndex (decide (F.IsDisoriented (Pair.ofMove i) false 2)) a k) := by
    intro k
    rw [hv', ClarkMorrisonWalker.Triangle.seamPosition]
    by_cases h : F.IsDisoriented (Pair.ofMove i) false 2
    · rw [if_pos (hdisor.2 h)]
      simp only [slideIndex, h, decide_true, if_true, Equiv.trans_apply, Equiv.swap_apply_self]
      rw [← hva, ← hvb, ← hvc, v.injective.swap_apply, v.injective.swap_apply, hab]
    · rw [if_neg (mt hdisor.1 h)]
      simp [slideIndex, h]
  have hσ : ∀ c, (∀ k, v k ≠ c) → T.seamPosition c = T.position c := by
    intro c hc
    have h₁ := hva ▸ hc a; have h₂ := hvb ▸ hc _; have h₃ := hvc ▸ hc 2
    unfold ClarkMorrisonWalker.Triangle.seamPosition
    split <;> simp [Equiv.swap_apply_of_ne_of_ne, h₁.symm, h₂.symm, h₃.symm]
  have hva' : v' (Equiv.swap 0 1 a) = T.position T.a := by rw [hv', Equiv.swap_apply_self, hva]
  have hvb' : v' a = T.position T.b := by rw [hv', hvb]
  have hvc' : v' 2 = T.position T.c := by
    rw [hv', show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, hvc]
  rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · -- at the corners
    have hall : ∀ k, k = a ∨ k = Equiv.swap 0 1 a ∨ k = 2 :=
      (by decide : ∀ b : Fin 3, b ≠ 2 → ∀ k, k = b ∨ k = Equiv.swap 0 1 b ∨ k = 2) a ha
    obtain ⟨⟨h, k, t⟩, hm⟩ := m
    refine markKey_injective ?_
    rw [hP.liftMate_liftedMark, hP.markKey_liftedMark]
    simp only [F.mate_eq_normalSeam i a _ ha hslid hlayer hn hm, Frame.normalSeam]
    unfold ClarkMorrisonWalker.Triangle.normalMate
    by_cases hC : T.IsCyclic
    · rw [if_pos hC, if_pos (hcyc.1 hC)]
      refine (markKey_cyclicMate T _ ?_).trans ?_ <;> rw [hP.markKey_liftedMark] <;> cases h
      · rcases hall k with rfl | rfl | rfl <;> simp [hva, hvb, hvc]
      · rcases hall k with rfl | rfl | rfl <;> simp [hva', hvb', hvc']
      · simp only [Bool.false_eq_true, if_false, Sum.elim_inl]
        rw [← hvb, ← hvc, v.injective.swap_apply,
          if_congr (hP.lower.isDisorientedAt_iff _) rfl rfl]
        split <;> simp
      · simp only [if_true, Sum.elim_inr]
        rw [← hva', ← hvc', v'.injective.swap_apply,
          if_congr (hP.upper.isDisorientedAt_iff _) rfl rfl]
        split <;> simp
    · rw [if_neg hC, if_neg (mt hcyc.2 hC)]
      refine (markKey_crossingMate T.seamPosition _).trans ?_
      rw [hP.markKey_liftedMark]
      cases h
      · simp only [Bool.false_eq_true, if_false, Sum.elim_inl, hτ, hP.upper.isDisorientedAt_iff,
          Bool.not_false]
        split <;> simp
      · have hs : T.seamPosition.symm (v' k) = v ((slideIndex
            (decide (F.IsDisoriented (Pair.ofMove i) false 2)) a).symm k) := by
          rw [Equiv.symm_apply_eq, hτ, Equiv.apply_symm_apply]
        simp only [if_true, Sum.elim_inr, hs, hP.lower.isDisorientedAt_iff, Bool.not_true]
        split <;> simp
  · rw [hP.liftMate_inl _ hm]
    unfold ClarkMorrisonWalker.Triangle.normalMate
    split
    · show (if m.1.1 = T.a ∨ m.1.1 = T.b ∨ m.1.1 = T.c then _ else
        crossingMate T.position B B' (inl m)) = _
      rw [if_neg]
      · exact dif_pos ((hP.isDisorientedAt_iff _ hm).2 m.1.2)
      · rintro (e | e | e)
        exacts [hm a (hva.trans e.symm), hm _ (hvb.trans e.symm), hm 2 (hvc.trans e.symm)]
    · refine (dif_pos (show IsDisorientedAt D' B' (T.seamPosition m.1.1) by
        rw [hσ _ hm]; exact (hP.isDisorientedAt_iff _ hm).2 m.1.2)).trans ?_
      simp [hσ _ hm]
  · rw [hP.liftMate_inr _ hm]
    have hm' := hP.forall_ne_symm hm
    have hd : IsDisorientedAt D B (T.position.symm m.1.1) :=
      (hP.isDisorientedAt_iff _ hm').1 (by simpa using m.1.2)
    have hs : T.seamPosition.symm m.1.1 = T.position.symm m.1.1 := by
      rw [Equiv.symm_apply_eq, hσ _ hm', Equiv.apply_symm_apply]
    unfold ClarkMorrisonWalker.Triangle.normalMate
    split
    · show (if m.1.1 = T.position T.a ∨ m.1.1 = T.position T.b ∨ m.1.1 = T.position T.c then _
        else crossingMate T.position B B' (inr m)) = _
      rw [if_neg]
      · exact dif_pos hd
      · rintro (e | e | e)
        exacts [hm _ (hva'.trans e.symm), hm _ (hvb'.trans e.symm), hm _ (hvc'.trans e.symm)]
    · exact (dif_pos (show IsDisorientedAt D B (T.seamPosition.symm m.1.1) by
        rw [hs]; exact hd)).trans (by simp [hs])

/-- A pair of the layer is one of the triangle and the slid one. -/
theorem slid_of_lower_two :
    ∀ i : Fin 7, (Pair.ofMove i).lower 2 = true → (Pair.ofMove i).slid = true := by
  decide

open ClarkMorrisonWalker.Triangle (ofThree ofMirrorThree)

/-- At a normal state of the first configuration the prescribed seams are those of the frame. -/
theorem exists_normalMate_three (M : ReidemeisterThreeData D D')
    (hB : (ofThree M).IsNormalState B) :
    ∃ (i : Fin 7) (hP : IsFramedPair D D' B (B.image (ofThree M).position) M.threeFrame
        (Pair.ofMove i) M.corners₃ M.triangleBase M.slidCorners₃ M.slidBase
        (ofThree M).position M.slideEquiv),
      (ofThree M).normalMate B (B.image (ofThree M).position) =
        hP.liftMate (M.threeFrame.isMarkPairing_mate i) := by
  obtain ⟨i, hP⟩ := M.exists_isFramedPair_of_inIsotopyLayer hB.1
  have hlow : (Pair.ofMove i).lower = M.cornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.lower.state_eq k).trans (M.cornerState_iff B k).symm)
  have hupp : (Pair.ofMove i).upper = M.slidCornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.upper.state_eq k).trans (M.slidCornerState_iff B k).symm)
  have hc : decide (M.crossingC ∈ B) = true := hB.1
  have hd : ∀ k, M.threeFrame.IsDisoriented (Pair.ofMove i) false k ↔
      decide (M.corner k ∈ B) = D.isPositive (M.corner k) := fun k =>
    (hP.lower.isDisorientedAt_iff k).symm
  have h2 : (Pair.ofMove i).lower 2 = true := by
    rw [hlow]; simp [ReidemeisterThreeData.cornerState, hc]
  have hdisor : D.isPositive M.crossingC = true ↔
      M.threeFrame.IsDisoriented (Pair.ofMove i) false 2 :=
    ⟨fun h => (hd 2).2 (hc.trans h.symm), fun h => ((hd 2).1 h).symm.trans hc⟩
  refine ⟨i, hP, hP.normalMate_eq_liftMate (a := 0) (by decide) rfl rfl rfl
    M.slidCorners₃_apply (slid_of_lower_two i h2) h2 hdisor ⟨fun h => ?_, fun h => ?_⟩ ?_⟩
  · obtain ⟨-, hN⟩ := hB
    rw [if_pos h.1] at hN
    exact ⟨hdisor.1 h.1, fun h' => Bool.false_ne_true
      (hN.1.symm.trans (((hd 0).1 h').trans h.2))⟩
  · obtain ⟨-, hN⟩ := hB
    have h₁ : D.isPositive M.crossingC = true := hdisor.2 h.1
    refine ⟨h₁, ?_⟩
    rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from h₁)] at hN
    by_contra hne
    exact h.2 ((hd 0).2 (hN.1.trans (Bool.not_eq_true _ ▸ hne :
      D.isPositive M.crossingA = false).symm))
  · obtain ⟨-, hN⟩ := hB
    unfold Frame.IsNormalAt
    split
    · rename_i h
      rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from hdisor.2 h)] at hN
      obtain ⟨hA, hB'⟩ := hN
      have hA' : decide (M.crossingA ∈ B) = false := hA
      have hB'' : decide (M.crossingB ∈ B) = false := hB'
      rw [hupp, hlow]
      simp [ReidemeisterThreeData.cornerState, ReidemeisterThreeData.slidCornerState, hc, hA', hB'']
    · rename_i h
      rw [if_neg (show ¬(D.isPositive (ofThree M).c = (ofThree M).isotopyAt) from
        fun e => h (hdisor.1 e))] at hN
      exact ⟨fun h' => hN.1 ((hd 0).1 h'), fun h' => hN.2 ((hd 1).1 h')⟩

/-- So the normalised surface is local in the first configuration. -/
theorem isMinimalSeamSurface_normal_three (M : ReidemeisterThreeData D D')
    (hB : (ofThree M).IsNormalState B) :
    IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B
      (B.image (ofThree M).position)
      (stateSurface ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
        (ofThree M).slideOuter) := by
  obtain ⟨i, hP, e⟩ := exists_normalMate_three M hB
  simp only [e]
  exact M.isMinimalSeamSurface_slide hP

/-- The normalised surface of the first configuration has Euler characteristic zero. -/
theorem eulerChar_normal_three (M : ReidemeisterThreeData D D')
    (hB : (ofThree M).IsNormalState B) :
    (stateSurface ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
      (ofThree M).slideOuter).eulerChar = 0 :=
  let ⟨_, _, _, _, _, _, h⟩ := isMinimalSeamSurface_normal_three M hB
  h

/-- At a normal state of the second configuration the prescribed seams are those of the frame. -/
theorem exists_normalMate_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hB : (ofMirrorThree M).IsNormalState B) :
    ∃ (i : Fin 7) (hP : IsFramedPair D D' B (B.image (ofMirrorThree M).position)
        M.mirrorThreeFrame
        (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase M.mirrorSlidCorners₃ M.mirrorSlidBase
        (ofMirrorThree M).position M.mirrorSlideEquiv),
      (ofMirrorThree M).normalMate B (B.image (ofMirrorThree M).position) =
        hP.liftMate (M.mirrorThreeFrame.isMarkPairing_mate i) := by
  obtain ⟨i, hP⟩ := M.exists_isFramedPair_mirror_of_inIsotopyLayer hB.1
  have hlow : (Pair.ofMove i).lower = M.mirrorCornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.lower.state_eq k).trans (M.mirrorCornerState_iff B k).symm)
  have hupp : (Pair.ofMove i).upper = M.mirrorSlidCornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.upper.state_eq k).trans (M.mirrorSlidCornerState_iff B k).symm)
  have hc : decide (M.mirrorCorners₃ 2 ∈ B) = false := hB.1
  have hd : ∀ k, M.mirrorThreeFrame.IsDisoriented (Pair.ofMove i) false k ↔
      decide (M.mirrorCorners₃ k ∈ B) = D.isPositive (M.mirrorCorners₃ k) := fun k =>
    (hP.lower.isDisorientedAt_iff k).symm
  have h2 : (Pair.ofMove i).lower 2 = true := by
    rw [hlow]; simp [ReidemeisterThreeData.mirrorCornerState, hc]
  have hdisor : D.isPositive (M.mirrorCorners₃ 2) = false ↔
      M.mirrorThreeFrame.IsDisoriented (Pair.ofMove i) false 2 :=
    ⟨fun h => (hd 2).2 (hc.trans h.symm), fun h => ((hd 2).1 h).symm.trans hc⟩
  refine ⟨i, hP, hP.normalMate_eq_liftMate (a := 1) (by decide) rfl rfl rfl
    M.mirrorSlidCorners₃_apply (slid_of_lower_two i h2) h2 hdisor ⟨fun h => ?_, fun h => ?_⟩
      ?_⟩
  · obtain ⟨-, hN⟩ := hB
    rw [if_pos h.1] at hN
    exact ⟨hdisor.1 h.1, fun h' => Bool.false_ne_true
      ((h.2.symm.trans ((hd 1).1 h').symm).trans hN.1)⟩
  · obtain ⟨-, hN⟩ := hB
    have h₁ : D.isPositive (M.mirrorCorners₃ 2) = false := hdisor.2 h.1
    refine ⟨h₁, ?_⟩
    rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from h₁)]
      at hN
    by_contra hne
    exact h.2 ((hd 1).2 (hN.1.trans (Bool.not_eq_false _ ▸ hne :
      D.isPositive (M.mirrorCorners₃ 1) = true).symm))
  · obtain ⟨-, hN⟩ := hB
    unfold Frame.IsNormalAt
    split
    · rename_i h
      rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from
        hdisor.2 h)] at hN
      obtain ⟨hA, hB'⟩ := hN
      have hA' : decide (M.mirrorCorners₃ 1 ∈ B) = true := hA
      have hB'' : decide (M.mirrorCorners₃ 0 ∈ B) = true := hB'
      rw [hupp, hlow]
      simp [ReidemeisterThreeData.mirrorCornerState, ReidemeisterThreeData.mirrorSlidCornerState,
        hc, hA', hB'']
    · rename_i h
      rw [if_neg (show ¬(D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt) from
        fun e => h (hdisor.1 e))] at hN
      exact ⟨fun h' => hN.2 ((hd 0).1 h'), fun h' => hN.1 ((hd 1).1 h')⟩

/-- So the normalised surface is local in the second configuration. -/
theorem isMinimalSeamSurface_normal_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hB : (ofMirrorThree M).IsNormalState B) :
    IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
      (ofMirrorThree M).slideOuter B (B.image (ofMirrorThree M).position)
      (stateSurface
        ((ofMirrorThree M).isSeamPairing_normalMate B (B.image (ofMirrorThree M).position))
        (ofMirrorThree M).slideOuter) := by
  obtain ⟨i, hP, e⟩ := exists_normalMate_mirrorThree M hB
  simp only [e]
  exact M.isMinimalSeamSurface_mirror_slide hP

/-- The normalised surface of the second configuration has Euler characteristic zero. -/
theorem eulerChar_normal_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hB : (ofMirrorThree M).IsNormalState B) :
    (stateSurface
      ((ofMirrorThree M).isSeamPairing_normalMate B (B.image (ofMirrorThree M).position))
      (ofMirrorThree M).slideOuter).eulerChar = 0 :=
  let ⟨_, _, _, _, _, _, h⟩ := isMinimalSeamSurface_normal_mirrorThree M hB
  h

end Canon.ClarkMorrisonWalker
