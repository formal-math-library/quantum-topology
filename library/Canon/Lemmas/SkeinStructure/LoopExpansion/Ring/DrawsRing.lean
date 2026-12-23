/-
The diagram of a tangle that reads as a ring round a bundle between two words.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsLevels
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.RingBundleLeft
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherWord

/-!
# A ring in a diagram

The levels of a strand crossing a bundle draw the crossings of the strand with the strands of the
bundle, so those of a ring at the left of a bundle draw a minimum, one winding and a maximum.  A
closed tangle that reads this between two words has a diagram with the levels of the ring between
left-normed levels.

* `SkeinStructure.LoopExpansion.drawsLevels_passRight`, `drawsLevels_passLeft`: the crossings.
* `SkeinStructure.LoopExpansion.drawsLevels_ringBundleLeftShapes`,
  `drawsLevels_ringBundleShapes`: the slabs of a ring on either side.
* `SkeinStructure.LoopExpansion.exists_draws_ringBundle`: the diagram with the ring.
-/

open Autonomous.WordCat TangleB TangleB.RibbonCat
open Kontsevich (Level leftComb leftNormed)

namespace SkeinStructure.LoopExpansion

/-- **A strand passing a bundle to the right** draws the bundle crossing over it. -/
theorem drawsLevels_passRight (o : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
    (A W B : List Bool), A.length = i → W.length = P.length →
    t.length = A.length + B.length + 1 →
    DrawsLevels (passRight true P t i hi) (braidSlabs A W [o] B).reverse
      (A ++ o :: (W ++ B)) (A ++ (W ++ o :: B))
  | .of _, t, i, hi, A, W, B, hA, hW, ht => by
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (hW.trans rfl)
    have := DrawsLevels.single (draws₁_crossing true w o t A B hi hA ht)
    simpa [passRight, braidSlabs, strandOver] using this
  | .mul P Q, t, i, hi, A, W, B, hA, hW, ht => by
    change W.length = P.length + Q.length at hW
    obtain ⟨U, V, rfl, hU, hV⟩ : ∃ U V, W = U ++ V ∧ U.length = P.length ∧ V.length = Q.length :=
      ⟨W.take P.length, W.drop P.length, (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    have hP := FreeMagma.length_pos P
    have l₁ := length_graftLeaf (.of () * Q) t hi
    have l₂ := length_graftLeaf (P * .of ()) t hi
    have e₁ : (.of () * Q : FreeMagma Unit).length = 1 + Q.length := rfl
    have e₂ : (P * .of () : FreeMagma Unit).length = P.length + 1 := rfl
    have e : ((.of () : FreeMagma Unit)).length = 1 := rfl
    have h₁ := drawsLevels_passRight o P (graftLeaf (.of () * Q) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) A U (V ++ B) hA hU
      (by simp only [List.length_append]; omega)
    have h₂ := drawsLevels_passRight o Q (graftLeaf (P * .of ()) t i) (i + P.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) (A ++ U) V B
      (by simp only [List.length_append]; omega) hV (by simp only [List.length_append]; omega)
    simp only [List.append_assoc] at h₁ h₂
    have hmove : ∀ (rev : Bool) (a b c : FreeMagma Unit) (Z : List Bool),
        a.length + b.length + c.length = 1 + P.length + Q.length →
        Z.length = A.length + B.length + (1 + P.length + Q.length) →
        DrawsLevels [.move rev t i a b c (hi := hi)] [] Z Z := fun rev a b c Z hl hZ =>
      .single (draws₁_move' rev t a b c hi Z (by omega))
    have := (hmove false (.of ()) P Q (A ++ o :: (U ++ V ++ B)) (by omega)
      (by simp only [List.length_append, List.length_cons]; omega)).append ((by
        simpa only [List.append_assoc] using h₁ :
          DrawsLevels _ _ (A ++ o :: (U ++ V ++ B)) (A ++ (U ++ o :: (V ++ B)))).append
        ((hmove true P (.of ()) Q _ (by omega)
          (by simp only [List.length_append, List.length_cons]; omega)).append
        (h₂.append (hmove false P Q (.of ()) _ (by omega)
          (by simp only [List.length_append, List.length_cons]; omega)))))
    rw [braidSlabs_append_left, List.reverse_append]
    simpa [passRight, List.append_assoc] using this

/-- **A strand passing a bundle to the left** draws it crossing over the bundle. -/
theorem drawsLevels_passLeft (o : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
    (A W B : List Bool), A.length = i → W.length = P.length →
    t.length = A.length + B.length + 1 →
    DrawsLevels (passLeft true P t i hi) (strandOver o A W B).reverse
      (A ++ (W ++ o :: B)) (A ++ o :: (W ++ B))
  | .of _, t, i, hi, A, W, B, hA, hW, ht => by
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (hW.trans rfl)
    have := DrawsLevels.single (draws₁_crossing true o w t A B hi hA ht)
    simpa [passLeft, strandOver] using this
  | .mul P Q, t, i, hi, A, W, B, hA, hW, ht => by
    change W.length = P.length + Q.length at hW
    obtain ⟨U, V, rfl, hU, hV⟩ : ∃ U V, W = U ++ V ∧ U.length = P.length ∧ V.length = Q.length :=
      ⟨W.take P.length, W.drop P.length, (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    have hP := FreeMagma.length_pos P
    have l₁ := length_graftLeaf (.of () * Q) t hi
    have l₂ := length_graftLeaf (P * .of ()) t hi
    have e₁ : (.of () * Q : FreeMagma Unit).length = 1 + Q.length := rfl
    have e₂ : (P * .of () : FreeMagma Unit).length = P.length + 1 := rfl
    have e : ((.of () : FreeMagma Unit)).length = 1 := rfl
    have h₁ := drawsLevels_passLeft o P (graftLeaf (.of () * Q) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) A U (V ++ B) hA hU
      (by simp only [List.length_append]; omega)
    have h₂ := drawsLevels_passLeft o Q (graftLeaf (P * .of ()) t i) (i + P.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) (A ++ U) V B
      (by simp only [List.length_append]; omega) hV (by simp only [List.length_append]; omega)
    simp only [List.append_assoc] at h₁ h₂
    have hmove : ∀ (rev : Bool) (a b c : FreeMagma Unit) (Z : List Bool),
        a.length + b.length + c.length = 1 + P.length + Q.length →
        Z.length = A.length + B.length + (1 + P.length + Q.length) →
        DrawsLevels [.move rev t i a b c (hi := hi)] [] Z Z := fun rev a b c Z hl hZ =>
      .single (draws₁_move' rev t a b c hi Z (by omega))
    have := (hmove true P Q (.of ()) (A ++ (U ++ (V ++ o :: B))) (by omega)
      (by simp only [List.length_append, List.length_cons]; omega)).append (h₂.append
        ((hmove false P (.of ()) Q _ (by omega)
          (by simp only [List.length_append, List.length_cons]; omega)).append
        (h₁.append (hmove true (.of ()) P Q _ (by omega)
          (by simp only [List.length_append, List.length_cons]; omega)))))
    rw [strandOver_append, List.reverse_append]
    simpa [passLeft, List.append_assoc] using this

/-- **A ring at the left of a bundle** draws a minimum, one winding and a maximum. -/
theorem drawsLevels_ringBundleLeftShapes (o : Bool) (P t : FreeMagma Unit) (hi : 0 < t.length)
    (W R : List Bool) (hW : W.length = P.length) (ht : t.length = R.length + 1) :
    DrawsLevels (ringBundleLeftShapes true P t 0 hi)
      ([⟨[], .cap o, W ++ R⟩] ++ (((windingWord o W R).map (Slab.addLeft [!o])).reverse ++
        [⟨[], .cup (!o), W ++ R⟩]))
      (W ++ R) (W ++ R) := by
  have l₁ := length_graftLeaf (.of () * P) t hi
  have l₂ := length_graftLeaf (.of () * .of () : FreeMagma Unit) t hi
  have e₁ : (.of () * P : FreeMagma Unit).length = 1 + P.length := rfl
  have e₂ : (.of () * .of () : FreeMagma Unit).length = 2 := rfl
  have e : ((.of () : FreeMagma Unit)).length = 1 := rfl
  have hcap := DrawsLevels.single (draws₁_cap o (graftLeaf (.of () * P) t 0) [] (W ++ R)
    (leaf_lt_leftRingTree P t hi) rfl (by simp only [List.length_append, List.length_nil]; omega))
  have hcup := DrawsLevels.single (draws₁_cup (!o) (graftLeaf (.of () * P) t 0) [] (W ++ R)
    (leaf_lt_leftRingTree P t hi) rfl (by simp only [List.length_append, List.length_nil]; omega))
  have hr := drawsLevels_passRight o P (graftLeaf (.of () * .of ()) t 0) (0 + 1)
    (succ_lt_pairTree t hi) [!o] W R rfl hW
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hl := drawsLevels_passLeft o P (graftLeaf (.of () * .of ()) t 0) (0 + 1)
    (succ_lt_pairTree t hi) [!o] W R rfl hW
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hmove : ∀ rev, DrawsLevels [.move rev t 0 (.of ()) (.of ()) P (hi := hi)] []
      ((!o) :: o :: (W ++ R)) ((!o) :: o :: (W ++ R)) := fun rev =>
    .single (draws₁_move' rev t _ _ P hi _
      (by simp only [List.length_append, List.length_cons]; omega))
  simp only [Bool.not_not, List.nil_append, List.singleton_append] at hcap hcup hr hl
  have := hcap.append (((hmove true).append (hr.append (hl.append (hmove false)))).append hcup)
  simpa [ringBundleLeftShapes, ringBundleLeftMiddle, windingWord, List.map_append,
    List.reverse_append, strandOver_map_addLeft, braidSlabs_map_addLeft, List.append_assoc]
    using this

/-- **A ring at the right of a bundle** draws a minimum, the left side of the ring passing the
bundle to the left and to the right, and a maximum. -/
theorem drawsLevels_ringBundleShapes (o : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
    (A W B : List Bool) (hA : A.length = i) (hW : W.length = P.length)
    (ht : t.length = A.length + B.length + 1) :
    DrawsLevels (ringBundleShapes true P t i hi)
      ([⟨A ++ W, .cap o, B⟩] ++ ((strandOver (!o) A W (o :: B)).reverse ++
        (braidSlabs A W [!o] (o :: B)).reverse ++ [⟨A ++ W, .cup (!o), B⟩]))
      (A ++ (W ++ B)) (A ++ (W ++ B)) := by
  have l₁ := length_graftLeaf (P * .of ()) t hi
  have l₂ := length_graftLeaf (.of () * .of () : FreeMagma Unit) t hi
  have e₁ : (P * .of () : FreeMagma Unit).length = P.length + 1 := rfl
  have e₂ : (.of () * .of () : FreeMagma Unit).length = 2 := rfl
  have e : ((.of () : FreeMagma Unit)).length = 1 := rfl
  have hcap := DrawsLevels.single (draws₁_cap o (graftLeaf (P * .of ()) t i) (A ++ W) B
    (leaf_lt_ringTree P t hi) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega))
  have hcup := DrawsLevels.single (draws₁_cup (!o) (graftLeaf (P * .of ()) t i) (A ++ W) B
    (leaf_lt_ringTree P t hi) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega))
  have hl := drawsLevels_passLeft (!o) P (graftLeaf (.of () * .of ()) t i) i
    (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) A W (o :: B) hA hW
    (by simp only [List.length_cons]; omega)
  have hr := drawsLevels_passRight (!o) P (graftLeaf (.of () * .of ()) t i) i
    (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) A W (o :: B) hA hW
    (by simp only [List.length_cons]; omega)
  have hmove : ∀ rev, DrawsLevels [.move rev t i P (.of ()) (.of ()) (hi := hi)] []
      (A ++ (W ++ (!o) :: o :: B)) (A ++ (W ++ (!o) :: o :: B)) := fun rev =>
    .single (draws₁_move' rev t P _ _ hi _
      (by simp only [List.length_append, List.length_cons]; omega))
  simp only [Bool.not_not, List.append_assoc] at hcap hcup
  have := hcap.append (((hmove false).append (hl.append (hr.append (hmove true)))).append hcup)
  simpa [ringBundleShapes, ringBundleMiddle, List.append_assoc] using this

/-- The left-normed bracketing of a block followed by further points. -/
theorem substAt_leftComb_length {P R : List Bool} (hP : P ≠ []) :
    NonAssocWord.substAt ((leftComb (P.length - 1) : FreeMagma Unit) : NonAssocWord Unit)
        (leftComb R.length) 0 = leftNormed (P ++ R).length := by
  have := List.length_pos_of_ne_nil hP
  rw [Kontsevich.substAt_leftComb_leftComb, List.length_append,
    show P.length - 1 + R.length + 1 = P.length + R.length by omega]

/-- **The diagram with a ring.**  A closed tangle that reads as a word, one ring at the left of a
bundle, and a word is drawn by a diagram that has the levels of the ring between left-normed
levels of the two words. -/
theorem exists_draws_ringBundle {k : ℕ} {T : TangleB 0 k} {o : Bool} {P R : List Bool}
    (hP : P ≠ []) {H G : List (Slab RibbonCat.sig)} (hH : IsPath [] H (P ++ R))
    (hG : IsPath (P ++ R) G [])
    (hT : T.IsMorseWord ((H ++ [⟨[], .cup (!o), P ++ R⟩]) ++
      ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G))) :
    ∃ (D : Kontsevich.ParenthesizedDiagram k) (up down : List Level.Shape),
      D.Draws T ∧
      D.levels = up ++ (ringBundleLeftShapes true (leftComb (P.length - 1)) (leftComb R.length) 0
        (FreeMagma.length_pos _) ++ down) ∧
      DrawsLevels up G.reverse [] (P ++ R) ∧ DrawsLevels down H.reverse (P ++ R) [] ∧
      IsChain 1 up (leftNormed (P ++ R).length) ∧
      IsChain (leftNormed (P ++ R).length) down 1 := by
  obtain ⟨up, hup, hcup⟩ := drawsLevels_leftNormed hG
  obtain ⟨down, hdown, hcdown⟩ := drawsLevels_leftNormed hH
  have hpos := List.length_pos_of_ne_nil hP
  have hring := drawsLevels_ringBundleLeftShapes o (leftComb (P.length - 1)) (leftComb R.length)
    (FreeMagma.length_pos _) P R (by rw [Kontsevich.length_leftComb]; omega)
    (Kontsevich.length_leftComb _)
  have hchain := chain_ringBundleLeftShapes true (leftComb (P.length - 1)) (leftComb R.length) 0
    (FreeMagma.length_pos _)
  rw [substAt_leftComb_length hP] at hchain
  obtain ⟨D, hDl, hD⟩ := exists_draws_of_drawsLevels hT
    (ls := up ++ (ringBundleLeftShapes true (leftComb (P.length - 1)) (leftComb R.length) 0
      (FreeMagma.length_pos _) ++ down))
    (by simpa [List.append_assoc] using hup.append (hring.append hdown))
    (hcup.append (hchain.append hcdown))
  exact ⟨D, up, down, hD, hDl, hup, hdown, hcup, hcdown⟩

end SkeinStructure.LoopExpansion
