import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.NormalForm

/-!
# Splicing long short-circuit words

Two short-circuit closures put one after the other are the closure of one braid: the two braids
side by side, with one strand in common.

## Main results

* `Canon.SlicedTangle.exists_shortCircuit_append`: the splice of two pure words, with changes of
  the lower factor by `γₙ` giving changes by `γₙ`.
-/

namespace Canon.SlicedTangle

open CodeValue (Word)
open BraidGroup (ofWord pureBraidGroup pureGamma shift shift_mem_pureBraidGroup shift_mem_pureGamma)

/-- The line of a sum starts with pairs joined at the bottom. -/
theorem shortCircuitLine_add_bottom (a b : ℕ) :
    shortCircuitLine (a + b) = pairEnds (List.replicate a upEnd) ++ shortCircuitLine b := by
  rw [shortCircuitLine_eq_bottom, List.replicate_add]
  simp [shortCircuitLine_eq_bottom, pairEnds_append, -List.replicate_append_replicate]

/-- The line of a sum ends with pairs joined at the top. -/
theorem shortCircuitLine_add_top (a b : ℕ) :
    shortCircuitLine (a + b) = shortCircuitLine a ++ pairEnds (List.replicate b downEnd) := by
  rw [shortCircuitLine_eq_top, List.replicate_add]
  simp [shortCircuitLine_eq_top, pairEnds_append, -List.replicate_append_replicate]

/-- The minima of a sum. -/
theorem plainIsotopic_shortCircuitBottom_add (a b : ℕ) :
    PlainIsotopic [downEnd] (shortCircuitLine (a + b))
      (shortCircuitBottom a ++
        (shortCircuitBottom b).map (Slice.whisker · (pairEnds (List.replicate a upEnd)) []))
      (shortCircuitBottom (a + b)) := by
  have h₁ := (plainIsotopic_pairCups_append (List.replicate a upEnd)
    (List.replicate b upEnd)).whisker [] [downEnd]
  have h₂ := (plainIsotopic_shortCircuitBottom b).whisker (pairEnds (List.replicate a upEnd)) []
  simp only [List.append_nil, List.nil_append, List.append_assoc, List.map_append,
    map_whisker_map_whisker, ← List.replicate_add] at h₁ h₂
  have p : IsPath [downEnd]
      ((pairCups (List.replicate a upEnd)).map (Slice.whisker · [] [downEnd]))
      (pairEnds (List.replicate a upEnd) ++ [downEnd]) := by
    simpa using (isPath_pairCups (List.replicate a upEnd)).whisker [] [downEnd]
  have e₁ := ((plainIsotopic_shortCircuitBottom a).cast rfl
    (shortCircuitLine_eq_bottom a)).append ((PlainIsotopic.refl
      ((isPath_shortCircuitBottom b).whisker (pairEnds (List.replicate a upEnd)) [])).cast
        (s' := pairEnds (List.replicate a upEnd) ++ [downEnd])
        (t' := shortCircuitLine (a + b)) (by simp) (by simp [shortCircuitLine_add_bottom]))
  have e₂ := (PlainIsotopic.refl p).append (h₂.cast
    (s' := pairEnds (List.replicate a upEnd) ++ [downEnd]) (t' := shortCircuitLine (a + b)) rfl
    (by simp [shortCircuitLine_add_bottom]))
  have e₃ := h₁.symm.cast (s' := [downEnd]) (t' := shortCircuitLine (a + b)) rfl
    (by simp [shortCircuitLine_add_bottom, shortCircuitLine_eq_bottom b])
  exact (e₁.symm.trans (e₂.symm.trans e₃)).trans (plainIsotopic_shortCircuitBottom (a + b))

/-- The maxima of a sum. -/
theorem shortCircuitTop_add (a b : ℕ) :
    shortCircuitTop (a + b) =
      (pairCaps (List.replicate b downEnd)).map (Slice.whisker · (shortCircuitLine a) []) ++
        shortCircuitTop a := by
  rw [shortCircuitTop_eq, List.replicate_add]
  simp [shortCircuitTop_eq, pairCaps_append, shortCircuitLine_eq_top,
    Function.comp_def, Slice.whisker_whisker, -List.replicate_append_replicate]

/-- The slices of a word moved to the places that follow `L`. -/
theorem braidSlices_shiftWord_of_eq {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) →
    Type*}
    {N m i : ℕ} {L t R : List (TangleEnd κ)} (hL : L.length = i) (ht : t.length = m)
    (h : i + m ≤ N) {w : BraidWord m} (hw : braidEnds t w = t) :
    braidEnds (L ++ (t ++ R)) (shiftWord i h w) = L ++ (t ++ R) ∧
      braidSlices (Coupon := Coupon) (L ++ (t ++ R)) (shiftWord i h w) =
        (braidSlices t w).map (Slice.whisker · L R) := by
  subst hL
  exact ⟨by rw [braidEnds_shiftWord ht h w, hw], braidSlices_shiftWord ht h w⟩

/-- The word of the splice of two pure words. -/
theorem plainIsotopic_shortCircuit_splice {k l : ℕ} {w : BraidWord (2 * k + 1)}
    {v : BraidWord (2 * l + 1)} (hw : ofWord w ∈ pureBraidGroup _)
    (hv : ofWord v ∈ pureBraidGroup _) :
    PlainIsotopic [downEnd] [downEnd]
      (shortCircuitWord (k := l + k)
        (shiftWord 0 (by omega) v ++ shiftWord (2 * l) (by omega) w))
      (shortCircuitWord w ++ shortCircuitWord v) := by
  have ew := braidEnds_of_pure (s := shortCircuitLine k) (by simp) hw
  have ev := braidEnds_of_pure (s := shortCircuitLine l) (by simp) hv
  have pw := isPath_shortCircuitWord hw
  have pv : IsPath (shortCircuitLine l) (braidSlices (shortCircuitLine l) v) (shortCircuitLine l) :=
    (isPath_braidSlices _ v).trans_eq ev
  obtain ⟨w₁, w₂⟩ := braidSlices_shiftWord_of_eq (Coupon := NoCoupon Unit) (N := 2 * (l + k) + 1)
    (i := 2 * l) (L := pairEnds (List.replicate l upEnd)) (R := []) (by simp) (by simp)
    (by omega) ew
  obtain ⟨-, v₂⟩ := braidSlices_shiftWord_of_eq (Coupon := NoCoupon Unit) (N := 2 * (l + k) + 1)
    (i := 0) (L := []) (R := pairEnds (List.replicate k downEnd)) rfl (by simp) (by omega) ev
  simp only [List.append_nil, List.nil_append, ← shortCircuitLine_add_bottom,
    ← shortCircuitLine_add_top] at w₁ w₂ v₂
  rw [shortCircuitWord, braidSlices_append, w₁, w₂, v₂, shortCircuitTop_add]
  have pX : IsPath (Coupon := NoCoupon Unit) (shortCircuitLine (l + k))
      ((braidSlices (shortCircuitLine k) w).map
        (Slice.whisker · (pairEnds (List.replicate l upEnd)) [])) (shortCircuitLine (l + k)) := by
    simpa [shortCircuitLine_add_bottom] using ((isPath_braidSlices _ w).trans_eq ew).whisker
      (pairEnds (List.replicate l upEnd)) []
  have c₁ := (wordIsotopic_comm pv (isPath_pairCaps (List.replicate k downEnd)) []).plain
  simp only [List.nil_append, List.append_nil, map_whisker_nil,
    ← shortCircuitLine_add_top] at c₁
  have h₁ := (plainIsotopic_shortCircuitBottom_add l k).symm.append
    (((PlainIsotopic.refl pX).append c₁).append (.refl (isPath_shortCircuitTop l)))
  have c₂ := (wordIsotopic_comm (isPath_pairCups (List.replicate l upEnd)) pw []).plain
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at c₂
  have pP : IsPath (pairEnds (List.replicate l upEnd) ++ [downEnd])
      ((shortCircuitWord w).map (Slice.whisker · (pairEnds (List.replicate l upEnd)) []))
      (pairEnds (List.replicate l upEnd) ++ [downEnd]) := by
    simpa using pw.whisker (pairEnds (List.replicate l upEnd)) []
  have b := (plainIsotopic_shortCircuitBottom l).cast (t' := pairEnds (List.replicate l upEnd) ++
    [downEnd]) rfl (shortCircuitLine_eq_bottom l)
  have h₂ := (b.symm.append (.refl pP)).trans
    (c₂.trans ((PlainIsotopic.refl pw).append b))
  have h₃ := h₂.append (((PlainIsotopic.refl pv).cast (shortCircuitLine_eq_bottom l) rfl).append
    (.refl (isPath_shortCircuitTop l)))
  simp only [shortCircuitWord, shortCircuitTop_eq k, shortCircuitLine_eq_bottom l,
    List.map_append, map_whisker_map_whisker, List.append_assoc, List.append_nil] at h₁ h₃ ⊢
  exact h₁.trans h₃

/-- Changing the lower factor of a splice by `γₙ` changes the splice by `γₙ`. -/
theorem exists_shortCircuit_append {k l : ℕ} (n : ℕ) {w w' : BraidWord (2 * k + 1)}
    {v : BraidWord (2 * l + 1)} (hw : ofWord w ∈ pureBraidGroup _)
    (hw' : ofWord w' ∈ pureBraidGroup _) (hv : ofWord v ∈ pureBraidGroup _) :
    ∃ (m : ℕ) (u u' : BraidWord (2 * m + 1)), ofWord u ∈ pureBraidGroup _ ∧
      ofWord u' ∈ pureBraidGroup _ ∧
      PlainIsotopic [downEnd] [downEnd] (shortCircuitWord u)
        (shortCircuitWord w ++ shortCircuitWord v) ∧
      PlainIsotopic [downEnd] [downEnd] (shortCircuitWord u')
        (shortCircuitWord w' ++ shortCircuitWord v) ∧
      (ofWord w * (ofWord w')⁻¹ ∈ pureGamma n _ → ofWord u * (ofWord u')⁻¹ ∈ pureGamma n _) := by
  refine ⟨l + k, shiftWord 0 (by omega) v ++ shiftWord (2 * l) (by omega) w,
    shiftWord 0 (by omega) v ++ shiftWord (2 * l) (by omega) w', ?_, ?_,
    plainIsotopic_shortCircuit_splice hw hv, plainIsotopic_shortCircuit_splice hw' hv,
    fun h => ?_⟩
  all_goals simp only [BraidGroup.ofWord_append, ofWord_shiftWord]
  · exact mul_mem (shift_mem_pureBraidGroup _ hv) (shift_mem_pureBraidGroup _ hw)
  · exact mul_mem (shift_mem_pureBraidGroup _ hv) (shift_mem_pureBraidGroup _ hw')
  · have := (pureGamma_normal n (2 * (l + k) + 1)).conj_mem _
      (shift_mem_pureGamma (k := 2 * l) (N := 2 * (l + k) + 1) (by omega) h)
      (shift 0 (by omega) (ofWord v))
    simpa [map_mul, mul_assoc, mul_inv_rev] using this

end Canon.SlicedTangle
