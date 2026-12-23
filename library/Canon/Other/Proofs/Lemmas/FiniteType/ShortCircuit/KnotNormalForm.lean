import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotColours
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Straighten

/-!
# Changes of knots by deep pure braids are changes of short-circuit closures

A change of a knot word by a pure braid box of depth `n` is a change of a pure braid of depth `n`
under the short-circuit closure, and conversely such a change of a pure braid is a change by a box.

## Main results

* `Canon.SlicedTangle.gammaChange_normalForm`
* `Canon.SlicedTangle.gammaChange_shortCircuit`
-/

namespace Canon

open SlicedTangle

/-- A word of a knot is not empty. -/
theorem Knot.HasWord.ne_nil {K : Knot} {v : CodeValue.Word} (h : K.HasWord v) : v ≠ [] := by
  rintro rfl
  obtain ⟨n, β, hK⟩ := K.1.exists_closure
  obtain ⟨hn, hcyc⟩ := hK.sameCycle
  obtain ⟨w, rfl, hw⟩ := hK
  refine not_plainIsotopic_nil (colourConnected_closureSlices hcyc) ?_
    ((Knot.hasWord_of_closure hw).plainIsotopic h K.1.isIsotopic_refl)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [BraidWord.closureSlices, List.replicate_succ, cupsWord]

namespace SlicedTangle

/-- A change of a knot word by a box of depth `n` is a change of depth `n` of a pure braid under
the short-circuit closure. -/
theorem gammaChange_normalForm {n : ℕ} {v v' : CodeValue.Word} {K : Knot}
    (h : GammaChange n v v') (hK : K.HasWord v) :
    ∃ (k : ℕ) (w w' : BraidWord (2 * k + 1)),
      BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup (2 * k + 1) ∧
      BraidGroup.ofWord w' ∈ BraidGroup.pureBraidGroup (2 * k + 1) ∧
      BraidGroup.ofWord w * (BraidGroup.ofWord w')⁻¹ ∈ BraidGroup.pureGamma n (2 * k + 1) ∧
      PlainIsotopic [] [] v (closeLong (shortCircuitWord w)) ∧
      PlainIsotopic [] [] v' (closeLong (shortCircuitWord w')) :=
  h.exists_shortCircuit hK.colourConnected hK.ne_nil

/-- A change of depth `n` of a pure braid under the short-circuit closure is a change by a box of
depth `n`. -/
theorem gammaChange_shortCircuit {n k : ℕ} {w w' : BraidWord (2 * k + 1)}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup (2 * k + 1))
    (hw' : BraidGroup.ofWord w' ∈ BraidGroup.pureBraidGroup (2 * k + 1))
    (h : BraidGroup.ofWord w * (BraidGroup.ofWord w')⁻¹ ∈ BraidGroup.pureGamma n (2 * k + 1)) :
    GammaChange n (closeLong (shortCircuitWord w)) (closeLong (shortCircuitWord w')) := by
  obtain ⟨c, hc⟩ :=
    BraidGroup.ofWord_surjective (BraidGroup.ofWord w' * (BraidGroup.ofWord w)⁻¹)
  have hcg : BraidGroup.ofWord c ∈ BraidGroup.pureGamma n (2 * k + 1) := by
    simpa [hc, mul_inv_rev] using inv_mem h
  have hlen := length_shortCircuitLine k
  have hL := braidEnds_of_pure hlen hw
  have hLc := braidEnds_of_pure hlen (pureGamma_le_pure _ _ hcg)
  set L := shortCircuitLine k
  set as := List.replicate (k + 1) downEnd
  have hP : pairEnds as = [upEnd] ++ (L ++ []) := by
    simp [as, L, shortCircuitLine_eq_top, List.replicate_succ, pairEnds, TangleEnd.flip]
  have hcaps : pairCaps as =
      (shortCircuitTop k).map (Slice.whisker · [upEnd] []) ++ [⟨[], .cap upEnd, []⟩] := by
    simp [as, shortCircuitTop_eq, List.replicate_succ, pairCaps, TangleEnd.flip, Function.comp_def,
      Slice.whisker_whisker]
  have pw := (isPath_braidSlices (Coupon := NoCoupon Unit) L w).trans_eq hL
  let X : CodeValue.Word := ⟨[], .cup upEnd, []⟩ ::
    (shortCircuitBottom k ++ braidSlices L w).map (Slice.whisker · [upEnd] [])
  have pX : IsPath [] X (pairEnds as) := by
    refine ⟨rfl, ?_⟩
    rw [hP]
    simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using
      ((isPath_shortCircuitBottom k).append pw).whisker [upEnd] []
  have hk : [upEnd].length + (2 * k + 1) ≤ 2 * as.length := by simp [as]; omega
  refine ⟨as, X, shiftWord [upEnd].length hk c, pX, ?_, ?_, ?_⟩
  · rw [ofWord_shiftWord]
    exact BraidGroup.shift_mem_pureGamma hk hcg
  · have e : X ++ pairCaps as = closeLong (shortCircuitWord w) := by
      simp [X, hcaps, closeLong, shortCircuitWord, L, List.append_assoc]
    rw [e]
    exact .refl (isPath_closeLong (isPath_shortCircuitWord hw))
  · rw [hP, hcaps, braidSlices_shiftWord hlen hk]
    have hv : BraidGroup.ofWord w' = BraidGroup.ofWord (c ++ w) := by simp [hc]
    have e := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hlen hv).plain
    rw [braidEnds_of_pure hlen hw', braidSlices_append, hL] at e
    have := plainIsotopic_closeLong ((PlainIsotopic.refl (isPath_shortCircuitBottom k)).append
      (e.append (.refl (isPath_shortCircuitTop k))))
    simpa [X, closeLong, shortCircuitWord, L, List.append_assoc] using this

end SlicedTangle

end Canon
