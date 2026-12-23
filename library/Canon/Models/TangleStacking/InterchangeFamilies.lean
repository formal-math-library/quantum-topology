import Canon.Models.TangleStacking.InterchangeGlue

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The seam blend at a point of a factor placed in the lower half is a labelled point of the
tangle it is placed in. -/
theorem lower_family_point {T S : RibbonTangle Lab} {f f' : ℝ × ℝ → ℝ} {η : ℝ} {nOff : ℕ}
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hsub : flagMap (lowPlace f) '' ⋃ c, T.flagsOf c ⊆ ⋃ c, S.flagsOf c)
    (hεT : StraightAt T (4 * η))
    (hrow : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin T.target.length,
      (∀ x, InSeg k x → InSeg (nOff + k) (f (x, h))) ∧
        f ((k : ℝ) - 1 / 4, h) = ((nOff + k : ℕ) : ℝ) - 1 / 4 ∧
        f ((k : ℝ) + 1 / 4, h) = ((nOff + k : ℕ) : ℝ) + 1 / 4)
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ z, S.toFun z = (seamBlend f f' (nOff : ℝ) η ((T.toFun W).1, (T.toFun W).2.2 / 2),
      (T.toFun W).2.1, (T.toFun W).2.2 / 2) ∧ S.label (compOf z) = T.label (compOf W) := by
  set hT := (T.toFun W).2.2 with hhT
  have hI : hT ∈ Icc (0 : ℝ) 1 := T.mem_Icc W
  rcases le_or_gt hT (1 - 4 * η) with hlow | hhigh
  · rw [seamBlend_of_le f f' _ hη (by linarith), show 2 * (hT / 2) = hT by ring]
    obtain ⟨z, hz, hl⟩ := exists_labelled_of_placed hsub W
    exact ⟨z, hz, hl⟩
  · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_high hεT hη2 W hhigh
    set x := (T.toFun W).1 with hx
    obtain ⟨hin, hfl, hfr⟩ := hrow hT hhigh hI.2 k
    set r := seamLow η (hT / 2) with hr
    have hr0 : 0 ≤ r := cutoff_nonneg _ _
    have hr1 : r ≤ 1 := cutoff_le_one _ _
    have hv : InSeg (nOff + k) (seamBlend f f' (nOff : ℝ) η (x, hT / 2)) := by
      rw [seamBlend_of_le_half f f' _ hη (by linarith [hI.2]) x,
        show 2 * (hT / 2) = hT by ring]
      have h2 : InSeg (nOff + k) (x + nOff) := by
        have := inSeg_add hk nOff
        simpa [add_comm] using this
      exact inSeg_blend (hin x hk) h2 hr0 hr1
    obtain ⟨z, hz, hl⟩ := exists_placed_on_seg (m := lowPlace f) (T := T) (S := S) hsub
      (f := fun x => f (x, hT)) (hT := hT) (c := hT / 2)
      (fun W' hW' => by simp only [lowPlace, hW'])
      (W := W) (k := (k : ℕ)) (j := nOff + (k : ℕ))
      (fun x₁ hx₁ => same_band_of_high hεT hη2 hhigh (k : ℕ) hk hx₁)
      (hf.continuous.comp (continuous_id.prodMk continuous_const)) hfl hfr hv
    refine ⟨z, ?_, hl⟩
    rw [hz, hy]

/-- The seam blend at a point of a factor placed in the upper half is a labelled point of the
tangle it is placed in. -/
theorem upper_family_point {T S : RibbonTangle Lab} {f f' : ℝ × ℝ → ℝ} {η : ℝ} {nOff : ℕ}
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f')
    (hsub : flagMap (highPlace f') '' ⋃ c, T.flagsOf c ⊆ ⋃ c, S.flagsOf c)
    (hεT : StraightAt T (4 * η))
    (hrow : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin T.source.length,
      (∀ x, InSeg k x → InSeg (nOff + k) (f' (x, h))) ∧
        f' ((k : ℝ) - 1 / 4, h) = ((nOff + k : ℕ) : ℝ) - 1 / 4 ∧
        f' ((k : ℝ) + 1 / 4, h) = ((nOff + k : ℕ) : ℝ) + 1 / 4)
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ z, S.toFun z = (seamBlend f f' (nOff : ℝ) η ((T.toFun W).1, (1 + (T.toFun W).2.2) / 2),
      (T.toFun W).2.1, (1 + (T.toFun W).2.2) / 2) ∧ S.label (compOf z) = T.label (compOf W) := by
  set hT := (T.toFun W).2.2 with hhT
  have hI : hT ∈ Icc (0 : ℝ) 1 := T.mem_Icc W
  rcases le_or_gt (4 * η) hT with hhi | hlo
  · rw [seamBlend_of_ge f f' _ hη (by linarith), show 2 * ((1 + hT) / 2) - 1 = hT by ring]
    obtain ⟨z, hz, hl⟩ := exists_labelled_of_placed hsub W
    exact ⟨z, hz, hl⟩
  · obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_low hεT hη2 W hlo
    set x := (T.toFun W).1 with hx
    obtain ⟨hin, hfl, hfr⟩ := hrow hT hI.1 hlo k
    set r := seamHigh η ((1 + hT) / 2) with hr
    have hr0 : 0 ≤ r := cutoff_nonneg _ _
    have hr1 : r ≤ 1 := cutoff_le_one _ _
    have hv : InSeg (nOff + k) (seamBlend f f' (nOff : ℝ) η (x, (1 + hT) / 2)) := by
      rw [seamBlend_of_half_le f f' _ hη (by linarith [hI.1]) x,
        show 2 * ((1 + hT) / 2) - 1 = hT by ring]
      have h2 : InSeg (nOff + k) (x + nOff) := by
        have := inSeg_add hk nOff
        simpa [add_comm] using this
      exact inSeg_blend (hin x hk) h2 hr0 hr1
    obtain ⟨z, hz, hl⟩ := exists_placed_on_seg (m := highPlace f') (T := T) (S := S) hsub
      (f := fun x => f' (x, hT)) (hT := hT) (c := (1 + hT) / 2)
      (fun W' hW' => by simp only [highPlace, hW'])
      (W := W) (k := (k : ℕ)) (j := nOff + (k : ℕ))
      (fun x₁ hx₁ => same_band_of_low hεT hη2 hlo (k : ℕ) hk hx₁)
      (hf'.continuous.comp (continuous_id.prodMk continuous_const)) hfl hfr hv
    refine ⟨z, ?_, hl⟩
    rw [hz, hy]

end TangleStacking
