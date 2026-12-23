/-
The finger move of the corner model on a framed link which is the `0`-smoothing of a crossing in
a ball.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerSeparation
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingSmoothings
import Canon.Lemmas.Skein.StripSurgeryChart

/-!
# The finger move of the corner model

Let a family of bands `b` of a manifold meet an oriented ball `φ` in the standard `0`-smoothing
of the standard crossing, the western arm of the flat cross being a lengthwise piece of the band
`iW` and the southern arm a lengthwise piece of a different band `iS`.  The *finger move* (the
second Reidemeister move) of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) is made by two strip surgeries along the
strip `Skein.KCF.cornerStrip`: the first, in the chart `φ ∘ Skein.KCF.cornerFingerChart`, dips
the western arm and moves the dip south; the second, in the chart
`φ ∘ Skein.KCF.cornerSagChart`, dips the southern arm and moves the dip west, over the first.
The result is isotopic to the link of `b`, it differs from it only inside the ball, where it is
the image of `Skein.KCF.cornerTangle`, and in the smaller ball `φ ∘ Skein.KCF.cornerCross` it
has a crossing of two different bands: the bottom of the second dip passes over the bottom of
the first.  This crossing is the crossing of a skein triple, and the two smoothings are the
images of the pictures `Skein.KCF.cornerSmoothing`.

## Main statements

* `Skein.KCF.cornerFingerPicture_inter_cornerSagChart`,
  `Skein.KCF.cornerFingerPicture_diff_cornerSagChart`: the picture after the first dip meets
  the chart of the second in the flat strip only, and the picture after the two dips is
  `Skein.KCF.cornerTangle`.
* `Skein.KCF.exists_cornerFinger`: the finger move, its isotopy, its set, its skein triple and
  the sets of the two smoothings.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

/-- The picture of the standard `0`-smoothing after the dip of the western arm meets the chart
of the sag in the flat strip of that chart only. -/
theorem cornerFingerPicture_inter_cornerSagChart
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    (zeroSmoothing \ cornerFingerChart '' standardBall ∪
        cornerFingerChart '' stripSet cornerStrip ℓ) ∩ cornerSagChart '' standardBall =
      cornerSagChart '' (flatStrip '' stripDomain ∩ standardBall) := by
  rw [flatStrip_image_inter, stripSet, iUnion_of_empty, union_empty]
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩ | hx, hG⟩
    · exact zeroSmoothing_inter_cornerSagChart.subset ⟨hx, hG⟩
    · exact absurd hG (disjoint_left.1 disjoint_cornerFinger_cornerSagChart hx)
  · intro hx
    have h1 : x ∈ zeroSmoothing ∩ cornerSagChart '' standardBall :=
      zeroSmoothing_inter_cornerSagChart.superset hx
    refine ⟨Or.inl ⟨h1.1, fun hF => ?_⟩, h1.2⟩
    have h2 := zeroSmoothing_inter_cornerFingerChart.subset ⟨h1.1, hF⟩
    obtain ⟨_, ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨⟨t', s'⟩, ⟨ht', -⟩, rfl⟩, h3⟩ := h2
    have h4 := congrFun (congrArg (⇑) h3) 0
    simp only [flatStrip] at h4
    rw [cornerFingerChart_flat, cornerSagChart_flat] at h4
    simp only [Matrix.cons_val_zero] at h4
    linarith [ht'.2, hs.2]

/-- The picture of the standard `0`-smoothing after the dip of the western arm, with its part
in the chart of the sag replaced by the dip of the southern arm, is `cornerTangle`. -/
theorem cornerFingerPicture_diff_cornerSagChart
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    (zeroSmoothing \ cornerFingerChart '' standardBall ∪
        cornerFingerChart '' stripSet cornerStrip ℓ) \ cornerSagChart '' standardBall ∪
      cornerSagChart '' stripSet cornerStrip ℓ = cornerTangle := by
  rw [stripSet, iUnion_of_empty, union_empty, cornerTangle]
  ext x
  constructor
  · rintro (⟨⟨hx, hF⟩ | hx, hG⟩ | hx)
    · exact Or.inl ⟨hx, fun h => h.elim hF hG⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · rintro (⟨hx, hFG⟩ | hx | hx)
    · exact Or.inl ⟨Or.inl ⟨hx, fun h => hFG (Or.inl h)⟩, fun h => hFG (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr hx, disjoint_left.1 disjoint_cornerFinger_cornerSagChart hx⟩
    · exact Or.inr hx

/-- **The finger move, corner model.**  Let the family of bands `b` meet the oriented ball `φ`
in the standard `0`-smoothing of the standard crossing, with the western arm of the flat cross
a lengthwise piece of the band `iW` and the southern arm a lengthwise piece of another band
`iS`.  Then there is a framed link `Q`, isotopic to the link of `b`, which differs from it only
in the ball, where it is the image of `cornerTangle`, and which has in the ball
`φ ∘ cornerCross` a crossing of two different bands of a family `b'`; this crossing is the
crossing of a skein triple `Q`, `Q0`, `Qi`, and the two smoothings `Q0`, `Qi` also differ from
the link of `b` only in the ball, where they are the images of `cornerSmoothing zeroSmoothing`
and of `cornerSmoothing inftySmoothing`. -/
theorem exists_cornerFinger [T2Space M] [FiniteDimensional ℝ E] {iW iS : Fin n}
    {tW cW eW tS cS eS : ℝ} (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hne : iW ≠ iS) (hcW : cW ≠ 0) (heW : |eW| = 1) (hcS : cS ≠ 0) (heS : |eS| = 1)
    (hW : ∀ x ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
      b iW (tW + cW * x, eW * s) = φ !₂[x, s / 4, 0])
    (hS : ∀ y ∈ Icc (-3 : ℝ) (-(5 / 2)), ∀ s ∈ Icc (-1 : ℝ) 1,
      b iS (tS + cS * y, eS * s) = φ !₂[s / 4, y, 0]) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M) (jS jW : Fin n') (s₁ d₁ f₁ s₂ d₂ f₂ : ℝ)
      (Q Q0 Qi : FramedLink I M), jS ≠ jW ∧
      Q.IsotopicB ⟨bandSet b, n, b, hb, rfl⟩ ∧
      (Q : Set M) = bandSet b \ φ '' standardBall ∪ φ '' (cornerTangle ∩ standardBall) ∧
      IsSkeinTripleAt o (fun p => φ (cornerCross p)) b' jS jW s₁ d₁ f₁ s₂ d₂ f₂ Q Q0 Qi ∧
      (Q0 : Set M) = bandSet b \ φ '' standardBall ∪
        φ '' (cornerSmoothing zeroSmoothing ∩ standardBall) ∧
      (Qi : Set M) = bandSet b \ φ '' standardBall ∪
        φ '' (cornerSmoothing inftySmoothing ∩ standardBall) := by
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j => j.elim0 with hℓ
  have hstrip := isStripOn_cornerStrip ℓ
  -- the first dip: the western arm
  have hs₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iW (tW + cW * -(14 / 5) + cW / 20 * t, eW * s) =
        φ (cornerFingerChart (flatStrip (t, s))) := by
    intro t ht s hs
    have e : cornerFingerChart (flatStrip (t, s)) = !₂[-(14 / 5) + t / 20, s / 4, 0] :=
      cornerFingerChart_flat t s
    rw [e, ← hW (-(14 / 5) + t / 20) ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs]
    congr 2
    ring
  have hinter₁ : zeroSmoothing ∩ cornerFingerChart '' standardBall =
      cornerFingerChart '' (flatStrip '' stripDomain ∩ standardBall) := by
    rw [flatStrip_image_inter]
    exact zeroSmoothing_inter_cornerFingerChart
  obtain ⟨b₁, hbb₁, hwide₁⟩ := exists_isWide_comp hb hφ hinter isOrientedBall_cornerFingerChart
    cornerFingerChart_image_subset (div_ne_zero hcW (by norm_num : (20 : ℝ) ≠ 0)) heW hs₁ hinter₁
  have hset₁ : bandSet b₁ = bandSet b := bandSet_congr_of_eqOn_strip hbb₁
  have hT₁ : bandSet b₁ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) := by
    rw [hset₁]
    exact hinter
  set Q₁ : FramedLink I M := surgeryLink hwide₁ hstrip with hQ₁
  have hQ₁in := coe_surgeryLink_inter_comp hwide₁ hstrip hφ.2.2 cornerFingerChart_image_subset hT₁
  have hQ₁out := coe_surgeryLink_diff_comp (φ := φ) hwide₁ hstrip cornerFingerChart_image_subset
  -- the second dip: the southern arm
  have hs₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      surgery b₁ (fun p => φ (cornerFingerChart p)) iW (tW + cW * -(14 / 5)) (cW / 20) eW
        cornerStrip ℓ (Fin.castAdd 0 iS) (tS + cS * -(14 / 5) + cS / 20 * t, -eS * s) =
        φ (cornerSagChart (flatStrip (t, s))) := by
    intro t ht s hs
    have hes : |-eS * s| ≤ 1 := by
      rw [abs_mul, abs_neg, heS, one_mul]
      exact abs_le.2 hs
    have e : cornerSagChart (flatStrip (t, s)) = !₂[-s / 4, -(14 / 5) + t / 20, 0] := by
      rw [neg_div]
      exact cornerSagChart_flat t s
    rw [surgery_castAdd, strip_eq_of_ne hne.symm, clamp_of_abs_le (by linarith), hbb₁ iS _ _ hes,
      e, ← hS (-(14 / 5) + t / 20) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (-s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    congr 2 <;> ring
  obtain ⟨b₂, hbb₂, hwide₂⟩ := exists_isWide_comp (isBandFamily_surgery hwide₁ hstrip) hφ hQ₁in
    isOrientedBall_cornerSagChart cornerSagChart_image_subset
    (div_ne_zero hcS (by norm_num : (20 : ℝ) ≠ 0)) (by rwa [abs_neg]) hs₂
    (cornerFingerPicture_inter_cornerSagChart ℓ)
  have hset₂ : bandSet b₂ = (Q₁ : Set M) := bandSet_congr_of_eqOn_strip hbb₂
  have hT₂ : bandSet b₂ ∩ φ '' standardBall =
      φ '' ((zeroSmoothing \ cornerFingerChart '' standardBall ∪
        cornerFingerChart '' stripSet cornerStrip ℓ) ∩ standardBall) := by
    rw [hset₂]
    exact hQ₁in
  set Q : FramedLink I M := surgeryLink hwide₂ hstrip with hQ
  have hQin := coe_surgeryLink_inter_comp hwide₂ hstrip hφ.2.2 cornerSagChart_image_subset hT₂
  have hQout := coe_surgeryLink_diff_comp (φ := φ) hwide₂ hstrip cornerSagChart_image_subset
  have hQset : (Q : Set M) =
      bandSet b \ φ '' standardBall ∪ φ '' (cornerTangle ∩ standardBall) := by
    rw [← sdiff_union_inter (Q : Set M) (φ '' standardBall), hQout, hQin,
      cornerFingerPicture_diff_cornerSagChart, hset₂, hQ₁out, hset₁]
  -- the isotopy
  have hiso : Q.IsotopicB ⟨bandSet b, n, b, hb, rfl⟩ := by
    have h1 := (stripIsotopic_cornerStrip ℓ).isotopic hwide₁ (isStripOn_flat ℓ) hstrip
    have h2 : surgeryLink hwide₁ (isStripOn_flat ℓ) = ⟨bandSet b, n, b, hb, rfl⟩ :=
      FramedLink.ext (by rw [coe_surgeryLink_flat]; exact hset₁)
    have h3 := (stripIsotopic_cornerStrip ℓ).isotopic hwide₂ (isStripOn_flat ℓ) hstrip
    have h4 : surgeryLink hwide₂ (isStripOn_flat ℓ) = Q₁ :=
      FramedLink.ext (by rw [coe_surgeryLink_flat]; exact hset₂)
    rw [h2] at h1
    rw [h4] at h3
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h3) (Relation.EqvGen.symm _ _ h1)
  -- the crossing
  have hX : IsOrientedBall o fun p => φ (cornerCross p) :=
    hφ.comp_euclidean isOrientedBall_cornerCross cornerCross_image_subset
  have hcross : IsCrossing o (fun p => φ (cornerCross p))
      (surgery b₂ (fun p => φ (cornerSagChart p)) (Fin.castAdd 0 iS) (tS + cS * -(14 / 5))
        (cS / 20) (-eS) cornerStrip ℓ) (Fin.castAdd 0 (Fin.castAdd 0 iS))
      (Fin.castAdd 0 (Fin.castAdd 0 iW))
      (tS + cS * -(14 / 5)) (cS / 80) (-eS) (tW + cW * -(14 / 5)) (-(cW / 80)) eW := by
    refine ⟨hX, isBandFamily_surgery hwide₂ hstrip, div_ne_zero hcS (by norm_num),
      neg_ne_zero.2 (div_ne_zero hcW (by norm_num)), by rwa [abs_neg], heW, fun t ht s hs => ?_,
      fun t ht s hs => ?_, ?_⟩
    · -- the upper band is the bottom of the sag
      have e1 : tS + cS * -(14 / 5) + cS / 80 * t = tS + cS * -(14 / 5) + cS / 20 * (t / 4) := by
        ring
      have ht4 : t / 4 ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [e1, surgery_strip_apply hwide₂ hstrip.flat ht4 hs, cornerCross_overStrip t (abs_le.2 hs),
        cornerSagChart_cornerStrip_of_abs_le
          (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        show t / 4 / 20 = t / 80 by ring]
    · -- the lower band is the bottom of the finger
      have hes : |eW * s| ≤ 1 := by
        rw [abs_mul, heW, one_mul]
        exact abs_le.2 hs
      have hWS : Fin.castAdd 0 iW ≠ Fin.castAdd 0 iS := fun h =>
        hne (Fin.castAdd_injective _ _ h)
      have e2 : tW + cW * -(14 / 5) + -(cW / 80) * t =
          tW + cW * -(14 / 5) + cW / 20 * (-t / 4) := by
        ring
      have ht4 : -t / 4 ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [surgery_castAdd, strip_eq_of_ne hWS, clamp_of_abs_le (by linarith),
        hbb₂ (Fin.castAdd 0 iW) _ _ hes, e2, surgery_strip_apply hwide₁ hstrip.flat ht4 hs,
        cornerCross_underStrip t (abs_le.2 hs),
        cornerFingerChart_cornerStrip_of_abs_le
          (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩),
        show -(14 / 5) + -t / 4 / 20 = -(14 / 5) - t / 80 by ring]
    · -- in the ball of the crossing the two dips are the standard crossing
      have hbs : bandSet (surgery b₂ (fun p => φ (cornerSagChart p)) (Fin.castAdd 0 iS)
          (tS + cS * -(14 / 5)) (cS / 20) (-eS) cornerStrip ℓ) = (Q : Set M) := rfl
      rw [hbs, hQset, ← image_image φ cornerCross, ← image_image φ cornerCross,
        ← cornerTangle_inter_cornerCross]
      ext x
      constructor
      · rintro ⟨⟨-, hnot⟩ | ⟨z, hz, rfl⟩, ⟨c, hc, hcx⟩⟩
        · exact absurd ⟨c, cornerCross_image_subset hc, hcx⟩ hnot
        · have : c = z := hφ.2.2 (cornerCross_image_subset hc) hz.2 hcx
          exact ⟨z, ⟨hz.1, this ▸ hc⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
        exact ⟨Or.inr ⟨z, ⟨hz, cornerCross_image_subset hc⟩, rfl⟩, z, hc, rfl⟩
  have hj : Fin.castAdd 0 (Fin.castAdd 0 iS) ≠ Fin.castAdd 0 (Fin.castAdd 0 iW) := fun h =>
    hne (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)).symm
  obtain ⟨Q0, Qi, htriple⟩ := hcross.exists_isSkeinTripleAt fun h => absurd h hj
  have hbs : bandSet (surgery b₂ (fun p => φ (cornerSagChart p)) (Fin.castAdd 0 iS)
      (tS + cS * -(14 / 5)) (cS / 20) (-eS) cornerStrip ℓ) =
      bandSet b \ φ '' standardBall ∪ φ '' (cornerTangle ∩ standardBall) := hQset
  exact ⟨_, _, _, _, _, _, _, _, _, _, Q, Q0, Qi, hj, hiso, hQset, htriple,
    htriple.coe_zero.trans (smoothingSet_comp_eq hφ.2.2 cornerCross_image_subset hbs),
    htriple.coe_infty.trans (smoothingSet_comp_eq hφ.2.2 cornerCross_image_subset hbs)⟩

end Skein.KCF
