/-
The resolutions of the upper and of the lower pair of three strands agree.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Contents
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Crossing
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Germs

/-!
# The congruence of three strands at a puncture

For three strands at consecutive heights at a puncture the resolutions of the upper pair and those
of the lower pair differ by crossing relations: the resolution of one pair which has a crossing
with the third strand becomes, by the crossing relation, the other resolution of the other pair
and one link which both pairs share.

## Main statement

* `Skein.RogerYang.Quantum.resolution_middle_sub_top_mem`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- The content of a link in the ball, from its content in a smaller ball and a link which agrees
with it outside that one. -/
theorem content_of_subball (hφ : Injective φ) {U : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)} (hU : MapsTo U standardBall standardBall) {Lp L : Link V}
    {P Q : Set (EuclideanSpace ℝ (Fin 3))} (hLp : Lp.1 ∩ φ '' standardBall = φ '' P)
    (hL : L.1 ∩ (φ ∘ U) '' standardBall = (φ ∘ U) '' Q)
    (hout : Lp.1 \ (φ ∘ U) '' standardBall = L.1 \ (φ ∘ U) '' standardBall) :
    L.1 ∩ φ '' standardBall = φ '' (P \ U '' standardBall ∪ U '' Q) ∧
      L.1 \ φ '' standardBall = Lp.1 \ φ '' standardBall := by
  rw [image_comp, image_comp] at hL
  rw [image_comp] at hout
  have hsub : φ '' (U '' standardBall) ⊆ φ '' standardBall := image_mono hU.image_subset
  refine ⟨?_, ?_⟩
  · rw [image_union, image_sdiff hφ, ← hLp, ← hL]
    ext x
    have := Set.ext_iff.1 hout x
    have := @hsub x
    simp only [mem_inter_iff, mem_union, mem_sdiff] at *
    tauto
  · ext x
    have := Set.ext_iff.1 hout x
    have := @hsub x
    simp only [mem_sdiff] at *
    tauto

/-- **The resolutions of the upper and of the lower pair of three strands differ by crossing
relations.** -/
theorem resolution_middle_sub_top_mem [SigmaCompactSpace Sbar] (hV : V.Finite)
    (R : Type*) [CommRing R] (s : Rˣ) (hφ : IsAxisBall o V v φ)
    {Lp L12l L12r L23l L23r : Link V}
    (hLp : Lp.1 ∩ φ '' standardBall = φ '' (threeStrands ∩ standardBall)) {g : ℝ → ℝ}
    (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4))
    (h12 : IsAxisTriple o v (φ ∘ upperPair g) Lp L12l L12r)
    (h23 : IsAxisTriple o v (φ ∘ lowerPair g) Lp L23l L23r) {N : ℕ}
    (hN12 : HasArcsBelow N L12r) (hN23 : HasArcsBelow N L23r) :
    resolution s L12l L12r - resolution s L23l L23r ∈
      Submodule.span R (crossingRelatorsBelow o R s N) := by
  have hU : MapsTo (upperPair g) standardBall standardBall := fun p hp k => by
    obtain ⟨a, b⟩ := hgv (p 2)
    fin_cases k
    · simpa [upperPair] using hp 0
    · simpa [upperPair] using hp 1
    · simp [upperPair, abs_le]
      constructor <;> linarith
  have hW : MapsTo (lowerPair g) standardBall standardBall := fun p hp k => by
    obtain ⟨a, b⟩ := hgv (-p 2)
    fin_cases k
    · simpa [lowerPair] using hp 0
    · simpa [lowerPair] using hp 1
    · simp [lowerPair, abs_le]
      constructor <;> linarith
  -- the contents of the four resolutions
  have hinj := hφ.injective
  obtain ⟨hl12, ol12⟩ := content_of_subball hinj hU hLp h12.inter_left h12.diff_left
  obtain ⟨hr12, or12⟩ := content_of_subball hinj hU hLp h12.inter_right h12.diff_right
  obtain ⟨hl23, ol23⟩ := content_of_subball hinj hW hLp h23.inter_left h23.diff_left
  obtain ⟨hr23, or23⟩ := content_of_subball hinj hW hLp h23.inter_right h23.diff_right
  rw [Middle.upperPair_content hg hgv abs_one] at hl12
  rw [Middle.upperPair_content hg hgv (by simp : |(-1 : ℝ)| = 1)] at hr12
  rw [Middle.lowerPair_content hg hgv abs_one] at hl23
  rw [Middle.lowerPair_content hg hgv (by simp : |(-1 : ℝ)| = 1)] at hr23
  simp only [one_mul, neg_mul, neg_neg] at hl12 hr12 hl23 hr23
  rw [← Middle.image_flipOver_joinedLow] at hl12
  rw [← Middle.image_flipOver_loose] at hr23
  change _ = φ '' Middle.loose at hr12
  change _ = φ '' Middle.joinedLow at hl23
  -- parameters with the two pieces of the crossing
  obtain ⟨n, m, c, a, hP, hin, hdiff, hstrips⟩ :=
    Middle.exists_loose_param hφ hLp hg hgv h12.isAxisBall
  obtain ⟨n', m', c', a', hP', hin', hdiff', hstrips'⟩ :=
    Middle.exists_loose_param_flipOver hφ hLp hg hgv h23.isAxisBall
  have hset : L12r.1 = bandSystemSet c a := Middle.eq_of_inter_eq_of_sdiff_eq
    (hr12.trans hin.symm) (or12.trans hdiff.symm)
  have hset' : L23r.1 = bandSystemSet c' a' := Middle.eq_of_inter_eq_of_sdiff_eq
    (hr23.trans hin'.symm) (or23.trans hdiff'.symm)
  -- the two crossings share the join around the middle strand
  obtain ⟨B, hB, hBout, hrel⟩ := Middle.exists_crossing_relation hV hφ.isLineBall hP hset
    abs_one hstrips hN12 hr12 hl23 (ol23.trans or12.symm) R s
  have hflip : ∀ X : Set (EuclideanSpace ℝ (Fin 3)),
      (φ ∘ Middle.flipOver) '' X = φ '' (Middle.flipOver '' X) := fun X => image_comp _ _ X
  obtain ⟨B', hB', hBout', hrel'⟩ := Middle.exists_crossing_relation hV
    hφ.isLineBall.comp_flipOver (L := L23r) (LA := L12l) hP' hset' (by simp : |(-1 : ℝ)| = 1)
    hstrips' hN23
    (by rw [hflip, hflip, Middle.image_flipOver_standardBall]; exact hr23)
    (by rw [hflip, hflip, Middle.image_flipOver_standardBall]; exact hl12)
    (by rw [hflip, Middle.image_flipOver_standardBall]; exact ol12.trans or23.symm) R s
  rw [hflip, hflip, Middle.image_flipOver_standardBall, Middle.image_flipOver_joinedAround] at hB'
  rw [hflip, Middle.image_flipOver_standardBall] at hBout'
  obtain rfl : B' = B := Subtype.ext (Middle.eq_of_inter_eq_of_sdiff_eq (hB'.trans hB.symm)
    (hBout'.trans ((or23.trans or12.symm).trans hBout.symm)))
  have hmem := Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R)
    (Submodule.sub_mem _ (Submodule.subset_span hrel) (Submodule.subset_span hrel'))
  convert hmem using 1
  have h1 : ((s⁻¹ : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = s := by
    rw [← Units.val_mul]
    simp [pow_two]
  rw [resolution, resolution]
  simp only [smul_sub, smul_smul, h1]
  abel

end Skein.RogerYang.Quantum
