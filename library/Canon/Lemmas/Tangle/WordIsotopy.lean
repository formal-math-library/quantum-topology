import Canon.Lemmas.Tangle.BandAssembly
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.BoardNumber
import Canon.Lemmas.Tangle.CollaredFamily
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Isotopic tangle diagrams have words with one morphism

Two framed tangles in the blackboard framing, vertical near their end points, whose diagrams
have words, and which are isotopic with free ends, have words that give the same morphism of the
presented ribbon category (`FramedTangleB.FreeEndIsotopic.ofWord_eq`).

The isotopy is first brought into a normal form. The box of the first framed tangle is rescaled
to the box of the second, and a horizontal shear turns the isotopy with free ends into a smooth
family of framed tangles with fixed end points; rescalings, shears and changes of
parametrisation keep the word, the blackboard framing and the vertical ends. Along the family
the blackboard numbers of the two ends agree. The family of the underlying tangles is then given
collars and put in general position with respect to the height, and the words of the two ends
of such a family give one morphism.
-/

open Set Filter CategoryTheory Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- Two paths along the same slabs, not none, have the same source and the same target. -/
private theorem isPath_eq_of_ne_nil {S : Sig} {X Y X' Y' : List S.Label}
    {W : List (Slab S)} (h : IsPath X W Y) (h' : IsPath X' W Y') (hW : W ≠ []) :
    X = X' ∧ Y = Y' := by
  cases W with
  | nil => exact absurd rfl hW
  | cons s W =>
    have e : X = X' := h.1.trans h'.1.symm
    subst e
    exact ⟨rfl, RibbonCat.isPath_tgt_unique h h'⟩

/-- A horizontal shear keeps the blackboard framing. -/
private theorem isBlackboard_xShear {T : FramedTangleB a c} (hT : T.IsBlackboard)
    {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ T.width) : (T.xShear χ hχ).IsBlackboard := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · rw [FramedTangleB.xShear_arcFrame, hT.1 i t ht]
    exact xShearVec_zero_neg_one_zero _ _
  · rw [FramedTangleB.xShear_circleFrame, hT.2 j t]
    exact xShearVec_zero_neg_one_zero _ _

/-- **Isotopic diagrams have words with one morphism.**  Two framed tangles in the blackboard
framing, vertical near their end points, that are isotopic with free ends: their words give the
same morphism of the ribbon category. -/
theorem _root_.FramedTangleB.FreeEndIsotopic.ofWord_eq {T T' : FramedTangleB a c}
    (hiso : T.FreeEndIsotopic T') (hT : T.IsBlackboard) (hT' : T'.IsBlackboard)
    (hv : T.toTangleB.HasVerticalEnds) (hv' : T'.toTangleB.HasVerticalEnds)
    {W W' : List (Slab RibbonCat.sig)} (hW : T.toTangleB.IsMorseWord W)
    (hW' : T'.toTangleB.IsMorseWord W') {v w : List Bool} (hp : IsPath v W w)
    (hp' : IsPath v W' w) : RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp' := by
  -- the box of `T` is rescaled to the box of `T'`
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.width_pos T.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.height_pos T.height_pos)
  have hf0 : (fun x : ℝ => T'.width / T.width * x) 0 = 0 := mul_zero _
  have hg0 : (fun x : ℝ => T'.height / T.height * x) 0 = 0 := mul_zero _
  have hw₂ : (T.rescale _ _ hf hg hf0 hg0).width = T'.width :=
    div_mul_cancel₀ _ T.width_pos.ne'
  have hh₂ : (T.rescale _ _ hf hg hf0 hg0).height = T'.height :=
    div_mul_cancel₀ _ T.height_pos.ne'
  have hb₂ : (T.rescale _ _ hf hg hf0 hg0).IsBlackboard :=
    (FramedTangleB.isRescaling_rescale T hf hg hf0 hg0).isBlackboard hT
  have hv₂ : (T.rescale _ _ hf hg hf0 hg0).toTangleB.HasVerticalEnds := hv.rescale hf hg hf0 hg0
  have hW₂ : (T.rescale _ _ hf hg hf0 hg0).toTangleB.IsMorseWord W := hW.rescale hf hg hf0 hg0
  -- a horizontal shear stops the end points
  obtain ⟨χ, hχ, hlo, hhi, F, hF, hE, h0, h1⟩ :=
    ((T.isotopic_rescale hf hg hf0 hg0).freeEndIsotopic.symm.trans
      hiso).exists_xShear_fixedEndIsotopic hw₂ hh₂
  have hp₂ : 0 < (T.rescale _ _ hf hg hf0 hg0).height :=
    (T.rescale _ _ hf hg hf0 hg0).height_pos
  have hv₃ := hv₂.xShear hχ (δ := (T.rescale _ _ hf hg hf0 hg0).height / 3) (by linarith) hlo
    (fun x z hz => hhi x z (by linarith))
  -- the two ends of the family with fixed end points
  have hb0 : (F 0).IsBlackboard := h0.isBlackboard (isBlackboard_xShear hb₂ hχ)
  have hb1 : (F 1).IsBlackboard := h1.symm.isBlackboard hT'
  have hv0 : (F 0).toTangleB.HasVerticalEnds := h0.toTangleB.hasVerticalEnds hv₃
  have hv1 : (F 1).toTangleB.HasVerticalEnds := h1.symm.toTangleB.hasVerticalEnds hv'
  have hW0 : (F 0).toTangleB.IsMorseWord W :=
    (hW₂.xShear hχ).of_orientedCarrier_eq h0.toTangleB.width_eq h0.toTangleB.height_eq
      h0.toTangleB.orientedCarrier_eq.symm
  have hW1 : (F 1).toTangleB.IsMorseWord W' :=
    hW'.of_orientedCarrier_eq h1.toTangleB.width_eq.symm h1.toTangleB.height_eq.symm
      h1.toTangleB.orientedCarrier_eq
  have hbn := boardNumber_eq_of_framed_family hF hE hb0 hb1
  -- collars, then general position with respect to the height
  obtain ⟨G₁, hG₁, hG₁E, hG₁0, hG₁1, η, ζ, hcol⟩ :=
    exists_isCollared_family hF.toTangleB hE hv0 hv1
  have e0 : G₁ 0 = (F 0).toTangleB := hG₁0 0 le_rfl
  have e1 : G₁ 1 = (F 1).toTangleB := hG₁1 1 le_rfl
  obtain ⟨G, hG, hGE, hG0, hG1, ⟨η', ζ', hcol'⟩, hm0, hm1, hgen⟩ :=
    exists_morse_generic_family hG₁ hG₁E hcol (fun u hu => (hG₁0 u hu).trans e0.symm)
      (fun u hu => (hG₁1 u hu).trans e1.symm)
      (IsMorseWord.isMorseAt (w := W) (by rw [e0]; exact hW0))
      (IsMorseWord.isMorseAt (w := W') (by rw [e1]; exact hW1))
  have g0 : G 0 = (F 0).toTangleB := hG0.trans e0
  have g1 : G 1 = (F 1).toTangleB := hG1.trans e1
  have hWG0 : (G 0).IsMorseWord W := by rw [g0]; exact hW0
  have hWG1 : (G 1).IsMorseWord W' := by rw [g1]; exact hW1
  -- the words of the two ends are paths between the same sign words
  have hq : IsPath (G 0).botWord W (G 0).topWord := hWG0.isPath
  have hq' : IsPath (G 0).botWord W' (G 0).topWord := by
    rw [(hG.endsMatch 1).botWord_eq, (hG.endsMatch 1).topWord_eq]
    exact hWG1.isPath
  have key := ofWord_eq_of_generic_family hG hGE hcol' hgen hm0 hm1
    (fun κ => by rw [g0, g1]; exact hbn κ) hWG0 hWG1 hq hq'
  by_cases hne : W = [] ∧ W' = []
  · obtain ⟨rfl, rfl⟩ := hne
    rfl
  · have hvw : v = (G 0).botWord ∧ w = (G 0).topWord := by
      by_cases hW₀ : W = []
      · exact isPath_eq_of_ne_nil hp' hq' fun h => hne ⟨hW₀, h⟩
      · exact isPath_eq_of_ne_nil hp hq hW₀
    obtain ⟨rfl, rfl⟩ := hvw
    exact key

end TangleB
