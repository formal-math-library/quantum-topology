import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.AgreeingSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler

/-!
# Values of surfaces that agree over a disc

Let two surfaces agree over the closed disc of a column of each over the whole time, one of them
fine, and let pairs of cuts of the columns have the same rim and fillings of the disc at both
ends. Then both surfaces have as value the map given by one map over the disc, whose degree is
the Euler characteristic shifted by the signs over the disc.

## Main results

* `LinkCobordism.AgreeOn.exists_value`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.AgreeOn

open CategoryTheory BarNatan LinkHomology

/-- Composites of matching maps between brackets of matching codes match. -/
private theorem comp_heq {n n' : ℕ} {A B C : VirtualTangleDiagram n}
    {A' B' C' : VirtualTangleDiagram n'} {hA : A.IsPlanar} {hB : B.IsPlanar} {hC : C.IsPlanar}
    {hA' : A'.IsPlanar} {hB' : B'.IsPlanar} {hC' : C'.IsPlanar}
    {f : A.bracket ℤ hA ⟶ B.bracket ℤ hB} {g : B.bracket ℤ hB ⟶ C.bracket ℤ hC}
    {f' : A'.bracket ℤ hA' ⟶ B'.bracket ℤ hB'} {g' : B'.bracket ℤ hB' ⟶ C'.bracket ℤ hC'}
    (hn : n = n') (h₁ : HEq A A') (h₂ : HEq B B') (h₃ : HEq C C') (hf : HEq f f')
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hn
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rw [eq_of_heq hf, eq_of_heq hg]

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c : ℝ × ℝ} {r : ℝ} {X Y X' Y' : DrawnDiagram}
  (h : AgreeOn T T' (roundDisc c r) (Icc 0 1)) (hT : T.IsFine) (hcol : T.IsColumn c r 0 1)
  (hcol' : T'.IsColumn c r 0 1) (hX : T.IsSliceAt 0 X.link) (hY : T.IsSliceAt 1 Y.link)
  (hX' : T'.IsSliceAt 0 X'.link) (hY' : T'.IsSliceAt 1 Y'.link)

include h hT hcol hcol' hX hY hX' hY'

/-- **The value of a surface over a disc.** Both surfaces have as value the map of one map over
the disc, of the degree of the surface. -/
theorem exists_value (K : T.ColumnCut c r 0 1 X.drawing Y.drawing)
    (K' : T'.ColumnCut c r 0 1 X'.drawing Y'.drawing)
    (hrim : HEq (K.hole K.discHole) (K'.hole K'.discHole))
    (hfill : (K.placedFilling K.discHole).Same (K'.placedFilling K'.discHole))
    (hfill' : (K.placedFilling' K.discHole).Same (K'.placedFilling' K'.discHole)) :
    ∃ (f : K.discBracket ⟶ K.discBracket') (f' : K'.discBracket ⟶ K'.discBracket') (χ : ℤ),
      HEq f f' ∧ HasEulerChar (T.below 1) χ ∧ IsHomogeneousMap (χ + K.signShift) f ∧
        T.HasValue 0 X 1 Y (K.map f) ∧ T'.HasValue 0 X' 1 Y' (K'.map f') := by
  have hn : K.numEnds K.discHole = K'.numEnds K'.discHole := hfill.1
  let S₀ := K.start hcol hX
  let S₀' := K'.start hcol' hX'
  have hS₀ : S₀.discFilling.Same S₀'.discFilling := ⟨hn, hfill.2⟩
  suffices key : ∀ τ, Relation.TransGen (T.IsInnerStep c r) 0 τ →
      ∀ {W W' : DrawnDiagram} (S : K.Section τ W) (S' : K'.Section τ W'),
      S.discFilling.Same S'.discFilling →
      ∃ (f : S₀.discBracket ⟶ S.discBracket) (f' : S₀'.discBracket ⟶ S'.discBracket) (χ : ℤ),
        HEq f f' ∧ HasEulerChar (T.below τ) χ ∧
        IsHomogeneousMap
          (χ + ((K.tangle K.discHole).signSum - (S.tangle K.discHole).signSum)) f ∧
        T.HasValue 0 X τ W (S₀.map S f) ∧ T'.HasValue 0 X' τ W' (S₀'.map S' f') from
    key 1 (hT.exists_innerSteps hcol) (K.finish hcol hY) (K'.finish hcol' hY') ⟨hn, hfill'.2⟩
  intro τ hτ
  induction hτ with
  | single hstep =>
    intro W W' S S' hS
    obtain ⟨c', r', d, hel, hin, hgen⟩ := hstep
    obtain ⟨f, f', hff, hdeg, hv, hv'⟩ := h.exists_step hcol hcol' hX hX' hn hrim S₀ S S₀' S' hS₀ hS
      hel hin fun J => hgen S₀.isSliceAt S.isSliceAt J
    exact ⟨f, f', d, hff, by simpa using hel.hasEulerChar_below hT (hasEulerChar_below_zero T), hdeg,
      hv, hv'⟩
  | @tail u v _ hstep ih =>
    intro W W' S S' hS
    obtain ⟨c', r', d, hel, hin, hgen⟩ := hstep
    have hu := hel.subset (left_mem_Icc.2 hel.lt.le)
    have hel' := h.isElementaryColumn hcol' hin hel
    obtain ⟨V, hV⟩ := exists_drawnDiagram hu hel.generic_start
    obtain ⟨V', hV'⟩ := exists_drawnDiagram hu hel'.generic_start
    obtain ⟨U⟩ := K.exists_section hcol hX hu hV hel.generic_start
    obtain ⟨U', hU⟩ := h.exists_section hcol hcol' hX hX' hn hrim U hV'
    obtain ⟨f, f', χ, hff, hχ, hdeg, hv, hv'⟩ := ih U U' hU
    obtain ⟨g, g', hgg, hdeg', hw, hw'⟩ := h.exists_step hcol hcol' hX hX' hn hrim U S U' S' hU hS
      hel hin fun J => hgen U.isSliceAt S.isSliceAt J
    refine ⟨f ≫ g, f' ≫ g', χ + d, comp_heq hn hfill.2.1 hU.2.1 hS.2.1 hff hgg,
      hel.hasEulerChar_below hT hχ, ?_, ?_, ?_⟩
    · convert hdeg.comp hdeg' using 1
      ring
    · rw [← ColumnCut.Section.map_comp S₀ U S]
      exact hv.trans hw
    · rw [← ColumnCut.Section.map_comp S₀' U' S']
      exact hv'.trans hw'

end Canon.LinkCobordism.AgreeOn

end
