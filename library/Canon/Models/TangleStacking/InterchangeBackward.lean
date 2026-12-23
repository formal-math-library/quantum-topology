import Canon.Models.TangleStacking.InterchangeForward

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A placed point of a factor in the lower half is reached: if every point of the stacking
`T ≫ T'`, with its value `seamBlend f f' n η`, is a value of `G`, then so is every point of `T`
placed by `lowPlace f`. -/
theorem lower_family_preimage {ι : Type*} {G : ι → ℝ × ℝ × ℝ} {T T' TT : RibbonTangle Lab}
    {f f' : ℝ × ℝ → ℝ} {η : ℝ} {nOff : ℕ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f')
    (hTT : T.IsStacking T' TT) (hεT : StraightAt T (4 * η))
    (hrow : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin T.target.length,
      (∀ x, InSeg k x → InSeg (nOff + k) (f (x, h))) ∧
        f ((k : ℝ) - 1 / 4, h) = ((nOff + k : ℕ) : ℝ) - 1 / 4 ∧
        f ((k : ℝ) + 1 / 4, h) = ((nOff + k : ℕ) : ℝ) + 1 / 4)
    (hG : ∀ X, ∃ z, G z = (seamBlend f f' (nOff : ℝ) η ((TT.toFun X).1, (TT.toFun X).2.2),
      (TT.toFun X).2.1, (TT.toFun X).2.2))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ z, G z = lowPlace f (T.toFun W) := by
  have hsub : flagMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, TT.flagsOf c := fun q hq => hTT.1 (Or.inl hq)
  set hT := (T.toFun W).2.2 with hhT
  have hI : hT ∈ Icc (0 : ℝ) 1 := T.mem_Icc W
  rcases le_or_gt hT (1 - 4 * η) with hlow | hhigh
  · obtain ⟨X, hX, -⟩ := exists_labelled_of_placed hsub W
    obtain ⟨z, hz⟩ := hG X
    refine ⟨z, ?_⟩
    rw [hz, hX]
    simp only [lowPlace]
    rw [seamBlend_of_le f f' _ hη (by linarith), show 2 * (hT / 2) = hT by ring]
  · obtain ⟨k, hk⟩ := (inRow_of_high hεT hη2 W hhigh).1
    have hy := (inRow_of_high hεT hη2 W hhigh).2
    obtain ⟨hin, hfl, hfr⟩ := hrow hT hhigh hI.2 k
    set r := seamLow η (hT / 2) with hr
    set g : ℝ → ℝ := fun x => seamBlend f f' (nOff : ℝ) η (x, hT / 2) with hgdef
    have hgx : ∀ x, g x = (1 - r) * f (x, hT) + r * (x + nOff) := fun x => by
      show seamBlend f f' (nOff : ℝ) η (x, hT / 2) = _
      rw [seamBlend_of_le_half f f' _ hη (by linarith [hI.2]) x,
        show 2 * (hT / 2) = hT by ring]
    have hgc : Continuous g :=
      (contDiff_seamBlend hf hf' (nOff : ℝ) η).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcast : ((nOff + k : ℕ) : ℝ) = (nOff : ℝ) + (k : ℕ) := by push_cast; ring
    have hgl : g ((k : ℝ) - 1 / 4) = ((nOff + k : ℕ) : ℝ) - 1 / 4 := by
      rw [hgx, hfl, hcast]
      ring
    have hgr : g ((k : ℝ) + 1 / 4) = ((nOff + k : ℕ) : ℝ) + 1 / 4 := by
      rw [hgx, hfr, hcast]
      ring
    have hv := hin _ hk
    obtain ⟨x₁, hx₁, hgx₁⟩ := intermediate_value_Icc
      (show (k : ℝ) - 1 / 4 ≤ k + 1 / 4 by linarith) hgc.continuousOn
      (show f ((T.toFun W).1, hT) ∈ Icc (g ((k : ℝ) - 1 / 4)) (g ((k : ℝ) + 1 / 4)) by
        rw [hgl, hgr]
        exact hv)
    obtain ⟨W', hW'⟩ := exists_of_high hεT hη2 k hx₁ hhigh hI.2
    obtain ⟨X, hX, -⟩ := exists_labelled_of_placed hsub W'
    obtain ⟨z, hz⟩ := hG X
    refine ⟨z, ?_⟩
    rw [hz, hX, hW']
    simp only [lowPlace]
    rw [hy]
    exact congrArg (fun u => (u, (0 : ℝ), hT / 2)) hgx₁

/-- A placed point of a factor in the upper half is reached: if every point of the stacking
`T' ≫ T`, with its value `seamBlend f f' n η`, is a value of `G`, then so is every point of `T`
placed by `highPlace f'`. -/
theorem upper_family_preimage {ι : Type*} {G : ι → ℝ × ℝ × ℝ} {T T' TT : RibbonTangle Lab}
    {f f' : ℝ × ℝ → ℝ} {η : ℝ} {nOff : ℕ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f')
    (hTT : T'.IsStacking T TT) (hεT : StraightAt T (4 * η))
    (hrow : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin T.source.length,
      (∀ x, InSeg k x → InSeg (nOff + k) (f' (x, h))) ∧
        f' ((k : ℝ) - 1 / 4, h) = ((nOff + k : ℕ) : ℝ) - 1 / 4 ∧
        f' ((k : ℝ) + 1 / 4, h) = ((nOff + k : ℕ) : ℝ) + 1 / 4)
    (hG : ∀ X, ∃ z, G z = (seamBlend f f' (nOff : ℝ) η ((TT.toFun X).1, (TT.toFun X).2.2),
      (TT.toFun X).2.1, (TT.toFun X).2.2))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ z, G z = highPlace f' (T.toFun W) := by
  have hsub : flagMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 + p.2.2) / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, TT.flagsOf c := fun q hq => hTT.1 (Or.inr hq)
  set hT := (T.toFun W).2.2 with hhT
  have hI : hT ∈ Icc (0 : ℝ) 1 := T.mem_Icc W
  rcases le_or_gt (4 * η) hT with hhi | hlo
  · obtain ⟨X, hX, -⟩ := exists_labelled_of_placed hsub W
    obtain ⟨z, hz⟩ := hG X
    refine ⟨z, ?_⟩
    rw [hz, hX]
    simp only [highPlace]
    rw [seamBlend_of_ge f f' _ hη (by linarith), show 2 * ((1 + hT) / 2) - 1 = hT by ring]
  · obtain ⟨k, hk⟩ := (inRow_of_low hεT hη2 W hlo).1
    have hy := (inRow_of_low hεT hη2 W hlo).2
    obtain ⟨hin, hfl, hfr⟩ := hrow hT hI.1 hlo k
    set r := seamHigh η ((1 + hT) / 2) with hr
    set g : ℝ → ℝ := fun x => seamBlend f f' (nOff : ℝ) η (x, (1 + hT) / 2) with hgdef
    have hgx : ∀ x, g x = (1 - r) * f' (x, hT) + r * (x + nOff) := fun x => by
      show seamBlend f f' (nOff : ℝ) η (x, (1 + hT) / 2) = _
      rw [seamBlend_of_half_le f f' _ hη (by linarith [hI.1]) x,
        show 2 * ((1 + hT) / 2) - 1 = hT by ring]
    have hgc : Continuous g :=
      (contDiff_seamBlend hf hf' (nOff : ℝ) η).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcast : ((nOff + k : ℕ) : ℝ) = (nOff : ℝ) + (k : ℕ) := by push_cast; ring
    have hgl : g ((k : ℝ) - 1 / 4) = ((nOff + k : ℕ) : ℝ) - 1 / 4 := by
      rw [hgx, hfl, hcast]
      ring
    have hgr : g ((k : ℝ) + 1 / 4) = ((nOff + k : ℕ) : ℝ) + 1 / 4 := by
      rw [hgx, hfr, hcast]
      ring
    have hv := hin _ hk
    obtain ⟨x₁, hx₁, hgx₁⟩ := intermediate_value_Icc
      (show (k : ℝ) - 1 / 4 ≤ k + 1 / 4 by linarith) hgc.continuousOn
      (show f' ((T.toFun W).1, hT) ∈ Icc (g ((k : ℝ) - 1 / 4)) (g ((k : ℝ) + 1 / 4)) by
        rw [hgl, hgr]
        exact hv)
    obtain ⟨W', hW'⟩ := exists_of_low hεT hη2 k hx₁ hI.1 hlo
    obtain ⟨X, hX, -⟩ := exists_labelled_of_placed hsub W'
    obtain ⟨z, hz⟩ := hG X
    refine ⟨z, ?_⟩
    rw [hz, hX, hW']
    simp only [highPlace]
    rw [hy]
    exact congrArg (fun u => (u, (0 : ℝ), (1 + hT) / 2)) hgx₁

/-- The level map of the interchange law reaches every point of the stacking of the two
juxtapositions from a point of the juxtaposition of the two stackings. -/
theorem interchange_points_backward {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {gAB gA'B' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < gAB (A.toFun x).2.2)
    (hs₂ : ∀ x, gAB (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hs₁' : ∀ x, f₁' ((A'.toFun x).1, (A'.toFun x).2.2) < gA'B' (A'.toFun x).2.2)
    (hs₂' : ∀ x, gA'B' (B'.toFun x).2.2 < f₂' ((B'.toFun x).1, (B'.toFun x).2.2))
    (hABa : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B'a : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (hA : A.target = A'.source) (hABt : AB.target = A.target ++ B.target)
    (hA'B's : A'B'.source = A'.source ++ B'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (hεAB : StraightAt AB (4 * η)) (hεA'B' : StraightAt A'B' (4 * η))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2)) :
    ∀ x', ∃ x, L.toFun x' = levelMap φ (R.toFun x) := by
  have hLG := isAssembledFrom_of_isStacking_juxt hABa hA'B'a hL
  have hlenA : A'.source.length = A.target.length := by rw [hA]
  have rowHigh := fun h (hh : 1 - 4 * η < h) (h1 : h ≤ 1) =>
    juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1
  have rowLow := fun h (h0 : 0 ≤ h) (hh : h < 4 * η) =>
    juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh
  have hGA : ∀ X, ∃ z, levelMap φ (R.toFun z) = (seamBlend f₁ f₁' ((0 : ℕ) : ℝ) η
      ((AA'.toFun X).1, (AA'.toFun X).2.2), (AA'.toFun X).2.1, (AA'.toFun X).2.2) := fun X => by
    obtain ⟨z, hz, -⟩ := exists_labelled_of_placed (fun q hq => hRa.1 (Or.inl hq)) X
    refine ⟨z, ?_⟩
    rw [hz]
    simp only [levelMap, Nat.cast_zero]
    rw [eA X]
  have hGB : ∀ Y, ∃ z, levelMap φ (R.toFun z) = (seamBlend f₂ f₂' (A.target.length : ℝ) η
      ((BB'.toFun Y).1, (BB'.toFun Y).2.2), (BB'.toFun Y).2.1, (BB'.toFun Y).2.2) := fun Y => by
    obtain ⟨z, hz, -⟩ := exists_labelled_of_placed (fun q hq => hRa.1 (Or.inr hq)) Y
    refine ⟨z, ?_⟩
    rw [hz]
    simp only [levelMap]
    rw [eB Y]
  intro z'
  rcases const_mem_of_isAssembledFrom hLG z' with (hc | hc) | (hc | hc)
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image hc
    obtain ⟨z, hz⟩ := lower_family_preimage (G := fun z => levelMap φ (R.toFun z)) (nOff := 0)
      hη hη2 hf₁ hf₁' hAA' hεA (fun h hh h1 k => by
        obtain ⟨a, b, c⟩ := (rowHigh h hh h1).1 k
        simp only [zero_add]
        exact ⟨a, b, c⟩) hGA W
    exact ⟨z, hW.trans hz.symm⟩
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image hc
    obtain ⟨z, hz⟩ := lower_family_preimage (G := fun z => levelMap φ (R.toFun z))
      (nOff := A.target.length) hη hη2 hf₂ hf₂' hBB' hεB
      (fun h hh h1 k => (rowHigh h hh h1).2 k) hGB W
    exact ⟨z, hW.trans hz.symm⟩
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image hc
    obtain ⟨z, hz⟩ := upper_family_preimage (G := fun z => levelMap φ (R.toFun z)) (nOff := 0)
      hη hη2 hf₁ hf₁' hAA' hεA' (fun h h0 hh k => by
        obtain ⟨a, b, c⟩ := (rowLow h h0 hh).1 k
        simp only [zero_add]
        exact ⟨a, b, c⟩) hGA W
    exact ⟨z, hW.trans hz.symm⟩
  · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image hc
    obtain ⟨z, hz⟩ := upper_family_preimage (G := fun z => levelMap φ (R.toFun z))
      (nOff := A.target.length) hη hη2 hf₂ hf₂' hBB' hεB' (fun h h0 hh k => by
        have := (rowLow h h0 hh).2 k
        rw [hlenA] at this
        exact this) hGB W
    exact ⟨z, hW.trans hz.symm⟩

end TangleStacking
