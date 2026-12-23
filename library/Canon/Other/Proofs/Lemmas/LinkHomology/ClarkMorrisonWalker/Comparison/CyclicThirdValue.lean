import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CyclicRows
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CyclicNormalWeight
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CappedPairStacks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerStacks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SaddleRelations

/-!
# Third moves with a disoriented isotopy layer and a cyclic triangle

Let the layer of the isotopy be disoriented and the strands run round the triangle. Colour the
oriented states by the inside of the triangle, so that only its small circle is true. The rows
and the chain rule at the state disoriented at the second corner alone then tie the component
between the oriented states to the value of the normalised component between saddles, in which
two seams close, and show that it is worth one.

## Main results

* `ClarkMorrisonWalker.homColour_eq_one_of_three_of_cyclic`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair)
open Triangle (ofThree)
open Sum DisorientedSurface

variable {D D' : LinkDiagram} {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {M : ReidemeisterThreeData D D'}

/-- The colours of the inside differ on the two sides of the corners after the slide. -/
private theorem innerColour_slid_ne (j : Fin 3) :
    innerColour M.threeFrame M.slidCorners₃ M.slidBase
        (inl ((ofThree M).position (M.corner j), 0)) ≠
      innerColour M.threeFrame M.slidCorners₃ M.slidBase
        (inl ((ofThree M).position (M.corner j), 2)) := by
  have := innerColour_ne (F := M.threeFrame) (v := M.slidCorners₃) (base := M.slidBase)
    (Equiv.swap 0 1 j)
  rwa [M.slidCorners₃_apply, Equiv.swap_apply_self] at this

/-- The four values give one. -/
private theorem eq_one_of_values {a c V Vx r c₀ q q' P P' : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hq : q = Complex.I * q') (hP : P = Complex.I * P') (h₁ : r * q = -(a * -Complex.I))
    (h₂ : c₀ * (P * (c * -Complex.I)) = a * c)
    (h₃ : a * -Complex.I * Vx + r * (q * Vx + q' * V) = c₀ * P') : V = 1 := by
  have e₁ : r * q' = a := mul_left_cancel₀ Complex.I_ne_zero (by
    linear_combination h₁ - r * hq)
  have e₂ : a * V = c₀ * P' := by linear_combination h₃ - Vx * h₁ - V * e₁
  refine mul_left_cancel₀ (mul_ne_zero ha hc) ?_
  linear_combination c * e₂ + h₂ + c₀ * c * P' * Complex.I_mul_I + c * c₀ * Complex.I * hP

/-- **A third move with a disoriented isotopy layer and a positive first corner is worth one** at
the oriented states. -/
theorem homColour_eq_one_of_three_of_cyclic (hc : D.isPositive M.crossingC = true)
    (hA : D.isPositive M.crossingA = true)
    (hφ : Triangle.CarriesInclusions GaussianInt gaussianUnitI M φ) {a : StateLayer D 0}
    {a' : StateLayer D' 0} (ha : IsOrientedState D a.1) (ha' : IsOrientedState D' a'.1) :
    haveI := ha.isEmpty_mark
    haveI := ha'.isEmpty_mark
    homColour (X := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩)
      (Y := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩) (fun _ => false) (fun _ => false)
      (φ.f 0 a a') = 1 := by
  obtain ⟨O, hO0⟩ := a
  obtain ⟨O₁, hO1⟩ := a'
  change IsOrientedState D O at ha
  change IsOrientedState D' O₁ at ha'
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  set p := (ofThree M).position
  obtain ⟨hE, hEO⟩ := isDisorientedAt_erase_crossingB hc hA ha
  generalize O.erase M.crossingB = E at hE hEO
  subst hEO
  obtain ⟨hdS, hdO, hdN, hdT⟩ := cyclic_disoriented hc hA hE
  obtain ⟨hdS', hdN', hdT'⟩ := cyclic_disoriented_image hc hA hE
  obtain ⟨hst, htog⟩ := cyclic_isStraight hc hA hE
  obtain rfl : O₁ = (insert M.crossingA E).image p := ha'.eq hdS'
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  have : IsEmpty (StateMark D (insert M.crossingB E)) := ha.isEmpty_mark
  have : IsEmpty (StateMark D' ((insert M.crossingA E).image p)) := ha'.isEmpty_mark
  have : IsEmpty (StateMark D' ((insert M.crossingA E).image (finCongr M.numCrossings_eq))) :=
    ha'.isEmpty_mark
  -- the colours and the rows
  obtain ⟨hP₀, hP₁, -⟩ := ReidemeisterThreeData.isFramedPair_of_isStraight hst
  rw [htog] at hP₀
  have hF := cyclic_forward_eq hc hA hE
  have hk := hP₁.lower.isColoured_innerColour hF
  have hk' := hP₁.upper.isColoured_innerColour hF
  obtain ⟨g, g', hg, hg', hgd, hcar⟩ := hφ
  obtain ⟨r, f, hf, hfu, hgf⟩ : ∃ (c : GaussianInt)
      (f : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
        (disorientedSmoothing D (insert M.crossingB E))),
      IsMinimalSeamSurface id (ofThree M).corners (ofThree M).keepOuter (insert M.crossingA E)
        (insert M.crossingB E) f ∧
      ∃ hf : f.IsUndotted, g (insert M.crossingA E) (insert M.crossingB E) =
        c • UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D (insert M.crossingA E),
            stateShift D (insert M.crossingA E)⟩)
          (Y := ⟨disorientedSmoothing D (insert M.crossingB E),
            stateShift D (insert M.crossingB E)⟩) f hf := by
    rw [← htog]
    exact exists_retractEntry hg hst
  obtain ⟨c₀, f₀, hf₀, hf₀u, hgf₀⟩ : ∃ (c : GaussianInt)
      (f : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
        (disorientedSmoothing D' ((insert M.crossingA E).image p))),
      IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter
        (insert M.crossingA E) ((insert M.crossingA E).image p) f ∧
      ∃ hf : f.IsUndotted, g' (insert M.crossingA E) ((insert M.crossingA E).image p) =
        c • UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D (insert M.crossingA E),
            stateShift D (insert M.crossingA E)⟩)
          (Y := ⟨disorientedSmoothing D' ((insert M.crossingA E).image p),
            stateShift D' ((insert M.crossingA E).image p)⟩) f hf := by
    rcases hg' _ _ (.inr hst) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
    · rw [Triangle.IsSlideEntry, if_neg fun h => absurd (of_decide_eq_true h.1)
        (of_decide_eq_false hst.1), if_pos ⟨hst, .inl rfl⟩] at hf
      exact ⟨c, f, hf.2, hfu, hx⟩
    · exact ⟨0, _, M.isMinimalSeamSurface_slide hP₁, isUndotted_ofLinks _ _,
        hx.trans (zero_smul _ _).symm⟩
  have eqB := cyclicBigon_eq hc hA hE hg hgd hgf
  have eqR := cyclicRow_eq hc hA hE hg hg' (fun X C' hX => carried_row hgd hcar hX C') hgf₀
  have eqC := cyclicChain_eq hc hA hE hg hg' φ hcar hgf hgf₀
  obtain ⟨mf, hmf, -, -, -, rfl, -⟩ := hf
  obtain ⟨mf₀, hmf₀, -, -, -, rfl, -⟩ := hf₀
  -- the states of the saddles
  set γ := innerColour M.threeFrame M.corners₃ M.triangleBase
  set γ' := innerColour M.threeFrame M.slidCorners₃ M.slidBase
  have hne : ∀ j, γ (inl (M.corner j, 0)) ≠ γ (inl (M.corner j, 2)) := fun j => innerColour_ne j
  have hAO : M.crossingA ∉ insert M.crossingB E := by
    simp [hab, (cyclic_notMem hc hA hE).1]
  have hdA : ∀ z, IsDisorientedAt D (insert M.crossingA (insert M.crossingB E)) z ↔
      z = M.crossingA := fun z => by
    have h₁ := isDisorientedAt_insert_iff hAO z
    have h₂ := hdO z
    tauto
  have hdT'' : ∀ y, IsDisorientedAt D'
      ((insert M.crossingC (insert M.crossingA E)).image p) y ↔ y = p M.crossingC := fun y => by
    obtain ⟨z, rfl⟩ := p.surjective y
    exact (hdT' z).trans p.injective.eq_iff.symm
  have hdN'' : ∀ y, IsDisorientedAt D' ((insert M.crossingC E).image p) y ↔
      y = p M.crossingA ∨ y = p M.crossingC := fun y => by
    obtain ⟨z, rfl⟩ := p.surjective y
    exact (hdN' z).trans (or_congr p.injective.eq_iff.symm p.injective.eq_iff.symm)
  -- two colourings above the stacks
  have spL : ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingB E) E)
      (samePoint D)).stack (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E
      (insert M.crossingA E)) (samePoint D))).SpansFromBelow :=
    spansFromBelow_saddle.stack spansFromBelow_saddle
  have cL : ((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingB E) E)
      (samePoint D)).stack (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) E
      (insert M.crossingA E)) (samePoint D))).IsColouredBy
      (stateColour γ (insert M.crossingB E)) (stateColour γ (insert M.crossingA E)) :=
    ((hasWeight_saddle_of_ne hk (fun z hz => by
        obtain rfl := (hE z).1 (hz.resolve_left (hdO z)); exact hne 1)
      (c := M.crossingB) fun z => by simp [hdO z, hE]).stack_crossings isCapped_crossingMate
      (hasWeight_saddle_of_ne hk (fun z hz => by
        rcases hz.elim (fun h => .inr ((hE z).1 h)) (hdS z).1 with rfl | rfl
        exacts [hne 0, hne 1])
      (c := M.crossingA) fun z => by
        rw [hE, hdS]
        rcases em (z = M.crossingA) with rfl | hz <;> simp_all) spL.spans).isColouredBy
  -- values
  have vB := scalar_eq_of_bigon hk hdO (hne 0) (hne 1) hE hdA eqB
    fun V => hP₀.sum_seamedColour_stack_inner (hm := hmf) (M.keepOuter_iff hP₀) hF hdO cL spL V
  have vR := scalar_mul_eq_of_row (k := γ) hk' (innerColour_slid_ne 2) hdS' hdT'' eqR
    (seamedColour_cappedPair_stack hk hk'
      (by rintro _ (rfl | rfl); exacts [hne 1, hne 2])
      (by rintro _ (rfl | rfl); exacts [innerColour_slid_ne 0, innerColour_slid_ne 2])
      hbc (p.injective.ne hac) hdO hE hdN hdN'' hdT'' hdS'
      (hasWeight_normal_cyclic hc hA hE) (isUndotted_ofLinks _ _)
      (spansFromBelow_normal_cyclic hc hA hE) (mate_normal_cyclic hc hA _ _)
      (mate_normal_cyclic_image hc hA _ _))
    fun V => hP₁.sum_seamedColour_stack_inner (hm := hmf₀) (M.slideOuter_iff hP₁) hF hdS' cL spL V
  have vC := values_of_chain hk hdO (hne 1) hE eqC
    (homColour_comp_sum_edgeMap_eq_zero hdS' _ (fun Y => mapEntry φ E Y) _)
    (homColour_sum_edgeMap_comp_eq_zero hk hdO (hne 1) hE (fun X hX hEX => by
      obtain ⟨-, hXS, hXO, hXN⟩ := Finset.mem_filter.1 hX
      obtain ⟨z, hz, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hEX.1, hEX.2.symm⟩
      have hzA : z ≠ M.crossingA := fun e => hXS (e ▸ rfl)
      have hzB : z ≠ M.crossingB := fun e => hXO (e ▸ rfl)
      have hzC : z ≠ M.crossingC := fun e => hXN (e ▸ rfl)
      have hzX : IsDisorientedAt D (insert z E) z := by
        by_contra hd
        exact (isDisorientedAt_insert_iff hz z).1 (iff_of_false (mt (hE z).1 hzB) hd) rfl
      refine ⟨(⟨z, hzX⟩, true), fun t => innerColour_of_forall_ne fun j e => ?_⟩
      change M.corner j = z at e
      fin_cases j
      exacts [hzA e.symm, hzB e.symm, hzC e.symm])
      (fun X => mapEntry φ X ((insert M.crossingA E).image p)) _)
    fun V => hP₀.sum_seamedColour_stack_inner (hm := hmf) (M.keepOuter_iff hP₀) hF hdO cL spL V
  have hmark : ∀ {D₁ : LinkDiagram} {k₁ : PointColouring D₁} {X : Finset (Fin D₁.numCrossings)}
      {z} (hz : IsDisorientedAt D₁ X z), markSign k₁ hz ≠ 0 := fun hz => by
    unfold markSign fringeSign; split <;> norm_num
  exact (congrArg _ (EmptyMovie.mapEntry_eq hO0 hO1).symm).trans (eq_one_of_values (hmark _)
    (hmark _)
    (hP₀.seamedColour_stack_inner (hm := hmf) (M.keepOuter_iff hP₀) hF hdO _)
    (hP₁.seamedColour_stack_inner (hm := hmf₀) (M.slideOuter_iff hP₁) hF hdS' _) vB vR vC)

end Canon.ClarkMorrisonWalker

end
