import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StraightWeights

/-!
# Third moves with a disoriented isotopy layer at straight oriented states

Let the layer of the isotopy be disoriented and the oriented state straight. The rows of a map
that carries the inclusions tie the component between the oriented states to that at the normal
state, by saddles into the state with all three corners changed. Followed back to the oriented
state after the slide and read at canonical colours, they show that the component is worth one.

## Main results

* `ClarkMorrisonWalker.slideScalar_eq_one_of_straight`;
* `ClarkMorrisonWalker.homColour_eq_one_of_three_of_straight`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Pair)
open Triangle (ofThree)
open Sum DisorientedSurface

/-- Two relations whose composites have values in the ratios `1` and `-i` up to opposite signs
fix the scalar of the first. -/
theorem scalar_eq_one_of_values {X Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Z.smoothing.Mark] {P₁ P₂ Q₁ Q₂ : X ⟶ Z}
    {cO δ γ : GaussianInt} (h₁ : (δ * cO) • P₁ = -(γ • Q₁)) (h₂ : δ • P₂ = γ • Q₂)
    {x : X.smoothing.Circle → Bool} {z : Z.smoothing.Circle → Bool} {u v ε : ℂ}
    (hu : u ≠ 0) (hε : ε ≠ 0) (hδ : GaussianInt.toComplex δ ≠ 0)
    (hP₁ : homColour x z P₁ = u) (hP₂ : homColour x z P₂ = -ε * (-Complex.I * u))
    (hQ₁ : homColour x z Q₁ = v) (hQ₂ : homColour x z Q₂ = ε * (-Complex.I * v)) :
    GaussianInt.toComplex cO = 1 := by
  have v₁ := congrArg (homColour x z) h₁
  have v₂ := congrArg (homColour x z) h₂
  simp only [map_neg, homColour_smul, hP₁, hP₂, hQ₁, hQ₂, map_mul] at v₁ v₂
  have huv : GaussianInt.toComplex δ * u + GaussianInt.toComplex γ * v = 0 := by
    refine (mul_eq_zero.1 (?_ : ε * Complex.I * _ = 0)).resolve_left
      (mul_ne_zero hε Complex.I_ne_zero)
    linear_combination v₂
  refine mul_right_cancel₀ (mul_ne_zero hδ hu) ?_
  rw [one_mul]
  linear_combination v₁ - huv

/-- Two surfaces at the head of a composite stack. -/
theorem ofSurface_comp_comp {X Y Y' Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    {f : DisorientedSurface X.smoothing Y.smoothing} (hf : f.IsUndotted)
    {g : DisorientedSurface Y.smoothing Y'.smoothing} (hg : g.IsUndotted) (q : Y' ⟶ Z) :
    UndottedDisorientedCob.ofSurface f hf ≫ UndottedDisorientedCob.ofSurface g hg ≫ q =
      UndottedDisorientedCob.ofSurface (f.stack g) (hf.stack hg) ≫ q := by
  rw [← Category.assoc, ofSurface_comp_ofSurface]

/-- The value of a composite equal to one surface. -/
theorem homColour_eq_of_eq {X Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Z.smoothing.Mark] {q : X ⟶ Z}
    {f : DisorientedSurface X.smoothing Z.smoothing} {hf : f.IsUndotted}
    (h : q = UndottedDisorientedCob.ofSurface f hf) {x : X.smoothing.Circle → Bool}
    {z : Z.smoothing.Circle → Bool} {c : ℂ} (hv : f.seamedColour x z = c) :
    homColour x z q = c := by
  rw [h, homColour_ofSurface, hv]

variable {D D' : LinkDiagram} {M : ReidemeisterThreeData D D'} {k : PointColouring D}

/-- The component from a straight oriented state to the oriented one after the slide has scalar
one. -/
theorem slideScalar_eq_one_of_straight (hc : D.isPositive M.crossingC = true)
    (hA : D.isPositive M.crossingA = false) {O : Finset (Fin D.numCrossings)}
    (hO : ∀ x, ¬IsDisorientedAt D O x)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {g : ∀ B A, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI B A}
    {g' : ∀ B B', StateHom (D := D) (D' := D') GaussianInt gaussianUnitI B B'}
    (hg : ∀ B A, (ofThree M).InSummand B → Triangle.IsEntryOf GaussianInt gaussianUnitI
      ((ofThree M).IsRetractEntry GaussianInt B A) (g B A))
    (hg' : ∀ B B', (ofThree M).InSummand B → Triangle.IsEntryOf GaussianInt gaussianUnitI
      ((ofThree M).IsSlideEntry GaussianInt B B') (g' B B'))
    (hgd : ∀ B C, (ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap gaussianUnitI D A C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap gaussianUnitI D A B₁) ≫ g B₁ C)
    (hrow' : ∀ B C, (ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap gaussianUnitI D' B' C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap gaussianUnitI D A B₁) ≫ g' B₁ C)
    {cO : GaussianInt} {fO : DisorientedSurface (disorientedSmoothing D O) (disorientedSmoothing D'
      ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position))}
    {hfOu : fO.IsUndotted}
    (hgO : g' O ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position) =
      cO • UndottedDisorientedCob.ofSurface fO hfOu)
    (hfO : IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter O
      ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position) fO) :
    GaussianInt.toComplex cO = 1 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, hst, htog⟩ := straight_isStraight hc hA hO
  obtain ⟨sOS, sNS, sOS', sNS'⟩ := straight_edgeSign hc hA hO
  obtain ⟨hdS, hdN⟩ := straight_disoriented hc hA hO
  obtain ⟨hdt, hdN', hdS₂⟩ := straight_disoriented_image hc hA hO
  have eqA := straightRowOriented_eq hc hA hO hg hg' hrow' hgd
  have eqB := straightRowNormal_eq hc hA hO hg hg' hrow'
  have hP₆ := isFramedPair_normal_straight hc hA hO
  have hkeep := isDisorientedAt_seamPosition_straight hc hA hO
  have hwA := fun k' hk' hkk hsp hN₀ => hasWeight_straight_slide hc hA hO hk (k' := k') hk' hkk
    hsp hN₀
  have wA₂ := hasWeight_straight_back hc hA hO hk
  set N := insert M.crossingC (O.erase M.crossingA) with hN
  set S := insert M.crossingC O with hS
  set t := insert M.crossingB (O.erase M.crossingA) with ht
  set S₂ := insert M.crossingC t with hS₂
  set T₃ := insert M.crossingC (insert M.crossingB O) with hT₃
  set p := (ofThree M).position
  have : IsEmpty (StateMark D O) := ⟨fun m => hO _ m.1.2⟩
  have : IsEmpty (StateMark D' (t.image p)) := ⟨fun m => hdt _ m.1.2⟩
  have : IsEmpty (disorientedSmoothing D O).Mark := ‹IsEmpty (StateMark D O)›
  have : IsEmpty (disorientedSmoothing D' (t.image p)).Mark :=
    ‹IsEmpty (StateMark D' (t.image p))›
  -- the surfaces of the components
  have hnorm : (ofThree M).IsNormalState N := ⟨decide_eq_true (Finset.mem_insert_self _ _), by
    rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from hc)]
    exact ⟨decide_eq_false (show M.crossingA ∉ N by simp [hN, hac]),
      decide_eq_false (show M.crossingB ∉ N by simp [hN, hbc, hBO])⟩⟩
  have hnot : ¬(ofThree M).IsCyclic := fun e => by
    have : D.isPositive M.crossingA = true := e.2
    simp [hA] at this
  have eN := slideEntry_normalState hg' hc hnorm
  have hloc := isMinimalSeamSurface_normal_three M hnorm
  simp only [Triangle.normalMate, if_neg hnot] at eN hloc
  set σ := (ofThree M).seamPosition
  have hT₃n : ¬(ofThree M).IsNormalState T₃ := fun e => by
    obtain ⟨-, e⟩ := e
    rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from hc)] at e
    exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) : M.crossingB ∈ T₃)
      (of_decide_eq_false e.2)
  obtain ⟨c₃, f₃, hf₃, hf₃u, hg₃⟩ := exists_slideEntry hg' (B' := T₃.image p)
    (.inl ⟨decide_eq_true (Finset.mem_insert_self _ _), hT₃n, rfl⟩)
  -- the colours after the slide
  have hP₂ := (ReidemeisterThreeData.isFramedPair_of_isStraight hst).2.2
  rw [htog] at hP₂
  have hP₃ := M.isFramedPair_slide (i := 3) (B := T₃) (C := T₃) rfl
    (by simp [ReidemeisterThreeData.cornerState, Pair.ofMove, hT₃, hAO])
    (by simp [ReidemeisterThreeData.slidCornerState, Pair.ofMove, hT₃, hAO])
    fun _ _ => Iff.rfl
  obtain ⟨k', hk', hkk⟩ := hP₂.exists_colour (finCongr M.numFreeCircles_eq) hk
  have hcolO := hP₂.isColouredBy_of_isMinimalSeamSurface hk hk' hkk hfO
  have hcolN := hP₆.isColouredBy_of_isMinimalSeamSurface hk hk' hkk hloc
  have hcol₃ := hP₃.isColouredBy_of_isMinimalSeamSurface hk hk' hkk hf₃
  obtain ⟨mateO, hmO, -, -, -, rfl, hχO⟩ := hfO
  obtain rfl : mateO = crossingMate p O (t.image p) := funext fun m => isEmptyElim m
  obtain ⟨mate₃, hm₃, -, -, -, rfl, -⟩ := hf₃
  obtain ⟨_, _, -, -, -, -, hχN⟩ := hloc
  have hspO := hP₂.spansFromBelow _ (M.slideOuter_iff hP₂) rfl (by decide) hmO
  have hspN := hP₆.spansFromBelow _ (M.slideOuter_iff hP₆) rfl (by decide)
    (isSeamPairing_crossingMate σ N (N.image p))
  have hsp₃ := hP₃.spansFromBelow _ (M.slideOuter_iff hP₃) rfl (by decide) hm₃
  have hwO := hasWeight_stateSurface_of_degree_eq_zero hcolO fun R hR =>
    region_degree_eq_zero_stateSurface_crossingMate
      (fun x => iff_of_false (hdt _) (hO _))
      (hP₂.exists_liesOn_lower _ (M.slideOuter_iff hP₂) (by decide))
      (hP₂.exists_liesOn_upper _ (M.slideOuter_iff hP₂) rfl (by decide)) hχO hR
  have hwN := hasWeight_stateSurface_of_degree_eq_zero hcolN fun R hR =>
    region_degree_eq_zero_stateSurface_crossingMate hkeep
      (hP₆.exists_liesOn_lower _ (M.slideOuter_iff hP₆) (by decide))
      (hP₆.exists_liesOn_upper _ (M.slideOuter_iff hP₆) rfl (by decide)) hχN hR
  have wW := hwA k' hk' hkk hspN hwN
  -- the saddles
  have hsatur : ∀ x, (IsDisorientedAt D' (t.image p) x ↔ IsDisorientedAt D' (S₂.image p) x) ↔
      x ≠ p M.crossingC := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    simp [hdt, hdS₂]
  have hdT₃ : ∀ x, (IsDisorientedAt D' (T₃.image p) x ↔ IsDisorientedAt D' (S₂.image p) x) ↔
      x ≠ p M.crossingA := fun x => by
    rw [show T₃ = insert M.crossingA S₂ by
        rw [hT₃, hS₂, ht, Finset.insert_comm M.crossingA, Finset.insert_comm M.crossingA,
          Finset.insert_erase hAO],
      Finset.image_insert (⇑p) M.crossingA S₂]
    exact iff_comm.trans (isDisorientedAt_insert_iff
      (fun e => by simp [p.injective.mem_finset_image, hS₂, ht, hac, hab] at e) x)
  have hBS : insert M.crossingB S = T₃ := Finset.insert_comm _ _ _
  have cST₃ := (hasWeight_saddle hk (isDisorientedAt_insert_iff (B := S)
    (show M.crossingB ∉ S by simp [hS, hbc, hBO]))).isColouredBy
  rw [hBS] at cST₃
  have cTS := (hasWeight_saddle hk' hdT₃).isColouredBy
  have cST := (hasWeight_saddle hk' fun x => iff_comm.trans (hdT₃ x)).isColouredBy
  have cSO := (hasWeight_saddle hk' fun x => iff_comm.trans (hsatur x)).isColouredBy
  have wV := hwO.stack_crossings_of_forall isCapped_crossingMate (hasWeight_saddle hk' hsatur)
    (hspO.stack spansFromBelow_saddle).spans fun x hx => absurd hx (hdt x)
  have wOS := hasWeight_saddle hk (B := O) (C := S) (c := M.crossingC) fun x => by simp [hO x, hdS]
  simp only [one_mul, zero_add] at wV
  -- the values
  set dOS := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O S) (samePoint D)
  set dSN := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) S N) (samePoint D)
  set dNS := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N S) (samePoint D)
  set dT := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) S T₃) (samePoint D)
  set dOS' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (t.image p) (S₂.image p))
    (samePoint D')
  set dNS' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (N.image p) (S₂.image p))
    (samePoint D')
  set dT' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p) (T₃.image p))
    (samePoint D')
  set r₁ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (T₃.image p) (S₂.image p))
    (samePoint D')
  set r₂ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p) (t.image p))
    (samePoint D')
  set nf := stateSurface (isSeamPairing_crossingMate σ N (N.image p)) (ofThree M).slideOuter
  set fO := stateSurface hmO (ofThree M).slideOuter
  set f₃ := stateSurface hm₃ (ofThree M).slideOuter
  have spOSN : (dOS.stack dSN).SpansFromBelow := spansFromBelow_saddle.stack spansFromBelow_saddle
  have uo : ∀ {E E' : LinkDiagram} {X : Finset (Fin E.numCrossings)}
      {X' : Finset (Fin E'.numCrossings)} {mate : StateMark E X ⊕ StateMark E' X' → _}
      (hm : IsSeamPairing (S := disorientedSmoothing E X) (T := disorientedSmoothing E' X') mate)
      (join : EndPoint E E' → EndPoint E E' → Prop), (stateSurface hm join).IsUndotted :=
    fun hm join => isUndotted_ofLinks hm _
  have uE : ((dT'.stack r₁).stack r₂).IsUndotted := ((uo _ _).stack (uo _ _)).stack (uo _ _)
  have uZ : (((dT.stack f₃).stack r₁).stack r₂).IsUndotted :=
    (((uo _ _).stack (uo _ _)).stack (uo _ _)).stack (uo _ _)
  obtain ⟨u, hu, hvV, hvW⟩ := exists_values_stack_capped (g := (dT'.stack r₁).stack r₂)
    ((uo _ _).stack (uo _ _) : (fO.stack dOS').IsUndotted)
    ((((uo _ _).stack (uo _ _)).stack (uo _ _)).stack (uo _ _) :
      (((dOS.stack dSN).stack nf).stack dNS').IsUndotted) uE
    isCapped_crossingMate.stack isCapped_crossingMate.stack.stack.stack
    (hspO.stack spansFromBelow_saddle) ((spOSN.stack hspN).stack spansFromBelow_saddle)
    ((spansFromBelow_saddle.stack spansFromBelow_saddle).stack spansFromBelow_saddle)
    (d := -2) wV wW ((cST.stack cTS).stack cSO) ((hdS₂ M.crossingC).2 rfl) (fun y hy => by
      obtain ⟨x, rfl⟩ := p.surjective y
      rw [(hdS₂ x).1 hy])
  obtain ⟨v, -, hvA₁, hvA₂⟩ := exists_values_stack_capped
    (g := ((dT.stack f₃).stack r₁).stack r₂) (uo _ _)
    (((uo _ _).stack (uo _ _)).stack (uo _ _) : ((dOS.stack dSN).stack dNS).IsUndotted) uZ
    isCapped_crossingMate isCapped_crossingMate.stack.stack spansFromBelow_saddle
    (spOSN.stack spansFromBelow_saddle)
    (((spansFromBelow_saddle.stack hsp₃).stack spansFromBelow_saddle).stack spansFromBelow_saddle)
    (d := -2) wOS wA₂ (((cST₃.stack hcol₃).stack cTS).stack cSO) ((hdS _).2 rfl)
    fun x hx => (hdS x).1 hx
  -- read the rows
  have hedge : ∀ {E : LinkDiagram} {X : Finset (Fin E.numCrossings)} {x}, x ∉ X →
      IsEdge X (insert x X) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  have himage : ∀ {X Y : Finset (Fin D.numCrossings)}, IsEdge X Y →
      IsEdge (X.image p) (Y.image p) := fun {X Y} h =>
    ⟨Finset.image_subset_image h.1, by
      rw [Finset.card_image_of_injective _ p.injective,
        Finset.card_image_of_injective _ p.injective, h.2]⟩
  have eNS : IsEdge N S := by
    rw [show S = insert M.crossingA N by rw [hN, Finset.insert_comm, Finset.insert_erase hAO]]
    exact hedge (by simp [hN, hac])
  have eNS₂ : IsEdge N S₂ := by
    rw [hS₂, ht, Finset.insert_comm]
    exact hedge (by simp [hN, hbc, hBO])
  have eST₃ : IsEdge S T₃ := hBS ▸ hedge (show M.crossingB ∉ S by simp [hS, hbc, hBO])
  have eS₂T₃ : IsEdge S₂ T₃ := by
    rw [show T₃ = insert M.crossingA S₂ by
      rw [hT₃, hS₂, ht, Finset.insert_comm M.crossingA, Finset.insert_comm M.crossingA,
        Finset.insert_erase hAO]]
    exact hedge (by simp [hS₂, ht, hac, hab])
  change g' T₃ (T₃.image p) = c₃ • UndottedDisorientedCob.ofSurface f₃ hf₃u at hg₃
  rw [hgO, hg₃,
    edgeMap_eq_smul (himage (show IsEdge t S₂ from hedge (by simp [ht, hbc.symm, hCO]))),
    edgeMap_eq_smul (show IsEdge O S from hedge hCO), edgeMap_eq_smul (himage eS₂T₃),
    edgeMap_eq_smul eST₃, sOS, sOS'] at eqA
  rw [eN, hg₃, edgeMap_eq_smul (himage eNS₂),
    edgeMap_eq_smul eNS, edgeMap_eq_smul (himage eS₂T₃), edgeMap_eq_smul eST₃, sNS, sNS'] at eqB
  set Q : StateHom GaussianInt gaussianUnitI (T₃.image p) (t.image p) :=
    stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) (T₃.image p)
        (S₂.image p)) (samePoint D') ≫
      stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p)
        (t.image p)) (samePoint D')
  set e₁ := stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) O S)
    (samePoint D)
  set e₂ := stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _) S N)
    (samePoint D)
  have hE : UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
      (X := ⟨disorientedSmoothing D' (S₂.image p), stateShift D' (S₂.image p)⟩)
      (Y := ⟨disorientedSmoothing D' (T₃.image p), stateShift D' (T₃.image p)⟩) dT' (uo _ _) ≫
        Q = UndottedDisorientedCob.ofSurface ((dT'.stack r₁).stack r₂) uE :=
    (ofSurface_comp_comp _ _ _).trans (ofSurface_comp_ofSurface _ _)
  have hZ : UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
      (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
      (Y := ⟨disorientedSmoothing D T₃, stateShift D T₃⟩) dT (uo _ _) ≫
        UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
          (X := ⟨disorientedSmoothing D T₃, stateShift D T₃⟩)
          (Y := ⟨disorientedSmoothing D' (T₃.image p), stateShift D' (T₃.image p)⟩) f₃ hf₃u ≫
        Q = UndottedDisorientedCob.ofSurface (((dT.stack f₃).stack r₁).stack r₂) uZ :=
    ((ofSurface_comp_comp _ _ _).trans (ofSurface_comp_comp _ _ _)).trans
      (ofSurface_comp_ofSurface _ _)
  have h₁ := congrArg (· ≫ Q) eqA
  have h₂ := congrArg (fun u => (e₁ ≫ e₂) ≫ u ≫ Q) eqB
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_neg,
    Category.assoc] at h₁ h₂
  refine scalar_eq_one_of_values (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Z := ⟨disorientedSmoothing D' (t.image p), stateShift D' (t.image p)⟩) h₁ h₂
    (x := fun y => stateColour k O (inl y)) (z := fun y => stateColour k' (t.image p) (inl y))
    (u := u) (v := v) (ε := fringeSign (k (inl (M.crossingA, (1 : Fin 4))))) hu
    (by unfold fringeSign; split <;> norm_num) ?_ ?_ ?_ ?_ ?_
  · simp only [map_intCast, Int.cast_ne_zero, edgeSign]
    exact pow_ne_zero _ (by norm_num)
  · exact homColour_eq_of_eq ((ofSurface_comp_comp _ _ _).trans
      ((congrArg (_ ≫ ·) hE).trans (ofSurface_comp_ofSurface _ _))) (hvV.trans (one_mul u))
  · exact homColour_eq_of_eq (((ofSurface_comp_comp _ _ _).trans ((ofSurface_comp_comp _ _ _).trans
      (ofSurface_comp_comp _ _ _))).trans
      ((congrArg (_ ≫ ·) hE).trans (ofSurface_comp_ofSurface _ _))) hvW
  · exact homColour_eq_of_eq ((congrArg (_ ≫ ·) hZ).trans (ofSurface_comp_ofSurface _ _))
      (hvA₁.trans (one_mul v))
  · exact homColour_eq_of_eq (((ofSurface_comp_comp _ _ _).trans (ofSurface_comp_comp _ _ _)).trans
      ((congrArg (_ ≫ ·) hZ).trans (ofSurface_comp_ofSurface _ _))) hvA₂

variable {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}

/-- A third move with a disoriented isotopy layer and a negative first corner is worth one at the
oriented states. -/
theorem homColour_eq_one_of_three_of_straight (hc : D.isPositive M.crossingC = true)
    (hA : D.isPositive M.crossingA = false)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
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
  obtain ⟨hAO, -, -, hst, htog⟩ := straight_isStraight hc hA ha
  have hOs : (ofThree M).InSummand O := .inr hst
  obtain rfl : O₁ = (insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position :=
    ha'.eq (straight_disoriented_image hc hA ha).1
  set t := insert M.crossingB (O.erase M.crossingA) with ht
  set p := (ofThree M).position
  have : IsEmpty (StateMark D O) := ha.isEmpty_mark
  have : IsEmpty (StateMark D' (t.image p)) := ha'.isEmpty_mark
  have := ha.isEmpty_mark
  have := ha'.isEmpty_mark
  obtain ⟨g, g', hg, hg', hgd, hcar⟩ := hφ
  obtain ⟨cO, fO, hfO, hfOu, hgO⟩ :=
    exists_slideEntry hg' (B' := t.image p) (.inr ⟨hst, by rw [htog]⟩)
  have hcO := slideScalar_eq_one_of_straight hc hA ha hk hg hg' hgd
    (fun X C' hX => carried_row hgd hcar (B := X) hX C') hgO hfO
  obtain ⟨mateO, hmO, -, -, -, rfl, -⟩ := hfO
  -- the row of the straight state
  have hsum := hcar O (t.image p) hOs
  have hne : O ≠ (ofThree M).toggle O := fun e => by
    have : M.crossingA ∈ t := htog ▸ e ▸ hAO
    simp [ht, M.crossing_ne.1] at this
  rw [Finset.sum_eq_add_of_mem O ((ofThree M).toggle O) (Finset.mem_univ _) (Finset.mem_univ _) hne
      fun X _ hX => by rw [retractEntry_eq_zero hg hOs hX.1 fun _ => hX.2, Limits.zero_comp],
    retractEntry_self hg hOs, Category.id_comp, hgO] at hsum
  obtain ⟨c, f, hf, hfu, hgt⟩ := exists_retractEntry hg hst
  obtain ⟨mate, hm, -, -, -, rfl, -⟩ := hf
  rw [hgt, Linear.smul_comp] at hsum
  have v := congrArg (homColour (fun _ => false) fun _ => false) hsum
  rw [map_add, homColour_smul, homColour_smul,
    homColour_ofSurface_comp_eq_zero hfu (not_isColouredBy_toggle hst hA hm), mul_zero, add_zero,
    hcO, one_mul] at v
  exact (congrArg _ (EmptyMovie.mapEntry_eq hO0 hO1).symm).trans
    (v.trans (homColour_stateHom hmO _))

end Canon.ClarkMorrisonWalker

end
