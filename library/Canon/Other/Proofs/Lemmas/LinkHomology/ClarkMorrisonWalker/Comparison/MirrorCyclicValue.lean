import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CappedPairStacks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerStacks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorCyclicColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorNormalWeight
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SaddleRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepLifts

/-!
# Cyclic third moves in the second configuration are worth one

Colour by the inside of the triangle. The bigon relation, behind a saddle and back, kills all
colours between a map that carries the projections back and the state above the triangle but the
first ones. The small circle is a disc of both corrections, so its colour turns values by `i`, and
the columns joined by the square below the straight state give the value of the component.

## Main results

* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.homColour_eq_one`;
* `ClarkMorrisonWalker.hasValueOne_of_projections_of_cyclic`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair IsOut)
open Triangle (ofMirrorThree)
open Sum DisorientedSurface

/-- Turning the colour of a circle below that is a disc of the first surface to the first
multiplies the value of a composite by `i`. -/
theorem homColour_comp_update_lower {X Y Z W : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty W.smoothing.Mark]
    {f : DisorientedSurface X.smoothing Y.smoothing} (hf : f.IsUndotted)
    {f₁ : DisorientedSurface Y.smoothing Z.smoothing} (hf₁ : f₁.IsUndotted)
    {f₂ : DisorientedSurface Z.smoothing W.smoothing} (hf₂ : f₂.IsUndotted)
    {u : X.smoothing.Circle} (hu : (⟨{inl u}, 4, 0⟩ : BarNatan.ComponentData _) ∈ f.regions)
    {y y' : X.smoothing.Circle → Bool} (hy : y u = true) (hy' : y' u = false)
    (he : ∀ s, s ≠ u → y s = y' s) (z : W.smoothing.Circle → Bool) :
    homColour y z (UndottedDisorientedCob.ofSurface f hf ≫
        UndottedDisorientedCob.ofSurface f₁ hf₁ ≫ UndottedDisorientedCob.ofSurface f₂ hf₂) =
      Complex.I * homColour y' z (UndottedDisorientedCob.ofSurface f hf ≫
        UndottedDisorientedCob.ofSurface f₁ hf₁ ≫ UndottedDisorientedCob.ofSurface f₂ hf₂) := by
  have e₁ : y = Function.update y' u true :=
    funext fun s => by by_cases h : s = u <;> simp [h, hy, he]
  have e₂ : y' = Function.update y' u false := by rw [← hy', Function.update_eq_self]
  rw [← Category.assoc, ofSurface_comp_ofSurface, ofSurface_comp_ofSurface, homColour_ofSurface,
    homColour_ofSurface, e₁]
  conv_rhs => rw [e₂]
  exact seamedColour_update_lower (disc_mem_stack_lower (disc_mem_stack_lower hu f₁) f₂) _ _

variable {D D' : LinkDiagram}

/-- Two saddles, the first of them losing the marks of one crossing, have no colours below that
extend colours of the oriented state above which are equal at the two sides of such a mark. -/
theorem not_isColouredBy_saddle_stack {k : PointColouring D}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {X T O : Finset (Fin D.numCrossings)}
    {x : Fin D.numCrossings} (hx : IsDisorientedAt D X x)
    (hflat : ∀ r : Fin 4, k (inl (x, r)) = false)
    (cX : (disorientedSmoothing D X).Circle ⊕ StateMark D X × Bool → Bool) :
    ¬((stateSurface (isSeamPairing_crossingMate (Equiv.refl _) X T) (samePoint D)).stack
        (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D))).IsColouredBy
      cX (stateColour k O) := by
  intro h
  obtain ⟨cT, h₁, h₂⟩ := h.exists_middle
  set m : StateMark D X := (⟨x, hx⟩, true)
  have key : ∀ s, cX (inr (m, s)) = false := fun s => by
    obtain ⟨a, ha⟩ := exists_liesOn T (inl (markSlot D X m s))
    obtain ⟨o, ho⟩ := exists_liesOn O (inl (markSlot D X m s))
    exact (h₁.eq_of_join (a := inl (inr (m, s))) (b := inr a) ⟨_, rfl, rfl⟩
      (liesOn_markSlot (m, s)) ha).trans ((h₂.eq_of_join (a := inl a) (b := inr o) ⟨_, rfl, rfl⟩
        ha ho).trans ((stateColour_eq hk ho).trans (hflat _)))
  exact Bool.false_ne_true ((key false).symm.trans ((h₁.lower_mark_not m).trans
    (congrArg (!·) (key true))))

/-- Edges out of a state without marks add nothing at false colours. -/
theorem homColour_edgeMap_comp_eq_zero {A : Finset (Fin D'.numCrossings)}
    {O : Finset (Fin D.numCrossings)} [IsEmpty (disorientedSmoothing D' A).Mark]
    [IsEmpty (disorientedSmoothing D O).Mark] (hA : ∀ x, ¬IsDisorientedAt D' A x)
    (Y : Finset (Fin D'.numCrossings)) (q : StateHom GaussianInt gaussianUnitI Y O)
    (z : (disorientedSmoothing D O).Circle → Bool) :
    homColour (X := ⟨disorientedSmoothing D' A, stateShift D' A⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) (fun _ => false) z
      (edgeMap gaussianUnitI D' A Y ≫ q) = 0 := by
  by_cases hY : IsEdge A Y
  swap
  · rw [edgeMap, if_neg hY, Limits.zero_comp, map_zero]
  obtain ⟨y, hy, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hY.1, hY.2.symm⟩
  have hdy : IsDisorientedAt D' (insert y A) y := by
    by_contra hd
    exact (isDisorientedAt_insert_iff hy y).1 (iff_of_false (hA y) hd) rfl
  rw [edgeMap_eq_smul hY, Linear.smul_comp, homColour_smul]
  refine mul_eq_zero_of_right _ (homColour_ofSurface_comp_eq_zero
    (X := ⟨disorientedSmoothing D' A, stateShift D' A⟩)
    (Y := ⟨disorientedSmoothing D' _, stateShift D' _⟩)
    (Z := ⟨disorientedSmoothing D O, stateShift D O⟩) _ (fun cT h => ?_) z q)
  refine not_isColouredBy_saddle_upper (⟨y, hdy⟩, true) (fun t e _ => ?_) h
  rcases e with e | e
  · rfl
  · exact isEmptyElim (α := (disorientedSmoothing D' A).Mark) e.1

/-- Edges into a state followed by a saddle add nothing at colours of the inside if they lose a
mark away from it. -/
theorem homColour_comp_edgeMap_saddle_eq_zero {k : PointColouring D}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {A : Finset (Fin D'.numCrossings)} {X T O : Finset (Fin D.numCrossings)}
    [IsEmpty (disorientedSmoothing D' A).Mark] [IsEmpty (disorientedSmoothing D O).Mark]
    (hX : IsEdge X T → ∃ x, IsDisorientedAt D X x ∧ ∀ r : Fin 4, k (inl (x, r)) = false)
    (q : StateHom GaussianInt gaussianUnitI A X)
    (y : (disorientedSmoothing D' A).Circle → Bool) :
    homColour (X := ⟨disorientedSmoothing D' A, stateShift D' A⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y (fun s => stateColour k O (inl s))
      ((q ≫ edgeMap gaussianUnitI D X T) ≫ stateHom GaussianInt gaussianUnitI
        (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D)) = 0 := by
  by_cases hXT : IsEdge X T
  swap
  · rw [edgeMap, if_neg hXT, Limits.comp_zero, Limits.zero_comp, map_zero]
  obtain ⟨x, hx, hflat⟩ := hX hXT
  have : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
  rw [edgeMap_eq_smul hXT, Linear.comp_smul, Linear.smul_comp, homColour_smul, Category.assoc]
  refine mul_eq_zero_of_right _ ((congrArg (fun v => homColour
    (X := ⟨disorientedSmoothing D' A, stateShift D' A⟩)
    (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y _ (q ≫ v))
    (ofSurface_comp_ofSurface (X := ⟨disorientedSmoothing D X, stateShift D X⟩)
      (Z := ⟨disorientedSmoothing D O, stateShift D O⟩) _ _)).trans
    (homColour_comp_ofSurface_eq_zero _ (fun cX => ?_) _ _))
  refine fun h => not_isColouredBy_saddle_stack (T := T) (O := O) hk hx hflat cX ?_
  rw [stateColour_eq_elim k]
  exact h

namespace MirrorThird

variable {M : ReidemeisterThreeData D.mirror D'.mirror}

/-- The component from the image of a straight state is a multiple of a local surface upside
down. -/
theorem exists_slideEntry_image {R : Type} [CommRing R] {ω : Rˣ}
    {g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J}
    (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J B') (g' B' J))
    {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).IsStraight J) :
    ∃ (c : R) (f : DisorientedSurface (disorientedSmoothing D J)
        (disorientedSmoothing D' (J.image (ofMirrorThree M).position))),
      IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
        (ofMirrorThree M).slideOuter J
        (J.image (ofMirrorThree M).position) f ∧
      ∃ hf : f.reverse.IsUndotted, g' (J.image (ofMirrorThree M).position) J =
        c • UndottedDisorientedCob.ofSurface f.reverse hf := by
  rcases hg' (J.image (ofMirrorThree M).position) J (.inr hJ) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
  · have hiso : ¬(ofMirrorThree M).InIsotopyLayer J := fun h =>
      of_decide_eq_false h (of_decide_eq_true hJ.1)
    rw [Triangle.IsSlideEntry, if_neg fun h => hiso h.1, if_pos ⟨hJ, .inl rfl⟩] at hf
    exact ⟨c, f, hf.2, hfu, hx⟩
  · have hf₀ := M.isMinimalSeamSurface_mirror_slide
      (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).2.1
    exact ⟨0, _, hf₀, hf₀.isUndotted.2, hx.trans (zero_smul R _).symm⟩

/-- Outside the straight and normal states, states with an edge to that above the triangle are
disoriented off the corners. -/
theorem IsCyclicStates.exists_disorientedAt_off {K W C N S O T : Finset (Fin D.numCrossings)}
    (hs : IsCyclicStates M K W C N S O T) {X : Finset (Fin D.numCrossings)}
    (hX' : X ≠ S ∧ X ≠ O ∧ X ≠ N) (hX : IsEdge X T) :
    ∃ x, IsDisorientedAt D X x ∧ ∀ j, M.mirrorCorners₃ j ≠ x := by
  obtain ⟨hXS, hXO, hXN⟩ := hX'
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨x, hx, hxT⟩ := Finset.exists_eq_insert_iff.2 ⟨hX.1, hX.2.symm⟩
  have key : ∀ U : Finset (Fin D.numCrossings), T = insert x U → x ∉ U → X = U := fun U e hU =>
    by rw [← Finset.erase_insert hx, hxT, e, Finset.erase_insert hU]
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  have hne : x ≠ (ofMirrorThree M).a ∧ x ≠ (ofMirrorThree M).b ∧ x ≠ (ofMirrorThree M).c := by
    refine ⟨fun e => hXS (key S (e ▸ hs.eqT) ?_), fun e => hXO (key O ?_ ?_),
      fun e => hXN (key N ?_ ?_)⟩ <;>
      simp [e, hs.eqT, hs.eqS, hs.eqO, hs.eqN, hs.eqW, hs.eqC, hab, hac, hbc, hab.symm,
        hac.symm, hbc.symm, hAK, hBK, hCK, Finset.insert_comm]
  refine ⟨x, ?_, fun j e => ?_⟩
  · by_contra hn
    have := isDisorientedAt_insert_iff hx x
    rw [hxT] at this
    exact hne.2.1 ((hs.disoriented.2.2.2.2.2 x).1 (by tauto))
  · fin_cases j
    exacts [hne.2.1 e.symm, hne.1 e.symm, hne.2.2 e.symm]

/-- The five saddles through the normal state are worth the signs of the first seams. -/
theorem IsCyclicStates.homColour_normalPair {K W C N S O T : Finset (Fin D.numCrossings)}
    (hs : IsCyclicStates M K W C N S O T)
    [IsEmpty (disorientedSmoothing D' (S.image (ofMirrorThree M).position)).Mark]
    [IsEmpty (disorientedSmoothing D O).Mark] :
    let p := (ofMirrorThree M).position
    let k := innerColour M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase
    let k' := innerColour M.mirrorThreeFrame M.mirrorSlidCorners₃ M.mirrorSlidBase
    homColour (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (fun s => stateColour k' (S.image p) (inl s)) (fun s => stateColour k O (inl s))
      (stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) (S.image p) (W.image p)) (samePoint D') ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) (W.image p) (N.image p)) (samePoint D') ≫
        stateHom GaussianInt gaussianUnitI ((ofMirrorThree M).isSeamPairing_normalMate N
            (N.image p)).swap (fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap) ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) N T) (samePoint D) ≫
        stateHom GaussianInt gaussianUnitI
          (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D)) =
      markSign k' ((hs.disoriented_image.1 _).2 rfl) *
        markSign k ((hs.disoriented.2.2.2.2.2 _).2 rfl) := by
  intro p k k'
  obtain ⟨dW, dC, dN, dS, dO, dT⟩ := hs.disoriented
  obtain ⟨dW₀, dN₀, dS'⟩ := hs.disoriented_image
  have dW' : ∀ y, IsDisorientedAt D' (W.image p) y ↔ y = p (ofMirrorThree M).c := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    exact (dW₀ x).trans p.injective.eq_iff.symm
  have dN' : ∀ y, IsDisorientedAt D' (N.image p) y ↔
      y = p (ofMirrorThree M).c ∨ y = p (ofMirrorThree M).a := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [dN₀, or_comm, p.injective.eq_iff, p.injective.eq_iff]
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  have : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
  have : IsEmpty (StateMark D' (S.image p)) :=
    ‹IsEmpty (disorientedSmoothing D' (S.image p)).Mark›
  have hP := hs.isFramedPair_normal
  have hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k :=
    hP.lower.isColoured_innerColour hs.forward_eq
  have hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k' :=
    hP.upper.isColoured_innerColour hs.forward_eq
  obtain ⟨h₀, h₂⟩ := mirrorSlidCorners₃_zero_two (M := M)
  refine (congrArg (homColour _ _) ?_).trans ((homColour_ofSurface_comp₅
    (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
    (Y := ⟨disorientedSmoothing D' (W.image p), stateShift D' (W.image p)⟩)
    (Y' := ⟨disorientedSmoothing D' (N.image p), stateShift D' (N.image p)⟩)
    (P := ⟨disorientedSmoothing D N, stateShift D N⟩)
    (Q := ⟨disorientedSmoothing D T, stateShift D T⟩)
    (Z := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (f := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S.image p) (W.image p))
      (samePoint D'))
    (g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (W.image p) (N.image p))
      (samePoint D'))
    (k := stateSurface ((ofMirrorThree M).isSeamPairing_normalMate N (N.image p)).swap
      (fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap))
    (m := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N T) (samePoint D))
    (n := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D))
    (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _)
    (isUndotted_ofLinks _ _) (isUndotted_ofLinks _ _) _ _).trans
      (seamedColour_cappedPair_stack hk' hk ?_ ?_ (p.injective.ne hac.symm) hbc.symm dS' dW' dN'
        (fun x => (dN x).trans or_comm) dT dO hs.hasWeight_normal (isUndotted_ofLinks _ _)
        hs.spansFromBelow_normal (hs.mate_normal_lower _ _) (hs.mate_normal_upper _ _)))
  · simp only [Category.assoc]
    rfl
  · rintro x (rfl | rfl)
    exacts [h₂ ▸ innerColour_ne 2, h₀ ▸ innerColour_ne 0]
  · rintro x (rfl | rfl)
    exacts [innerColour_ne (v := M.mirrorCorners₃) 2, innerColour_ne (v := M.mirrorCorners₃) 0]

namespace IsCyclicStates

variable {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {K W C N S O T : Finset (Fin D.numCrossings)} (hs : IsCyclicStates M K W C N S O T)
  {g : ∀ A J, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI A J}
  {g' : ∀ B' J, StateHom (D := D') (D' := D) GaussianInt gaussianUnitI B' J}
  (hg : ∀ A J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
    ((ofMirrorThree M).IsRetractEntry GaussianInt J A) (g A J))
  (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
    Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
      ((ofMirrorThree M).IsSlideEntry GaussianInt J B') (g' B' J))

include hs hg hg'

/-- **The component between the oriented states of a cyclic move is worth one.** -/
theorem homColour_eq_one
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ X, edgeMap gaussianUnitI D A X ≫ g X J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ X, edgeMap gaussianUnitI D J₁ X ≫ g X J)
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ X, edgeMap gaussianUnitI D' B' X ≫ g' X J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ X, edgeMap gaussianUnitI D J₁ X ≫ g X J)
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h)
    (hψ : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry ψ B' A ≫ g A J = g' B' J)
    [IsEmpty (disorientedSmoothing D' (S.image (ofMirrorThree M).position)).Mark]
    [IsEmpty (disorientedSmoothing D O).Mark] :
    homColour (X := ⟨disorientedSmoothing D' (S.image (ofMirrorThree M).position),
        stateShift D' (S.image (ofMirrorThree M).position)⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) (fun _ => false) (fun _ => false)
      (mapEntry ψ (S.image (ofMirrorThree M).position) O) = 1 := by
  obtain ⟨-, dC, -, -, dO, dT⟩ := hs.disoriented
  obtain ⟨dW₀, -, dS'⟩ := hs.disoriented_image
  obtain ⟨hst, htog⟩ := hs.isStraight
  set p := (ofMirrorThree M).position
  have dW' : ∀ y, IsDisorientedAt D' (W.image p) y ↔ y = p (ofMirrorThree M).c := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    exact (dW₀ x).trans p.injective.eq_iff.symm
  have : IsEmpty (StateMark D O) := ‹IsEmpty (disorientedSmoothing D O).Mark›
  have : IsEmpty (StateMark D' (S.image p)) :=
    ‹IsEmpty (disorientedSmoothing D' (S.image p)).Mark›
  -- the colourings by the inside and the small circles
  obtain ⟨hP₀, hP₁, -⟩ := ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hst
  rw [htog] at hP₀
  have hF := hs.forward_eq
  have hk := hP₀.upper.isColoured_innerColour hF
  have hk' := hP₁.upper.isColoured_innerColour hF
  set kI := innerColour M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase
  set kI' := innerColour M.mirrorThreeFrame M.mirrorSlidCorners₃ M.mirrorSlidBase
  obtain ⟨u, hu, huu⟩ := hP₀.upper.exists_innerCircle hF dO
  obtain ⟨u', hu', huu'⟩ := hP₁.upper.exists_innerCircle hF dS'
  set γ : (disorientedSmoothing D O).Circle → Bool := fun s => stateColour kI O (inl s)
  set γ' : (disorientedSmoothing D' (S.image p)).Circle → Bool :=
    fun s => stateColour kI' (S.image p) (inl s)
  have ne : ∀ x, x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).b ∨ x = (ofMirrorThree M).c →
      kI (inl (x, 0)) ≠ kI (inl (x, 2)) := by
    rintro x (rfl | rfl | rfl)
    exacts [innerColour_ne (v := M.mirrorCorners₃) 1, innerColour_ne (v := M.mirrorCorners₃) 0,
      innerColour_ne (v := M.mirrorCorners₃) 2]
  have ne' : ∀ x, x = p (ofMirrorThree M).c ∨ x = p (ofMirrorThree M).a →
      kI' (inl (x, 0)) ≠ kI' (inl (x, 2)) := by
    obtain ⟨e₀, e₂⟩ := mirrorSlidCorners₃_zero_two (M := M)
    rintro x (rfl | rfl)
    exacts [e₂ ▸ innerColour_ne 2, e₀ ▸ innerColour_ne 0]
  -- the corrections and their discs
  obtain ⟨r, fl, hfl, hfu, hr⟩ : ∃ (r : GaussianInt) (fl : DisorientedSurface
      (disorientedSmoothing D S) (disorientedSmoothing D O)),
      IsMinimalSeamSurface id (ofMirrorThree M).corners (ofMirrorThree M).keepOuter S O fl ∧
      ∃ hf : fl.reverse.IsUndotted, g O S = r • UndottedDisorientedCob.ofSurface
        (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) fl.reverse hf :=
    htog ▸ exists_retractEntry hg hst
  obtain ⟨c₀, fl₀, hfl₀, hf₀u, h₀⟩ := exists_slideEntry_image hg' hst
  obtain ⟨mate, hm, -, -, -, rfl, -⟩ := hfl
  obtain ⟨mate₀, hm₀, -, -, -, rfl, -⟩ := hfl₀
  have hdisc : (⟨{inl u}, 4, 0⟩ : BarNatan.ComponentData _) ∈
      (stateSurface hm (ofMirrorThree M).keepOuter).reverse.regions := by
    refine Multiset.mem_map.2 ⟨_, disc_mem_regions_stateSurface (s := u) fun z z' hzz => ?_,
      BarNatan.ComponentData.ext (Finset.image_singleton _ _) rfl rfl⟩
    obtain ⟨P, hj, rfl, rfl⟩ := (M.mirror_keepOuter_iff hP₀ _ _).1 hzz
    exact ⟨id, fun hl => Bool.false_ne_true ((hP₀.innerColour_map (Equiv.refl _) hj).symm.trans
      ((stateColour_eq hk hl).symm.trans hu))⟩
  have hdisc₀ : (⟨{inl u'}, 4, 0⟩ : BarNatan.ComponentData _) ∈
      (stateSurface hm₀ (ofMirrorThree M).slideOuter).reverse.regions := by
    refine Multiset.mem_map.2 ⟨_, disc_mem_regions_stateSurface (s := u') fun z z' hzz => ?_,
      BarNatan.ComponentData.ext (Finset.image_singleton _ _) rfl rfl⟩
    obtain ⟨P, hj, rfl, rfl⟩ := (M.mirror_slideOuter_iff hP₁ _ _).1 hzz
    exact ⟨id, fun hl => Bool.false_ne_true
      ((hP₁.innerColour_map (finCongr M.numFreeCircles_eq) hj).symm.trans
        ((stateColour_eq hk' hl).symm.trans hu'))⟩
  -- the values: `Q` through the bigon, `Λ` from after the slide, `E` and `Λ'` there and back
  set k₁ := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) O C) (samePoint D)
  set hCO := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) C O) (samePoint D)
  set hOT := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) O T) (samePoint D)
  set hTO := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D)
  set hST := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) S T) (samePoint D)
  set k₂ := stateHom GaussianInt gaussianUnitI
    (isSeamPairing_crossingMate (Equiv.refl _) (S.image p) (W.image p)) (samePoint D')
  set f := UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
    (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Y := ⟨disorientedSmoothing D S, stateShift D S⟩)
    (stateSurface hm (ofMirrorThree M).keepOuter).reverse hfu
  set f₀ := UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
    (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
    (Y := ⟨disorientedSmoothing D S, stateShift D S⟩)
    (stateSurface hm₀ (ofMirrorThree M).slideOuter).reverse hf₀u
  set Q := fun y => GaussianInt.toComplex r * homColour (X := ⟨disorientedSmoothing D O,
    stateShift D O⟩) (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ (f ≫ hST ≫ hTO)
  set E := fun y => homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ (hOT ≫ hTO)
  set Λ := fun y => GaussianInt.toComplex c₀ * homColour
    (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
    (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ (f₀ ≫ hST ≫ hTO)
  have uST : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) S T)
      (samePoint D)).IsUndotted := isUndotted_ofLinks _ _
  have uTO : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O)
      (samePoint D)).IsUndotted := isUndotted_ofLinks _ _
  have hflip : ∀ y y', y u = true → y' u = false → (∀ s, s ≠ u → y s = y' s) →
      Q y = Complex.I * Q y' := fun y y' h₁ h₂ h₃ =>
    (congrArg (GaussianInt.toComplex r * ·)
      (homColour_comp_update_lower (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
        (Y := ⟨disorientedSmoothing D S, stateShift D S⟩)
        (Z := ⟨disorientedSmoothing D T, stateShift D T⟩)
        (W := ⟨disorientedSmoothing D O, stateShift D O⟩)
        hfu uST uTO hdisc h₁ h₂ h₃ γ)).trans (mul_left_comm _ _ _)
  have hflip₀ : Λ γ' = Complex.I * Λ fun _ => false :=
    (congrArg (GaussianInt.toComplex c₀ * ·)
      (homColour_comp_update_lower
        (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
        (Y := ⟨disorientedSmoothing D S, stateShift D S⟩)
        (Z := ⟨disorientedSmoothing D T, stateShift D T⟩)
        (W := ⟨disorientedSmoothing D O, stateShift D O⟩)
        hf₀u uST uTO hdisc₀ hu' (y' := fun _ => false) rfl
        (fun s hs => Bool.eq_false_iff.2 fun h => hs (huu' s h)) γ)).trans (mul_left_comm _ _ _)
  have hUb : ∀ z, homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) γ z (hOT ≫ hTO) =
      if z = γ then markSign kI ((dT _).2 rfl) * -Complex.I else 0 :=
    homColour_doubleSaddle dO dT hk (ne _ (.inr (.inl rfl)))
  -- the bigon at colours that change at the first corner
  have hbig : ∀ y, pointColour y (inl ((ofMirrorThree M).a, 0)) ≠
      pointColour y (inl ((ofMirrorThree M).a, 2)) → Q y + E y = 0 := by
    intro y hy
    have hb := congrArg (fun v => homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ (k₁ ≫ v ≫ hTO))
      (hs.bigon_eq hg hgd hr)
    have hsum : ∀ v : StateHom GaussianInt gaussianUnitI O O,
        homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
          (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ (k₁ ≫ hCO ≫ v) =
        markSign (pointColour y) ((dC _).2 rfl) * -Complex.I *
          homColour (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
            (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) y γ v := fun v => by
      have hy' : (fun s => stateColour (pointColour y) O (inl s)) = y :=
        funext (stateColour_pointColour y)
      rw [← Category.assoc, homColour_comp, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
      · have h₁ := homColour_doubleSaddle dO dC (isColoured_pointColour dO y) hy y
        rw [hy', if_pos rfl] at h₁
        rw [h₁]
      · intro z _ hz
        have h₁ := homColour_doubleSaddle dO dC (isColoured_pointColour dO y) hy z
        rw [hy', if_neg hz] at h₁
        rw [h₁, zero_mul]
    simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.neg_comp, Preadditive.comp_neg,
      map_neg, homColour_smul, Category.assoc] at hb
    rw [hsum, hsum] at hb
    refine (mul_eq_zero.1 (show markSign (pointColour y) ((dC _).2 rfl) * -Complex.I *
      (Q y + E y) = 0 from ?_)).resolve_left
        (mul_ne_zero (markSign_ne_zero _) (neg_ne_zero.2 Complex.I_ne_zero))
    simp only [Q, E]
    linear_combination hb
  -- the circle of a point and its colour inside
  have hcirc : ∀ P y v, (kI P = true → pointColour y P = y u) ∧
      (kI P = false → pointColour (Function.update y u v) P = pointColour y P) := fun P y v => by
    obtain ⟨o, ho⟩ := exists_liesOn O P
    rcases o with o | m
    swap
    · exact isEmptyElim m.1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [pointColour_eq y ho, huu o ((stateColour_eq hk ho).trans e)]
    · have : o ≠ u := fun e' => Bool.false_ne_true
        (e.symm.trans ((stateColour_eq hk ho).symm.trans (e' ▸ hu)))
      rw [pointColour_eq _ ho, pointColour_eq y ho, Function.update_of_ne this]
  have hpoint : ∀ P, pointColour γ P = kI P := fun P => by
    obtain ⟨o, ho⟩ := exists_liesOn O P
    rcases o with o | m
    · rw [pointColour_eq γ ho]; exact stateColour_eq hk ho
    · exact isEmptyElim m.1
  have hEzero : ∀ y, y ≠ γ → E y = 0 := fun y hy => by
    by_cases hb : pointColour y (inl ((ofMirrorThree M).b, 0)) =
        pointColour y (inl ((ofMirrorThree M).b, 2))
    · exact homColour_doubleSaddle_eq_zero dO dT hb γ
    · have h₁ := homColour_doubleSaddle dO dT (isColoured_pointColour dO y) hb γ
      rw [show (fun s => stateColour (pointColour y) O (inl s)) = y from
        funext (stateColour_pointColour y), if_neg (Ne.symm hy)] at h₁
      exact h₁
  -- at other colours nothing is left, at the first ones the sign above the second corner
  have hrest : ∀ y, y ≠ (fun _ => false) → Q y + E y = 0 := by
    intro y hy
    by_cases ha : pointColour y (inl ((ofMirrorThree M).a, 0)) =
        pointColour y (inl ((ofMirrorThree M).a, 2))
    swap
    · exact hbig y ha
    set y' := Function.update y u (!y u)
    have hγa := ne _ (.inl rfl)
    have hy' : pointColour y' (inl ((ofMirrorThree M).a, 0)) ≠
        pointColour y' (inl ((ofMirrorThree M).a, 2)) := by
      have hu' : y' u = !y u := Function.update_self _ _ _
      rcases Bool.eq_false_or_eq_true (kI (inl ((ofMirrorThree M).a, 0))) with h₀ | h₀
      · have h₂ : kI (inl ((ofMirrorThree M).a, 2)) = false := by
          revert hγa; rw [h₀]; cases kI (inl ((ofMirrorThree M).a, 2)) <;> simp
        rw [(hcirc _ y' false).1 h₀, hu', (hcirc _ y _).2 h₂, ← ha, (hcirc _ y false).1 h₀]
        exact Bool.not_ne_self _
      · have h₂ : kI (inl ((ofMirrorThree M).a, 2)) = true := by
          revert hγa; rw [h₀]; cases kI (inl ((ofMirrorThree M).a, 2)) <;> simp
        rw [(hcirc _ y' false).1 h₂, hu', (hcirc _ y _).2 h₀, ha, (hcirc _ y false).1 h₂]
        exact (Bool.not_ne_self _).symm
    have hyγ : y ≠ γ := fun e => hγa (by rw [e, hpoint, hpoint] at ha; exact ha)
    have hy'u : y' u = !y u := Function.update_self _ _ _
    have hy's : ∀ s, s ≠ u → y' s = y s := fun s hs => Function.update_of_ne hs _ _
    have hy'γ : y' ≠ γ := fun e => hy (funext fun s => by
      by_cases hsu : s = u
      · rw [hsu]
        exact Bool.eq_false_of_not_eq_true' (hy'u.symm.trans ((congrFun e u).trans hu))
      · exact (hy's s hsu).symm.trans ((congrFun e s).trans
          (Bool.eq_false_iff.2 fun h => hsu (huu s h))))
    have hQ' : Q y' = 0 := by simpa [hEzero y' hy'γ] using hbig y' hy'
    rw [hEzero y hyγ, add_zero]
    cases hyu : y u
    · have h₁ := hflip y' y (by rw [hy'u, hyu]; rfl) hyu hy's
      rw [hQ'] at h₁
      exact (mul_eq_zero.1 h₁.symm).resolve_left Complex.I_ne_zero
    · have h₁ := hflip y y' hyu (by rw [hy'u, hyu]; rfl) fun s hs => (hy's s hs).symm
      rwa [hQ', mul_zero] at h₁
  have hfirst : Q (fun _ => false) + E (fun _ => false) = markSign kI ((dT _).2 rfl) := by
    have hγa := ne _ (.inl rfl)
    have hF₀ : (fun _ => false) ≠ γ := fun e => Bool.false_ne_true ((congrFun e u).trans hu)
    have h₁ := hbig γ (by rw [hpoint, hpoint]; exact hγa)
    have h₂ := hflip γ (fun _ => false) hu rfl fun s hs =>
      Bool.eq_false_iff.2 fun h => hs (huu s h)
    have h₃ : E γ = markSign kI ((dT _).2 rfl) * -Complex.I := (hUb γ).trans (if_pos rfl)
    rw [hEzero _ hF₀, add_zero]
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    rw [h₂, h₃] at h₁
    linear_combination h₁
  -- the component from after the slide
  have hpair := hs.homColour_normalPair
  have hΛ : Λ (fun _ => false) = markSign kI ((dT _).2 rfl) := by
    have hc := congrArg (fun v => homColour
      (X := ⟨disorientedSmoothing D' (S.image p), stateShift D' (S.image p)⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) γ' γ (k₂ ≫ v ≫ hTO))
      (hs.column_eq hg hg' hcol h₀)
    simp only [Linear.smul_comp, Linear.comp_smul, homColour_smul, Category.assoc] at hc
    rw [hpair, ← Category.assoc k₂, homColour_comp,
      Finset.sum_eq_single_of_mem γ' (Finset.mem_univ _) fun z _ hz => ?_] at hc
    · have h₁ := (homColour_doubleSaddle dS' dW' hk' (ne' _ (.inl rfl)) γ').trans (if_pos rfl)
      rw [h₁] at hc
      refine mul_left_cancel₀ (mul_ne_zero (markSign_ne_zero (k := kI') ((dW' _).2 rfl))
        (neg_ne_zero.2 Complex.I_ne_zero)) (?_ : _ * (Λ fun _ => false) = _)
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      simp only [Λ] at hflip₀ ⊢
      linear_combination hc - (markSign kI' ((dW' _).2 rfl) * -Complex.I) * hflip₀ +
        (markSign kI' ((dW' _).2 rfl) * markSign kI ((dT _).2 rfl)) * Complex.I_mul_I
    · rw [(homColour_doubleSaddle dS' dW' hk' (ne' _ (.inl rfl)) z).trans (if_neg hz), zero_mul]
  -- the chain rule at the first colours
  have hflat : ∀ x, (∀ j, M.mirrorCorners₃ j ≠ x) → ∀ r, kI (inl (x, r)) = false :=
    fun x hx r => innerColour_of_forall_ne hx
  have hout : ∀ Y, homColour (X := ⟨disorientedSmoothing D' (S.image p),
      stateShift D' (S.image p)⟩) (Y := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (fun _ => false) γ
      ((edgeMap gaussianUnitI D' (S.image p) Y ≫ mapEntry ψ Y T) ≫ hTO) = 0 := fun Y => by
    rw [Category.assoc]
    exact homColour_edgeMap_comp_eq_zero dS' Y _ γ
  have hinn : ∀ X, X ≠ S ∧ X ≠ O ∧ X ≠ N → homColour (X := ⟨disorientedSmoothing D' (S.image p),
      stateShift D' (S.image p)⟩) (Y := ⟨disorientedSmoothing D O, stateShift D O⟩)
      (fun _ => false) γ
      ((mapEntry ψ (S.image p) X ≫ edgeMap gaussianUnitI D X T) ≫ hTO) = 0 := fun X hX =>
    homColour_comp_edgeMap_saddle_eq_zero hk
      (fun h => (hs.exists_disorientedAt_off hX h).imp fun x hx => ⟨hx.1, fun r => hflat x hx.2 r⟩)
      _ _
  have hch := congrArg (fun v => homColour (X := ⟨disorientedSmoothing D' (S.image p),
    stateShift D' (S.image p)⟩) (Y := ⟨disorientedSmoothing D O, stateShift D O⟩)
    (fun _ => false) γ (v ≫ hTO)) (hs.chain_eq hg hg' ψ hψ hr h₀)
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sum_comp, map_add, map_sub,
    map_sum, Linear.smul_comp, homColour_smul] at hch
  rw [Finset.sum_eq_zero (fun Y _ => hout Y),
    Finset.sum_eq_zero (fun X hX => hinn X (Finset.mem_filter.1 hX).2), sub_zero, add_zero] at hch
  simp only [Category.assoc] at hch
  rw [homColour_comp, homColour_comp, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _) fun y _ hy => ?_] at hch
  · refine mul_right_cancel₀ (markSign_ne_zero (k := kI) ((dT _).2 rfl)) ?_
    rw [one_mul]
    simp only [Q, E] at hfirst
    simp only [Λ] at hΛ
    linear_combination hch + hΛ - (homColour (fun _ => false) (fun _ => false)
      (mapEntry ψ (S.image p) O)) * hfirst
  · have := hrest y hy
    simp only [Q, E] at this
    linear_combination (homColour (fun _ => false) y (mapEntry ψ (S.image p) O)) * this

end IsCyclicStates

end MirrorThird

/-- Every map that carries the projection before the slide to that after it is worth one, if the
strands point round the triangle at the oriented state. -/
theorem hasValueOne_of_projections_of_cyclic {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI D'} {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hc : D.isPositive (ofMirrorThree M).c = false) (hA : D.isPositive (ofMirrorThree M).a = false)
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h)
    (g : ∀ A J, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI A J)
    (g' : ∀ B' J, StateHom (D := D') (D' := D) GaussianInt gaussianUnitI B' J)
    (hg : ∀ A J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
      ((ofMirrorThree M).IsRetractEntry GaussianInt J A) (g A J))
    (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
        ((ofMirrorThree M).IsSlideEntry GaussianInt J B') (g' B' J))
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    (hinv : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry ψ B' A ≫ g A J = g' B' J) :
    HasValueOne ψ := by
  suffices ∀ (a : StateLayer D 0) (a' : StateLayer D' 0) (ho : IsOrientedState D a.1)
      (ho' : IsOrientedState D' a'.1), haveI := ho.isEmpty_mark; haveI := ho'.isEmpty_mark;
      homColour (X := ⟨disorientedSmoothing D' a'.1, stateShift D' a'.1⟩)
        (Y := ⟨disorientedSmoothing D a.1, stateShift D a.1⟩) (fun _ => false) (fun _ => false)
        (ψ.f 0 a' a) = 1 from
    this _ _ (isOrientedState_orientedState D) (isOrientedState_orientedState D')
  rintro ⟨O, hO0⟩ ⟨O', hO'0⟩ ho ho'
  change IsOrientedState D O at ho
  change IsOrientedState D' O' at ho'
  obtain ⟨hab, hac, hbc⟩ := MirrorThird.corners_ne M
  have hx : (ofMirrorThree M).a ∈ O := by
    simpa [IsDisorientedAt, hA] using ho (ofMirrorThree M).a
  have hz : (ofMirrorThree M).c ∈ O := by
    simpa [IsDisorientedAt, hc] using ho (ofMirrorThree M).c
  set K := (O.erase (ofMirrorThree M).a).erase (ofMirrorThree M).c with hK
  have hs : MirrorThird.IsCyclicStates M K (insert (ofMirrorThree M).b K) _ _
      (insert (ofMirrorThree M).c (insert (ofMirrorThree M).b K)) O _ :=
    { negC := hc
      negA := hA
      dis := fun y => by
        have := ho y
        rcases eq_or_ne y (ofMirrorThree M).a with rfl | h₁
        · simp [IsDisorientedAt, hA, hK]
        rcases eq_or_ne y (ofMirrorThree M).c with rfl | h₂
        · simp [IsDisorientedAt, hc, hK]
        simpa [IsDisorientedAt, hK, h₁, h₂] using this
      eqW := rfl, eqC := rfl, eqN := rfl, eqS := rfl
      eqO := by
        rw [hK, Finset.insert_erase (Finset.mem_erase.2 ⟨hac.symm, hz⟩), Finset.insert_erase hx]
      eqT := rfl }
  have hS' : IsOrientedState D' _ := hs.disoriented_image.2.2
  obtain rfl := ho'.eq hS'
  have := ho.isEmpty_mark
  have := ho'.isEmpty_mark
  have key := hs.homColour_eq_one hg hg' hgd hcol ψ hinv
  rw [EmptyMovie.mapEntry_eq hO'0 hO0] at key
  exact key

end Canon.ClarkMorrisonWalker

end
