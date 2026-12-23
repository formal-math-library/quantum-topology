import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateReverse

/-!
# The surfaces of a third move in the second configuration, upside down

The projections of a third move in the second configuration are surfaces upside down. These are
spanned from below where each slot before the slide reaches a way out, they keep colours and, with
all regions of degree zero, have trivial weight.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.hasWeight_reverse_slide`,
  `ClarkMorrisonWalker.IsFramedPair.spansFromBelow_swap`;
* `ClarkMorrisonWalker.IsFramedPair.isColouredBy_of_isMinimalSeamSurface_mirror`;
* `ClarkMorrisonWalker.not_isColouredBy_reverse_toggle`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair IsOut)
open Triangle (ofMirrorThree)
open Sum DisorientedSurface

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} {f f' : DisorientedSurface S T}
  {cS : S.Circle ⊕ S.Mark × Bool → Bool} {cT : T.Circle ⊕ T.Mark × Bool → Bool}

/-- Homeomorphic surfaces have the same colours. -/
theorem IsHomeomorphic.isColouredBy (h : f.IsHomeomorphic f') (hf : f.IsColouredBy cS cT) :
    f'.IsColouredBy cS cT := by
  obtain ⟨e, he, hreg⟩ := h
  obtain ⟨c, hc, hS, hT⟩ := hf
  have key : ∀ x, atomColour cS cT (c ∘ e.symm) (renameSeams e x) = atomColour cS cT c x := by
    rintro (x | x | ⟨z, b⟩) <;> simp [renameSeams, atomColour]
  refine ⟨c ∘ e.symm, fun R hR x hx y hy => ?_, fun m b => ?_, fun m b => ?_⟩
  · rw [← hreg] at hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact ((key x).trans (hc Q hQ x hx' y hy')).trans (key y).symm
  · rw [← he]
    exact (key (inr (inr (_, b)))).trans (hS m b)
  · rw [← he]
    exact (key (inr (inr (_, b)))).trans (hT m b)

/-- Colours of a surface upside down are colours of the surface. -/
theorem IsColouredBy.of_reverse (h : f.reverse.IsColouredBy cT cS) : f.IsColouredBy cS cT := by
  obtain ⟨c, hc, hT, hS⟩ := h
  have key : ∀ x, atomColour cT cS c (swapAtom x) = atomColour cS cT c x := by
    rintro (x | x | x) <;> rfl
  refine ⟨c, fun R hR x hx y hy => ?_, hS, hT⟩
  exact ((key x).symm.trans (hc _ (Multiset.mem_map_of_mem _ hR) _
    (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy))).trans (key y)

end DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- A surface from a markless state whose upper marks are at one crossing is capped. -/
theorem isCapped_of_forall [IsEmpty (StateMark D B)]
    (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B'))
    {c : Fin D'.numCrossings} (huniq : ∀ x, IsDisorientedAt D' B' x → x = c) : f.IsCapped := by
  intro m
  have hne : f.mate (inr m) ≠ inr m := f.mate_ne _
  rcases he : f.mate (inr m) with o | ⟨⟨x, hx⟩, b⟩
  · exact isEmptyElim (α := StateMark D B) o
  rw [he] at hne
  obtain ⟨⟨y, hy⟩, t⟩ := m
  obtain rfl : y = c := huniq y hy
  obtain rfl : x = y := huniq x hx
  cases b <;> cases t <;> first | rfl | exact absurd rfl hne

/-- Seams along crossings, with the ends exchanged, run along the inverse bijection. -/
theorem crossingMate_swap (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    (fun m => (crossingMate σ B B' m.swap).swap) = crossingMate σ.symm B' B := by
  funext m
  rcases m with ⟨⟨x, hx⟩, t⟩ | ⟨⟨x, hx⟩, t⟩ <;>
    simp only [crossingMate, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_symm] <;> split <;> rfl

variable {F : Frame} {π : Pair} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')

include hP hjoin

/-- Upside down the surfaces of such a pair are spanned from below, if each slot before the slide
reaches a way out. -/
theorem spansFromBelow_swap (hnear : ReachesOut π.lower)
    {mate : StateMark D' B' ⊕ StateMark D B → StateMark D' B' ⊕ StateMark D B}
    (h : IsSeamPairing (S := disorientedSmoothing D' B') (T := disorientedSmoothing D B) mate) :
    (stateSurface h fun z z' => join z'.swap z.swap).SpansFromBelow :=
  spansFromBelow_stateSurface h
    (fun x => by
      obtain ⟨y, Q, hyQ, hxy⟩ := hP.exists_joined_lower φ hnear x
      exact ⟨Q, y, (hjoin _ _).2 hyQ, hxy⟩)
    fun i => ⟨inr (φ i), (hjoin _ _).2 ⟨_, .inr (fun x _ => Sum.inr_ne_inl), rfl, rfl⟩⟩

/-- Upside down, a coloured surface of the pair with seams along crossings and of Euler
characteristic zero has trivial weight, between states disoriented alike. -/
theorem hasWeight_reverse_slide (hslid : π.slid = true) (hlow : ReachesOut π.lower)
    (hupp : ReachesOut π.upper) {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hdis : ∀ c, IsDisorientedAt D' B' (σ c) ↔ IsDisorientedAt D B c)
    (hχ : (stateSurface (isSeamPairing_crossingMate σ B B') join).eulerChar = 0)
    {cS : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool → Bool}
    {cT : (disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool → Bool}
    (hcol : (stateSurface (isSeamPairing_crossingMate σ B B') join).IsColouredBy cS cT) :
    (stateSurface (isSeamPairing_crossingMate σ.symm B' B)
      fun z z' => join z'.swap z.swap).HasWeight cT cS 1 0 := by
  have hhom := isHomeomorphic_reverse_stateSurface (isSeamPairing_crossingMate σ B B')
    (isSeamPairing_crossingMate σ.symm B' B) (join := join)
    (join' := fun z z' => join z'.swap z.swap)
    (fun m => (congrFun (crossingMate_swap σ B B') m.swap).symm.trans
      (congrArg (fun o => (crossingMate σ B B' o).swap) (Sum.swap_swap m)))
    fun _ _ => Iff.rfl
  refine hasWeight_stateSurface_of_degree_eq_zero (hhom.isColouredBy hcol.reverse) fun R hR =>
    region_degree_eq_zero_stateSurface_crossingMate
      (fun x => by rw [← hdis (σ.symm x), σ.apply_symm_apply]) (fun s => ?_) (fun s => ?_) ?_ hR
  · obtain ⟨p, q, hpq, hl⟩ := hP.exists_liesOn_upper φ hjoin hslid hupp s
    exact ⟨q, p, hpq, hl⟩
  · obtain ⟨p, q, hpq, hl⟩ := hP.exists_liesOn_lower φ hjoin hlow s
    exact ⟨q, p, hpq, hl⟩
  · rw [← hhom.eulerChar_eq]
    exact Eq.trans (by
      simp [DisorientedSurface.eulerChar, DisorientedSurface.reverse, Function.comp_def]) hχ

end IsFramedPair

/-- Colourings that agree at the points joined across a slide of the second configuration colour
its local surfaces. -/
theorem IsFramedPair.isColouredBy_of_isMinimalSeamSurface_mirror
    {M : ReidemeisterThreeData D.mirror D'.mirror} {i : Fin 7}
    (hP : IsFramedPair D D' B B' M.mirrorThreeFrame (Pair.ofMove i) M.mirrorCorners₃ M.mirrorBase
      M.mirrorSlidCorners₃ M.mirrorSlidBase M.mirrorPosition M.mirrorSlideEquiv)
    {k : PointColouring D} {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ P, IsJoinedPoint false M.mirrorThreeFrame M.mirrorCorners₃ M.mirrorBase P →
      k' (Sum.map M.mirrorSlideEquiv (finCongr M.numFreeCircles_eq) P) = k P)
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
      (ofMirrorThree M).slideOuter B B' f) :
    f.IsColouredBy (stateColour k B) (stateColour k' B') := by
  obtain ⟨μ, hμ, rfl, -, -, hkept⟩ := hP.exists_mate_of_isMinimalSeamSurface
    (finCongr M.numFreeCircles_eq) (M.mirror_slideOuter_iff hP) M.mem_mirror_corners_iff hf
  exact hP.isColouredBy _ hμ (fun m hm => (hkept m hm).colour_eq) hk hk' hkk
    (M.mirror_slideOuter_iff hP)

/-- The correction of the projection at a straight oriented state has no colours below the first
ones above, if the first corner is positive. -/
theorem not_isColouredBy_reverse_toggle {M : ReidemeisterThreeData D.mirror D'.mirror}
    {O : Finset (Fin D.numCrossings)} [IsEmpty (StateMark D O)]
    (hst : (ofMirrorThree M).IsStraight O)
    (hB : D.isPositive (ofMirrorThree M).b = false)
    {mate : StateMark D O ⊕ StateMark D ((ofMirrorThree M).toggle O) →
      StateMark D O ⊕ StateMark D ((ofMirrorThree M).toggle O)}
    (hm : IsSeamPairing (S := disorientedSmoothing D O)
      (T := disorientedSmoothing D ((ofMirrorThree M).toggle O)) mate)
    (cT : (disorientedSmoothing D ((ofMirrorThree M).toggle O)).Circle ⊕
      StateMark D ((ofMirrorThree M).toggle O) × Bool → Bool) :
    ¬(stateSurface hm (ofMirrorThree M).keepOuter).reverse.IsColouredBy cT
      (Sum.elim (fun _ => false) fun m => isEmptyElim (α := StateMark D O) m.1) := fun h => by
  refine (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hst).1.not_isColouredBy_correction
    ?_ (fun P hP => ⟨_, (M.isOuterPoint_mirror_oldSides_iff _).2 hP, rfl, rfl⟩) hm cT h.of_reverse
  have hb : (ofMirrorThree M).b ∈ O := of_decide_eq_true hst.2.2
  show IsDisorientedAt D ((ofMirrorThree M).toggle O) (ofMirrorThree M).b
  have : (ofMirrorThree M).b ∉ (ofMirrorThree M).toggle O := by
    simp [Triangle.toggle, Finset.mem_symmDiff, hb]
  simp [IsDisorientedAt, hB, this]

end Canon.ClarkMorrisonWalker

end
