import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedColourRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift

/-!
# When a disoriented map is the lift of the normalised class

The cylinder of a colouring turns that colouring into the colour value at the first colour. So,
where comparisons are twisted so at the oriented resolutions, the value of the lift of a formal
entry at the first colours is its coloured value, and a lift up to a unit with value one there is
the lift of the normalised class.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.seamedColour_colourCylinder`;
* `ClarkMorrisonWalker.homColour_plainFunctor_changeRing`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram normalised)

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

/-- A surface upside down has the value with the ends exchanged. -/
theorem seamedColour_reverse (f : DisorientedSurface S T) (x : S.Circle → Bool)
    (y : T.Circle → Bool) : f.reverse.seamedColour y x = f.seamedColour x y := by
  classical
  have hsr : f.reverse.seamRegions = f.seamRegions.map (ComponentData.map swapAtom) := by
    simp only [seamRegions, reverse, Multiset.map_map]
    rfl
  refine Finset.sum_congr rfl fun c _ => congrArg (seamSign c * ·) ?_
  rw [hsr]
  refine (dottedColourValue_map _ _ _).trans (congrArg (dottedColourValue · _) (funext ?_))
  rintro (a | a | a) <;> rfl

variable [IsEmpty S.Mark] {X : Type} [Fintype X] [DecidableEq X] (e : S.Circle ≃ X)
  (c : S.Circle → Bool)

/-- A piece with two colours has value zero. -/
theorem pieceColour_eq_zero {A P : Type} [Fintype A] [DecidableEq P] {κ : A → Bool}
    {piece : A → P} {q : P} (n : ℕ) {a a' : A} (ha : piece a = q) (ha' : piece a' = q)
    (h : κ a ≠ κ a') : pieceColour κ piece q n = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun hb => h ((hb a ha).trans (hb a' ha').symm)

open scoped Classical in
/-- The cylinder of a colouring has value zero between colours unless on each circle they differ
exactly where the colouring is true. -/
theorem seamedColour_colourCylinder_eq_zero {z : X → Bool} {y : S.Circle → Bool} {s : S.Circle}
    (h : z (e s) ≠ (y s ^^ c s)) : (colourCylinder e c).seamedColour z y = 0 := by
  classical
  rw [colourCylinder, seamedColour_ofPieces]
  set piece := cylinderPiece e c with hpiece
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  have hmem : ∀ a, piece a ∈ Finset.univ.image piece := fun a =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  cases hs : c s
  · refine Finset.prod_eq_zero (hmem (inl (e s))) (pieceColour_eq_zero 0
      (a' := inr (inl s)) rfl ?_ ?_)
    · simp [hpiece, cylinderPiece, hs]
    · simpa [sideColour, hs] using h
  · rw [hs, Bool.xor_true] at h
    by_cases hσ : σ ⟨s, hs⟩ = !y s
    · refine Finset.prod_eq_zero (hmem (inl (e s))) (pieceColour_eq_zero 0
        (a' := inr (inr (⟨s, hs⟩, true))) rfl ?_ ?_)
      · simp [hpiece, cylinderPiece]
      · simp only [sideColour, Sum.elim_inl, Sum.elim_inr, cond_true, hσ]
        revert h
        cases z (e s) <;> cases y s <;> decide
    · refine Finset.prod_eq_zero (hmem (inr (inl s))) (pieceColour_eq_zero 0
        (a' := inr (inr (⟨s, hs⟩, false))) rfl ?_ ?_)
      · simp [hpiece, cylinderPiece, hs]
      · simp only [sideColour, Sum.elim_inl, Sum.elim_inr, cond_false]
        revert hσ
        cases σ ⟨s, hs⟩ <;> cases y s <;> decide

open scoped Classical in
/-- The cylinder of a colouring has value one between that colouring and the first colour, and zero
between others and the first colour. -/
theorem seamedColour_colourCylinder (z : X → Bool) :
    (colourCylinder e c).seamedColour z (fun _ => false) =
      if z = c ∘ e.symm then 1 else 0 := by
  classical
  by_cases hz : z = c ∘ e.symm
  · subst hz
    rw [colourCylinder, seamedColour_ofPieces]
    set piece := cylinderPiece e c with hpiece
    rw [if_pos rfl, Finset.sum_eq_single fun _ => true]
    · have hκ : ∀ a, sideColour (S := DisorientedSmoothing.ofCircles X) (T := S) (c ∘ e.symm)
          (fun _ => false) (fun _ : {s : S.Circle // c s = true} => true) a =
            (c (piece a).1 && !(piece a).2) := by
        rintro (x | s | ⟨w, b⟩)
        · simp [sideColour, hpiece, cylinderPiece]
        · simp [sideColour, hpiece, cylinderPiece]
        · cases b <;> simp [sideColour, hpiece, cylinderPiece, w.2]
      rw [seamSign, Finset.prod_eq_one fun w _ => if_pos rfl, one_mul]
      refine Finset.prod_eq_one fun q hq => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
      refine (Finset.sum_eq_single (c (piece a).1 && !(piece a).2) (fun b _ hb => if_neg fun h =>
        hb ((h a rfl).symm.trans (hκ a))) fun h => absurd (Finset.mem_univ _) h).trans ?_
      rw [if_pos fun a' ha' => (hκ a').trans (by rw [ha'])]
      cases hb : (c (piece a).1 && !(piece a).2)
      · simp
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        have hset : ∀ (s : S.Circle) (hs : c s = true), (Finset.univ.filter fun a' =>
            piece a' = (s, false)) = {inl (e s), inr (inr (⟨s, hs⟩, true))} := by
          intro s hs
          ext a'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h
            rcases a' with x | s' | ⟨w, b⟩ <;> simp [hpiece, cylinderPiece] at h
            · exact .inl (by rw [← h, e.apply_symm_apply])
            · exact absurd (h.1.symm ▸ h.2 : c s = false) (by simp [hs])
            · obtain ⟨rfl, rfl⟩ := h
              exact .inr rfl
          · rintro (rfl | rfl) <;> simp [hpiece, cylinderPiece]
        rw [show piece a = ((piece a).1, false) from Prod.ext rfl hb.2, hset _ hb.1,
          Finset.card_pair (by simp)]
        norm_num
    · intro σ _ hσ
      obtain ⟨w, hw⟩ := Function.ne_iff.1 hσ
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_image.2 ⟨inl (e w.1), Finset.mem_univ _, rfl⟩) (pieceColour_eq_zero 0
          (a := inl (e w.1)) (a' := inr (inr (w, true))) rfl ?_ ?_))
      · simp [hpiece, cylinderPiece]
      · simp [sideColour, w.2, Bool.eq_false_iff.2 hw]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg hz]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hz
    exact seamedColour_colourCylinder_eq_zero e c (s := e.symm x) (by simpa using hx)

end DisorientedSurface

/-- The value of a morphism between markless diagrams under colours of their circles. -/
def homColour {X Y : UndottedDisorientedCob GaussianInt gaussianUnitI} [IsEmpty X.smoothing.Mark]
    [IsEmpty Y.smoothing.Mark] (x : X.smoothing.Circle → Bool) (y : Y.smoothing.Circle → Bool) :
    (X ⟶ Y) →+ ℂ :=
  AddMonoidHom.mk' (fun f => localColour x y f.1) fun f g => _root_.map_add
      (localColour x y) f.1 g.1

/-- The value of a composite is the sum over the colours in the middle. -/
theorem homColour_comp {X Y Z : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Y.smoothing.Mark] [IsEmpty Z.smoothing.Mark] (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) :
    homColour x z (f ≫ g) = ∑ y, homColour x y f * homColour y z g :=
  localColour_comp f.1 g.1 x z

/-- Scalars come out through `i ↦ i`. -/
theorem homColour_smul {X Y : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [IsEmpty Y.smoothing.Mark] (c : GaussianInt) (f : X ⟶ Y)
    (x : X.smoothing.Circle → Bool) (y : Y.smoothing.Circle → Bool) :
    homColour x y (c • f) = GaussianInt.toComplex c * homColour x y f :=
  localColour_smul x y c f.1

instance (X : BarNatan.UndottedCob GaussianInt 0) :
    IsEmpty ((plainFunctor GaussianInt gaussianUnitI).obj X).smoothing.Mark :=
  inferInstanceAs (IsEmpty Empty)

/-- Integral combinations of cobordisms go to surfaces of the same values. -/
theorem homColour_plainFunctor_changeRing {X Y : BarNatan.UndottedCob ℤ 0} (u : X ⟶ Y)
    (x : X.smoothing.Circle → Bool) (y : Y.smoothing.Circle → Bool) :
    homColour (X := (plainFunctor GaussianInt gaussianUnitI).obj
          ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).obj X))
        (Y := (plainFunctor GaussianInt gaussianUnitI).obj
          ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).obj Y)) x y
        ((plainFunctor GaussianInt gaussianUnitI).map
          ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map u)) =
      GaussianInt.toComplex (undottedColour x y Fin.elim0 u) := by
  obtain ⟨u, hu⟩ := u
  show localColour (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
      (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) x y
      (plainLocalHom GaussianInt gaussianUnitI X.smoothing Y.smoothing
        (changeLocalHom (Int.castRingHom GaussianInt) _ _ u)) =
    GaussianInt.toComplex (colourHom x y Fin.elim0 u)
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [_root_.map_add, ha, hb]
  | smul c a _ ha =>
    rw [map_smulₛₗ, map_smul, localColour_smul, map_smul, zsmul_eq_mul, _root_.map_mul, ha]
    simp
  | mem w hw =>
    obtain ⟨f, hf, rfl⟩ := hw
    rw [changeLocalHom_localClass, plainLocalHom_localClass, colourHom_localClass]
    erw [localColour_ofSurface]
    erw [seamedColour_plainSurface (S := DisorientedSmoothing.ofCircles X.smoothing.Circle)
      (T := DisorientedSmoothing.ofCircles Y.smoothing.Circle) (circlesCobordism f) hf]
    refine congrArg _ ?_
    rfl

namespace FormalComparison

attribute [local instance] Mat_.linear

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero GaussianInt gaussianUnitI D} {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD)
  (κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD')
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  [IsEmpty (disorientedSmoothing D B).Mark] [IsEmpty (disorientedSmoothing D' B').Mark]

open scoped Classical in
/-- The comparison at a markless state is twisted by a colouring: at the first colour it has value
one under that colouring and zero under others. -/
structure IsTwistedAt (B : Finset (Fin D.numCrossings))
    [IsEmpty (disorientedSmoothing D B).Mark] (k : (stateSmoothing hD B).Circle → Bool) : Prop where
  /-- The values of the isomorphism. -/
  hom_eq : ∀ z, homColour z (fun _ => false) (κ.iso B).hom = if z = k then 1 else 0
  /-- The values of its inverse. -/
  inv_eq : ∀ z, homColour (fun _ => false) z (κ.iso B).inv = if z = k then 1 else 0

variable {κ κ'}

/-- The value of a lifted entry at the first colours is the coloured value of the entry. -/
theorem IsTwistedAt.homColour_entry {k : (stateSmoothing hD B).Circle → Bool}
    {k' : (stateSmoothing hD' B').Circle → Bool} (hk : κ.IsTwistedAt B k)
    (hk' : κ'.IsTwistedAt B' k') (x : LinkHomology.StateHom ℤ hD hD' B B') :
    homColour (fun _ => false) (fun _ => false)
        (κ.entry κ' ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map x)) =
      GaussianInt.toComplex (undottedColour k k' Fin.elim0 x) := by
  classical
  show homColour (fun _ => false) (fun _ => false) ((κ.iso B).inv ≫
    (plainFunctor GaussianInt gaussianUnitI).map
      ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map x) ≫ (κ'.iso B').hom) = _
  refine (homColour_comp _ _ _ _).trans ((Finset.sum_eq_single k
    (fun z _ hz => mul_eq_zero_of_left ((hk.inv_eq z).trans (if_neg hz)) _)
    fun hn => absurd (Finset.mem_univ _) hn).trans ?_)
  refine ((congrArg (· * _) ((hk.inv_eq k).trans (if_pos rfl))).trans (one_mul _)).trans ?_
  refine (homColour_comp _ _ _ _).trans ((Finset.sum_eq_single k'
    (fun z _ hz => mul_eq_zero_of_right _ ((hk'.hom_eq z).trans (if_neg hz)))
    fun hn => absurd (Finset.mem_univ _) hn).trans ?_)
  exact ((congrArg (_ * ·) ((hk'.hom_eq k').trans (if_pos rfl))).trans (mul_one _)).trans
    (homColour_plainFunctor_changeRing x k k')

end FormalComparison

end Canon.ClarkMorrisonWalker

end
