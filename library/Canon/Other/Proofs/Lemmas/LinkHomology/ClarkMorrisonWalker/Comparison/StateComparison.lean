import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EdgeUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateEntry
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateIso
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepLabels

/-!
# The comparison of a coloured diagram

Let `ω ^ 2 = -1`. The surfaces that forget the marks of the states of a planar diagram with a
colouring canonical at the oriented resolution carry each edge of the formal bracket to a unit
times that of the disoriented complex. So, if only zero kills the composites of two edges, scalar
multiples of them are a comparison, which at a state without marks may be the coloured cylinder
itself.

## Main definitions

* `ClarkMorrisonWalker.FormalComparison.IsColouredAt`: an isomorphism is a unit times surfaces
  that forget marks.

## Main results

* `ClarkMorrisonWalker.exists_unit_map_edgeEntry`;
* `ClarkMorrisonWalker.exists_formalComparison`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {k : PointColouring D}

/-- The comparison is, at the state, units times surfaces that forget marks and their inverses. -/
def FormalComparison.IsColouredAt (κ : FormalComparison (plainFunctor R ω) hD)
    (k : PointColouring D) (B : Finset (Fin D.numCrossings)) : Prop :=
  ∃ (P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (disorientedSmoothing D B))
    (Q : DisorientedSurface (disorientedSmoothing D B)
      (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle))
    (h : IsColouredIso (markCircle hD B) (stateColour k B) P Q),
    (∃ w : Rˣ, (κ.iso B).hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P h.isUndotted_hom) ∧
    ∃ w : Rˣ, (κ.iso B).inv = (w : R) •
      UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩) Q h.isUndotted_inv

/-- Isomorphisms that forget marks carry an edge of the formal bracket to a unit times that of the
disoriented complex. -/
theorem exists_unit_map_edgeEntry (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    {B C : Finset (Fin D.numCrossings)} (hBC : B ⋖ C)
    {P Q P' Q'} (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD C) (stateColour k C) P' Q')
    (e : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω))
    (e' : (plainFunctor R ω).obj ⟨stateSmoothing hD C⟩ ≅
      (⟨disorientedSmoothing D C, stateShift D C⟩ : UndottedDisorientedCob R ω))
    (hhom : ∃ w : Rˣ, e.hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, e'.inv = (w : R) •
      UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D C, stateShift D C⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD C⟩) Q' hP'.isUndotted_inv) :
    ∃ v : Rˣ, (plainFunctor R ω).map (edgeEntry R hD B C) ≫ e'.hom =
      (v : R) • (e.hom ≫ edgeMap ω D B C) := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hBC
  have hE : IsEdge B (insert a B) :=
    ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem ha⟩
  have hdeg : (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD (insert a B))
      (fun C C' => ∃ p q, p = q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD (insert a B) q = C') fun _ => 0).degree = -1 := by
    rw [← degree_stateSaddle hD hBC]
    refine congrArg Cobordism.degree (Cobordism.ext (Eq.trans ?_
      (spanned_components_stateSaddle hD hBC)))
    refine congrArg (fun H => (Cobordism.spanned (S := stateSmoothing hD B)
      (T := stateSmoothing hD (insert a B)) _ H).components) (funext fun x => ?_)
    rcases x with x | x | x
    · rfl
    · show 0 = (Finset.filter (fun q => closedCircleOf hD (insert a B) q = x)
        (∅ : Finset (MarkedPoint D.toUnorientedDiagram))).card
      exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)).symm
    · rfl
  obtain ⟨u, hu⟩ := exists_unit_ofSurface_eq_map hω hP hP' e e' hhom hinv
    (Y := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B (insert a B)) (samePoint D))
    (isUndotted_ofLinks _ _) (spans_stateSurface _)
    ((isCarried_self D).isColouredBy_stateSurface hk hk
      (fun e P Q hP hQ => congrArg k ((Option.some.inj hQ).symm.trans (Option.some.inj hP)))
      (isCarried_self D).samePoint_iff B (insert a B)) Eq
    ((isCarried_self D).isLabelledBy_iff (isCarried_self D).samePoint_iff fun P Q =>
      ⟨fun h => ⟨P, rfl, congrArg some h⟩,
        fun ⟨e, hP, hQ⟩ => (Option.some.inj hP).symm.trans (Option.some.inj hQ)⟩)
    ((eulerChar_stateSurface_edge hBC).trans hdeg.symm)
  have hd : edgeMap ω D B (insert a B) =
      ((edgeSign D B (insert a B) : R) * u) • (e.inv ≫ (plainFunctor R ω).map
        (pointSurface R hD hD B (insert a B) Eq) ≫ e'.hom) := by
    rw [← smul_smul]
    exact (if_pos hE).trans (congrArg ((edgeSign D B (insert a B) : R) • ·) hu)
  have hf : edgeEntry R hD B (insert a B) = ((-1) ^ (B.filter fun c => c < a).card : R) •
      pointSurface R hD hD B (insert a B) Eq :=
    (edgeEntry_eq hD hBC (Finset.insert_sdiff_cancel ha)).trans
      (congrArg (_ • ·) (pointSurface_eq_stateSaddle R hD hBC).symm)
  obtain ⟨s, hs⟩ : IsUnit ((edgeSign D B (insert a B) : R) * u) :=
    IsUnit.mul ((IsUnit.pow _ (isUnit_one.neg : IsUnit (-1 : ℤ))).map (Int.castRingHom R)) u.isUnit
  obtain ⟨t, ht⟩ : IsUnit ((-1) ^ (B.filter fun c => c < a).card : R) := isUnit_one.neg.pow _
  refine ⟨t * s⁻¹, ?_⟩
  refine Eq.trans (congrArg (fun z => (plainFunctor R ω).map z ≫ e'.hom)
    (hf.trans (congrArg (· • _) ht.symm))) (Eq.trans ?_ (congrArg (fun z => _ • (e.hom ≫ z))
      (hd.trans (congrArg (· • _) hs.symm))).symm)
  refine (congrArg (· ≫ e'.hom) ((plainFunctor R ω).map_smul _ _)).trans
    ((Linear.smul_comp _ _ _ _ _ _).trans (Eq.trans ?_ ((congrArg _
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (e.hom_inv_id_assoc _)))).trans
        (smul_smul _ _ _)).symm))
  rw [← Units.val_mul, inv_mul_cancel_right]

/-- **A comparison exists**: the surfaces that forget marks, each times a unit, are one, and at a
chosen state without marks the surface may be the coloured cylinder. -/
theorem exists_formalComparison (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hsquare : ∀ (B : Finset (Fin D.numCrossings)) (a c : Fin D.numCrossings),
      a ∉ B → c ∉ B → a < c → ∀ r : R,
      r • (plainFunctor R ω).map (edgeEntry R hD B (insert a B) ≫
        edgeEntry R hD (insert a B) (insert c (insert a B))) = 0 → r = 0)
    (O : Finset (Fin D.numCrossings)) :
    ∃ κ : FormalComparison (plainFunctor R ω) hD, (∀ B, κ.IsColouredAt k B) ∧
      ∀ [IsEmpty (disorientedSmoothing D O).Mark]
        (e : (disorientedSmoothing D O).Circle ≃ (stateSmoothing hD O).Circle),
        (∀ s, e s = stateCircle hD (inl s)) →
          (κ.iso O).hom = UndottedDisorientedCob.ofSurface
            (X := (plainFunctor R ω).obj ⟨stateSmoothing hD O⟩)
            (Y := ⟨disorientedSmoothing D O, stateShift D O⟩)
            (colourCylinder e fun s => stateColour k O (inl s))
            (isUndotted_colourCylinder e _) := by
  choose P Q hPQ hcyl u hu hu' using fun B => exists_isColouredIso_state (ω := ω) hD hk hω
    (subset_refl (dottedNeckRelations R ω)) B
  have hu₁ : ∀ B : Finset (Fin D.numCrossings), UndottedDisorientedCob.ofSurface
      (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
      (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) (P B) (hPQ B).isUndotted_hom ≫
        UndottedDisorientedCob.ofSurface (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩) (Q B)
          (hPQ B).isUndotted_inv = (u B : R) • 𝟙 _ := fun B => Subtype.ext (hu B)
  have hu₂ : ∀ B, UndottedDisorientedCob.ofSurface
      (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩) (Q B) (hPQ B).isUndotted_inv ≫
        UndottedDisorientedCob.ofSurface (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) (P B)
          (hPQ B).isUndotted_hom = (u B : R) • 𝟙 _ := fun B => Subtype.ext (hu' B)
  let iso : ∀ B : Finset (Fin D.numCrossings), (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω) := fun B =>
    { hom := UndottedDisorientedCob.ofSurface (P B) (hPQ B).isUndotted_hom
      inv := (((u B)⁻¹ : Rˣ) : R) •
        UndottedDisorientedCob.ofSurface (Q B) (hPQ B).isUndotted_inv
      hom_inv_id := (Linear.comp_smul _ _ _ _ _ _).trans
        ((congrArg (_ • ·) (hu₁ B)).trans (by
          refine (smul_smul _ ((u B : Rˣ) : R) (𝟙 _)).trans ?_
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]))
      inv_hom_id := (Linear.smul_comp _ _ _ _ _ _).trans
        ((congrArg (_ • ·) (hu₂ B)).trans (by
          refine (smul_smul _ ((u B : Rˣ) : R) (𝟙 _)).trans ?_
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])) }
  have hinv : ∀ B : Finset (Fin D.numCrossings), ∃ w : Rˣ, (iso B).inv = (w : R) •
      UndottedDisorientedCob.ofSurface (Q B) (hPQ B).isUndotted_inv := fun B => ⟨_, rfl⟩
  obtain ⟨κ, hO, hκ⟩ := exists_formalComparison_of_edges iso
    (fun B => Submodule.subset_span ⟨P B, (hPQ B).isUndotted_hom, (hPQ B).eulerChar_hom, rfl⟩)
    (fun B => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Q B, (hPQ B).isUndotted_inv, (hPQ B).eulerChar_inv, rfl⟩))
    (fun B a ha => exists_unit_map_edgeEntry hω hk (Finset.covBy_insert ha) (hPQ B) (hPQ _) _ _
      ⟨1, (one_smul R _).symm.trans (by rw [Units.val_one])⟩ (hinv _)) hsquare O
  refine ⟨κ, fun B => ⟨_, _, hPQ B, hκ B, ?_⟩, fun e he => hO.trans ?_⟩
  · obtain ⟨w, hw⟩ := hκ B
    refine ⟨w⁻¹ * (u B)⁻¹, (cancel_epi (κ.iso B).hom).1 ?_⟩
    rw [Iso.hom_inv_id]
    refine ((congrArg (· ≫ _) hw).trans ?_).symm
    refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg _
      (Linear.comp_smul _ _ _ _ _ _)).trans ((congrArg (fun z => _ • (_ • z))
        (hu₁ B)).trans ?_))
    refine (smul_smul _ _ _).trans ((smul_smul _ ((u B : Rˣ) : R) (𝟙 _)).trans ?_)
    rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  · exact Subtype.ext (congrArg DisorientedLocalCob.ofSurface (hcyl O e he))

end Canon.ClarkMorrisonWalker

end
