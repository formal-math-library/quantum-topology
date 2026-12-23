import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnCycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCriterion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison

/-!
# The comparisons of drawn diagrams

A drawn diagram has the colouring by winding parity, canonical at the oriented resolution, whose
disoriented smoothing has no marks. So it has a comparison with its formal bracket that forgets
marks at every state and is twisted by the colouring at the oriented resolution, where it turns
the colour cycle into the first colours.

## Main results

* `ClarkMorrisonWalker.exists_formalComparison_isTwistedAt`: such a comparison exists;
* `ClarkMorrisonWalker.exists_drawnComparison`: one for each drawn diagram.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}

/-- The oriented resolution has no marks. -/
instance isEmpty_mark_orientedLayer :
    IsEmpty (disorientedSmoothing D (ofLinkDiagram D).orientedLayer.1).Mark :=
  ⟨fun m => by
    obtain ⟨⟨c, hc⟩, t⟩ := m
    revert hc
    show IsDisorientedAt D (Finset.univ.filter fun c => D.isPositive c = false) c → False
    cases hp : D.isPositive c <;> simp [IsDisorientedAt, hp]
    exact Finset.mem_univ c⟩

variable {B : Finset (Fin D.numCrossings)}

/-- Without marks the circles of the smoothing are those of the state. -/
theorem bijective_stateCircle [IsEmpty (disorientedSmoothing D B).Mark] :
    Function.Bijective fun s : (disorientedSmoothing D B).Circle => stateCircle hD (inl s) := by
  refine ⟨fun s s' h => ?_, fun C => ?_⟩
  · have e := rel_of_stateCircle_eq (hD := hD)
      (Setoid.ker fun x : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool =>
        Sum.elim some (fun _ => none) x)
      (fun y => isEmptyElim (α := (disorientedSmoothing D B).Mark) y.1)
      (fun m => isEmptyElim (α := (disorientedSmoothing D B).Mark) m) h
    exact Option.some.inj e
  · obtain ⟨P, rfl⟩ := UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD C
    obtain ⟨x, hx⟩ := exists_liesOn B P
    rcases x with s | ⟨m, -⟩
    exacts [⟨s, stateCircle_eq hx⟩, isEmptyElim (α := (disorientedSmoothing D B).Mark) m]

/-- A colour of the circles of a state is read at any cell on the circle. -/
theorem circleValue_stateCircle {k : PointColouring D}
    (hk : IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (a : (disorientedSmoothing D (ofLinkDiagram D).orientedLayer.1).Circle ⊕
      StateMark D (ofLinkDiagram D).orientedLayer.1 × Bool) :
    LinkHomology.circleValue hD (ofLinkDiagram D).orientedLayer.1 k (stateCircle hD a) =
      stateColour k _ a :=
  hk.eq_of_closedCircleOf_eq (Function.surjInv_eq _ _)

/-- The values of the identity. -/
theorem homColour_id {X : UndottedDisorientedCob GaussianInt gaussianUnitI}
    [IsEmpty X.smoothing.Mark] [DecidableEq (X.smoothing.Circle → Bool)]
    (x y : X.smoothing.Circle → Bool) : homColour x y (𝟙 X) = if x = y then 1 else 0 := by
  show localColour x y (𝟙 (DisorientedLocalCob.of X.smoothing)) = _
  rw [show 𝟙 (DisorientedLocalCob.of X.smoothing) = DisorientedLocalCob.ofSurface
    (DisorientedSurface.refl X.smoothing) from
      ((CategoryTheory.Quotient.functor _).map_id (Free.of GaussianInt X.smoothing)).symm,
    localColour_ofSurface, seamedColour_refl]
  congr 1

/-- A comparison that is the coloured cylinder at a state without marks is twisted by its
colouring there. -/
theorem FormalComparison.isTwistedAt_of_colourCylinder
    {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
    [IsEmpty (disorientedSmoothing D B).Mark]
    (e : (disorientedSmoothing D B).Circle ≃ (stateSmoothing hD B).Circle)
    (c : (disorientedSmoothing D B).Circle → Bool)
    (h : (κ.iso B).hom = UndottedDisorientedCob.ofSurface
      (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
      (Y := ⟨disorientedSmoothing D B, stateShift D B⟩)
      (colourCylinder e c) (isUndotted_colourCylinder e c)) :
    κ.IsTwistedAt B (c ∘ e.symm) := by
  classical
  have hom : ∀ z y, homColour z y (κ.iso B).hom = (colourCylinder e c).seamedColour z y := by
    intro z y
    rw [h]
    exact localColour_ofSurface _ _ _
  refine ⟨fun z => (hom z _).trans ((seamedColour_colourCylinder e c z).trans ?_), fun z => ?_⟩
  · congr 1
  · have hval : (colourCylinder e c).seamedColour (c ∘ e.symm) (fun _ => false) = 1 :=
      (seamedColour_colourCylinder e c _).trans (if_pos rfl)
    have key := (homColour_comp (κ.iso B).hom (κ.iso B).inv (c ∘ e.symm) z).symm.trans
      ((congrArg _ (κ.iso B).hom_inv_id).trans (homColour_id _ _))
    rw [Finset.sum_eq_single fun _ => false] at key
    · exact ((one_mul _).symm.trans ((congrArg (· * _) (hval.symm.trans (hom _ _).symm)).trans
        key)).trans (if_congr eq_comm rfl rfl)
    · intro y _ hy
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hy
      refine mul_eq_zero_of_left ((hom _ _).trans
        (seamedColour_colourCylinder_eq_zero e c (s := s) ?_)) _
      rw [Bool.eq_true_of_not_eq_false hs]
      simp
      exact congrArg c (e.symm_apply_apply s)
    · exact fun hn => absurd (Finset.mem_univ _) hn

/-- A functor that forgets no value kills no scalar multiple of two successive edges but zero,
where two is no zero divisor. -/
theorem eq_zero_of_smul_map_edgeEntry_comp {R : Type} [CommRing R] {ω : Rˣ}
    {G : UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Linear R]
    [IsValueFaithful G] (h2 : ∀ c : R, 2 * c = 0 → c = 0) (B : Finset (Fin D.numCrossings))
    (a c : Fin D.numCrossings) (ha : a ∉ B) (hc : c ∉ B) (hac : a < c) (r : R)
    (h : r • G.map (edgeEntry R hD B (insert a B) ≫
      edgeEntry R hD (insert a B) (insert c (insert a B))) = 0) : r = 0 :=
  eq_zero_of_smul_edgeEntry_comp h2 (Finset.covBy_insert ha)
    (Finset.covBy_insert fun h => (Finset.mem_insert.1 h).elim hac.ne' hc)
    (IsValueFaithful.localValue_eq_zero _ ((G.map_smul _ _).trans h))

/-- **A drawn diagram has a comparison** that forgets marks at every state and is twisted by the
colouring at the oriented resolution. -/
theorem exists_formalComparison_isTwistedAt {k : PointColouring D}
    (hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k) :
    ∃ κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD,
      (∀ B, κ.IsColouredAt k B) ∧
        κ.IsTwistedAt (ofLinkDiagram D).orientedLayer.1 (hk.colourCycle hD).colour := by
  obtain ⟨κ, hκ, hcyl⟩ := exists_formalComparison (hD := hD) (ω := gaussianUnitI)
    (by decide) hk
    (eq_zero_of_smul_map_edgeEntry_comp fun c hc => by simpa using hc)
    (ofLinkDiagram D).orientedLayer.1
  let e := Equiv.ofBijective _ (bijective_stateCircle (hD := hD)
    (B := (ofLinkDiagram D).orientedLayer.1))
  refine ⟨κ, hκ, ?_⟩
  have h := FormalComparison.isTwistedAt_of_colourCylinder e _ (hcyl e fun s => rfl)
  refine cast (congrArg (κ.IsTwistedAt _) (funext fun C => ?_)) h
  obtain ⟨s, rfl⟩ := e.surjective C
  refine (congrArg (fun t => stateColour k _ (inl t)) (e.symm_apply_apply s)).trans ?_
  exact (circleValue_stateCircle hk.toIsColoured (inl s)).symm

/-- **Drawn diagrams have comparisons** that forget marks and turn the colour cycles of the
winding colours into the first colours. -/
theorem exists_drawnComparison :
    ∃ κ : ∀ X : DrawnDiagram,
        FormalComparison (plainFunctor GaussianInt gaussianUnitI) X.drawing.isPlanar_ofLinkDiagram,
      ∀ X : DrawnDiagram, (∀ B, (κ X).IsColouredAt (windingColour X) B) ∧
        (κ X).IsTwistedAt (ofLinkDiagram X.diagram).orientedLayer.1
          (windingCycle X).colour := by
  choose κ hκ using fun X : DrawnDiagram => exists_formalComparison_isTwistedAt
    (hD := X.drawing.isPlanar_ofLinkDiagram) (isCanonicalColour_windingColour X)
  exact ⟨κ, hκ⟩

end Canon.ClarkMorrisonWalker

end
