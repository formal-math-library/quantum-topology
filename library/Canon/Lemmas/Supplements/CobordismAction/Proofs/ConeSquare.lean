import Canon.CobordismSingularities.Proofs.CobordismHypothesis

/-!
# The square of the cones

By the cobordism hypothesis with singularities a field theory on the bordisms of a framed datum is
one on the bordisms without the deepest stratum together with an arrow out of the unit for every
label of that stratum, into the value of the link.  As a statement on diagrams: for a target with
duals the bordisms of the datum are the pushout of the bordisms of the shorter datum and of one
arrow for every cone, along the links.

## Main results

* `CobordismSingularities.isWeakEquivalence_lift_evalCells_iff`: functors are pairs exactly when
  the square of the cells is cocartesian.
* `CobordismSingularities.SingularityDatum.isCocartesianFor_cones`: the square of the cones of a
  datum.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (sigmaMap IsTarget isTarget_of_isSymmetricMonoidalComplete)

noncomputable section

namespace CobordismSingularities

section Cells

variable {N : ℕ} {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {ι : B ⟶ A} {i : Fin N}
  {J : Type} {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex N (i.val + 1)))) _⦋0⦌}
  {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex N (i.val + 1))).IsTrivialOn (p j)}
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex N i.val))) _⦋0⦌}
  {hq : ∀ j, (UnitPart.looped i.val (morphismIndex N i.val)).IsTrivialOn (q j)}

/-- **Functors are pairs exactly when the square of the cells is cocartesian.** -/
theorem isWeakEquivalence_lift_evalCells_iff (hC : IsTarget C)
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j)) :
    IsWeakEquivalence
        (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)) ↔
      IsCocartesianFor C (closedCellsMap i hq) (sigmaMap fun _ : J => targetCells i)
        (Functor.uncurry.map ι) (arrowCellsMap i hp) := by
  let G := Functor.uncurry.obj C
  let S₀ := fun _ : J => pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex N i.val))
  let S₁ := fun _ : J =>
    pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex N (i.val + 1)))
  have hK := hC.kan
  have := isIso_coherentNat_sigma S₀ G
  have := isIso_coherentNat_sigma S₁ G
  have : SSet.KanComplex (symmMonoidalFun B C).core := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (loopObjects i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (loopUnitArrows i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (∏ᶜ fun _ : J => loopObjects i C) := kanComplex_pi _
  have : SSet.KanComplex (∏ᶜ fun _ : J => loopUnitArrows i C) := kanComplex_pi _
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj B) hK
  have := Bridge.kanComplex_coherentNat (CobordismLow.Local.sigmaDiagram S₀) hK
  have := Bridge.kanComplex_coherentNat (CobordismLow.Local.sigmaDiagram S₁) hK
  refine (isHomotopyPullback_iff (coreRestrict_evalCells h)).symm.trans
    ((isHomotopyPullback_iff_of_isWeakEquivalence
      (isWeakEquivalence_coreToCoherentNat hK) (isWeakEquivalence_coreToCoherentNat hK)
      (isWeakEquivalence_of_isIso (inv (coherentNatSigma S₁ G)))
      (isWeakEquivalence_of_isIso (inv (coherentNatSigma S₀ G)))
      (precomp_coreToCoherentNat ι) ?_ ?_ ?_ (coreRestrict_evalCells h)
      (coherentNat_precomp_comm (pairsDiagramSquare h) G)).trans
    ((isHomotopyPullback_iff _).trans
      (isCocartesianFor_iff_coherentNat hC (pairsDiagramSquare h)).symm))
  · exact (IsIso.comp_inv_eq (coherentNatSigma S₁ G)).2 piLift_loopUnitArrowsEval
  · exact (IsIso.comp_inv_eq (coherentNatSigma S₀ G)).2 piLift_loopObjectsEval
  · exact (IsIso.comp_inv_eq (coherentNatSigma S₀ G)).2 ((Category.assoc _ _ _).trans
      ((IsIso.inv_comp_eq (coherentNatSigma S₁ G)).2
        (precomp_sigmaMap_coherentNatSigma _ G))).symm

end Cells

namespace SingularityDatum

variable {n k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **The square of the cones.**  For a target with duals the bordisms of a datum are the pushout of
the bordisms without the deepest stratum and of an arrow out of the unit for every cone, along the
links. -/
theorem isCocartesianFor_cones (X : SingularityDatum n (k + 1))
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsCocartesianFor C (closedCellsMap X.coneDirection X.isTrivialOn_linkObject)
      (sigmaMap fun _ : X.Label (Fin.last (k + 1)) => targetCells X.coneDirection)
      (Functor.uncurry.map X.inclusion)
      (arrowCellsMap X.coneDirection X.isTrivialOn_cone) :=
  (isWeakEquivalence_lift_evalCells_iff (isTarget_of_isSymmetricMonoidalComplete hC)
    fun x => (X.target_cone x).symm).1
      (cobordism_hypothesis_framed_singularities_proved X C hC hD).2

end SingularityDatum

end CobordismSingularities

end
