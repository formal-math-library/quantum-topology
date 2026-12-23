import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedArrows
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalSources

/-!
# Induced chains that lose a given degree

Let `M → G` be a map of groups.  A chain of modifications of bundles for `G` over a field that comes
from a chain for `M` lies on the part of the chains for `M` whose bundles differ by a given degree,
if the first and the last bundle of this chain do so.

## Main results

* `MainEquivalence.not_mem_pointsOff_losesDegree`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke ModuleOperation SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.Tori
  SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1) (w : ℤ) {n s : ℕ}
  {e : Fin (n + 1) → Fin s}

include hW

/-- **Chains that come from one for `M` that loses the degree `w`** lift to these chains. -/
theorem not_mem_pointsOff_losesDegree
    {z : (curveLifts i (toLastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    {y : (labelsActionFibre (L.tensor (R.tensor R)) e).obj}
    (m : z ⟶ (toCurveLifts i (toLastPart _)).obj y)
    (hy : IsField ((labelsActionFibre (L.tensor (R.tensor R)) e).p.obj y)) {d : ℤ}
    (h : HasFibreDegree (((labelsLast _ e).obj y).fst.point.torsor.associatedBundle W) d)
    (h' : HasFibreDegree (((labelsFirst _ e).obj y).fst.point.torsor.associatedBundle W) (d + w)) :
    z ∉ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)) := by
  obtain ⟨x, μ, hμ⟩ := (isPointEquivalence_twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R)))
    (mapOperation (colourAction.{u + 1} n e))).2 y
  have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ μ
    (R := (labelsActionFibre (L.tensor (R.tensor R)) e).p.obj y)
  let ν : y ⟶ (twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj x := inv μ
  have hx : losesDegree L e W w x := fun x' f hx' d' hd' => by
    let g : y ⟶ (twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) _).obj x' :=
      ν ≫ (twistedFibre _ _).map f
    let g₁ : ((labelsLast _ e).obj y).fst.point ⟶ ((labelsLast L e).obj x').fst.point :=
      ((labelsLast _ e).map g).fst.point
    let g₂ : ((labelsFirst _ e).obj y).fst.point ⟶ ((labelsFirst L e).obj x').fst.point :=
      ((labelsFirst _ e).map g).fst.point
    have : Nontrivial ((labelsLast L e).obj x').fst.point.algebra := hx'.nontrivial
    exact eq_of_hasFibreDegree_of_hom g₁ hW h hd' ▸ hasFibreDegree_of_mapOver g₂.torsor h'
  have h₁ := IsHomLift.domain_eq (labelsActionFibre (L.tensor (R.tensor R)) e).p
    (𝟙 ((labelsActionFibre (L.tensor (R.tensor R)) e).p.obj y)) μ
  exact fun hz => (hz ⟨x, hx⟩ (h₁ ▸ hy :)).false (m ≫ (toCurveLifts i _).map ν)

end MainEquivalence

end
