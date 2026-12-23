import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.DroppedSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.InsertedUnits
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitChains

/-!
# The unit law for crystals on loops

Let the value of a functor of one label at the unit be the half-twisted sheaf of a crystal on pairs
of loops that vanishes off the trivial ones and is the structure sheaf there.  Then the value may be
dropped after half-twisted sheaves and before joins of values.

## Main results

* `SatakeTheory.isChainUnit_newStep`: the crystal at the new step.
* `SatakeTheory.keepsUnitsIn_stepSheaf`, `SatakeTheory.keepsUnitsFirst_stepSheaf`: units can be dropped.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  SSet InfinityCat MonoidalCategory
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsStatement.FactorisationOperad
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F₀ : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {σ : MatrixRealisation k H} {N : Crystals (loopPrestack k H (Fin 2))} (hN : IsUnitCrystal σ 0 1 N)

include hq hN

/-- **The value of the unit at a new step** is the unit on its chains. -/
theorem isChainUnit_newStep {Y : FactorisationOperad.{u + 1}}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (addStep Y))}
    {α : (fibreHo (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (addStep Y)).obj A ⟶ (stepSheaf hH 𝒜 F₀ hL).obj N}
    (hα : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (addedStep Y) α) :
    IsChainUnit hL hH ((colourCrystal hL hH (addStep Y) (newStep Y)).app _ A.as.as) := by
  have : Nonempty (RootSet (colourIdentity (addStep Y) (newStep Y))) :=
    ⟨inputRun (x := newStep Y) ⟨rfl, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_newStep_iso hH 𝒜 F₀ hq hα
  exact (hN.isChainUnit 𝒜 F₀ (hasOneLabel_colourIdentity (Y := addStep Y) (r := newStep Y) rfl)
    subsingleton_heckeInputs_colourIdentity).of_iso e.symm

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **Values that are the unit on loops** can be dropped after half-twisted sheaves. -/
theorem exists_dropUnit_stepSheaf {V : C} (hV : F.toFunctor.obj V = (stepSheaf hH 𝒜 F₀ hL).obj N)
    {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)
    (p : Equiv.Perm (Fin 2)) :
    ∃ u : ∀ M, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj M = single c → halfTwisted k H X M →
        (F.add hP M V ⟶ M),
      (∀ M hM h, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (attachStep hc j p)
          (u M hM h)) ∧
        ∀ M M' hM hM' h h' (f : M ⟶ M'), (indexFunctor (sheafFamily.proj
          (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))).IsHomLift
            (𝟙 (single c)) f → F.addMap hP f (𝟙 V) ≫ u M' hM' h' = u M hM h ≫ f := by
  obtain ⟨J⟩ := nonempty_stepInsertion hH hL (follows_attachStep_output hc j p)
    (follows_attachStep_input hc j p) (isStepSpan_attachStep hc j p)
  refine exists_dropUnit hH J hq (hV ▸ halfTwisted_stepSheaf hH 𝒜 F₀ hL N) hP
    (fun A hA => ?_) fun A hA => ?_
  · obtain ⟨α, hα⟩ := hV ▸ hA
    exact (isChainUnit_newStep hq hN hα).zeroOver
  · obtain ⟨α, hα⟩ := hV ▸ hA
    have := Prestack.quasicategory_qcoh (localFibre hL (forgetOperation c)).deRham
    have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (addStep (single c)))
    obtain ⟨e⟩ := ((areNaturallyEquivalent_pointCrystal hL hH (addStep (single c))
      (newStep (single c))).comp_right (dmodPullback (localTransport hL (toInputIdentity
        (f := attachStep hc j p) (r := newStep (single c)) rfl)) ≫
          dmodPullback (insertedStep J))).nonempty_iso_hoFunctor
    obtain ⟨i⟩ := IsUnitVertex.nonempty_iso (Prestack.isSymmetricMonoidal_qcoh _)
      (isUnitVertex_insertedStep hH 𝒜 F₀ hq J hN hα) (Prestack.isUnitVertex_structureSheaf _)
    exact isUnitVertex_of_iso (e.app (hoObj A) ≪≫ i)

variable {hP} (hF : F.toFunctor.obj (𝟙_ C) = (stepSheaf hH 𝒜 F₀ hL).obj N)

include hF

/-- **The unit law.** -/
theorem keepsUnitsIn_stepSheaf : F.KeepsUnitsIn (halfTwisted k H X) hP :=
  fun _ hc j => exists_dropUnit_stepSheaf hq hN hP hF hc j _

/-- Units can be dropped before joins of values. -/
theorem keepsUnitsFirst_stepSheaf (hF' : ∀ V, halfTwisted k H X (F.toFunctor.obj V)) :
    F.KeepsUnitsFirst hP := fun c hc j _ _ _ J hJ => by
  obtain ⟨u, hu, -⟩ := exists_dropUnit_stepSheaf hq hN hP hF hc j 1
  exact ⟨_, hu J hJ.obj_eq (hJ.mem (isTupleClass_halfTwisted hH) hF')⟩

end SatakeTheory

end
