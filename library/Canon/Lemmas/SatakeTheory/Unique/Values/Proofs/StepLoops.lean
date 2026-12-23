import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.StepCrystals

/-!
# The crystal over one step of a crystal on loops

A half-twisted sheaf over one step that is the sheaf of a crystal on pairs of loops has the
half-twisted crystal of this crystal on the chains of one step.

## Main result

* `SatakeTheory.OpenWindow.nonempty_stepCrystals_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet InfinityCat Simplicial ClassicalLanglands
  DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack (sheafClass_eq_iff)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {hH : IsReductive k H}
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The crystal on the chains of one step** of the sheaf of a crystal on pairs of loops. -/
theorem nonempty_stepCrystals_iso (y : (twistedIndex k H X).Fiber (steps 1))
    {N : Crystals (loopPrestack k H (Fin 2))}
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj y.1 ≅
      (stepSheaf hH 𝒜 F hL).obj N)
    (he : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom) :
    Nonempty ((stepCrystals hL).obj y ≅
      (rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N) := by
  have := quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  let I := mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  have hr : ∀ s : Fin (steps.{u + 1} 1).index.card, s = (0 : Fin 1) :=
    fun s => Subsingleton.elim (α := Fin 1) s 0
  let x := ((loopSheaf hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1)) hr rfl).obj N).as.as
  let M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x.1, (vertex_mem_fullSubcomplex_iff _).2 (isHalfTwisted_loopSheaf hH 𝒜 F hL hr rfl N)⟩
  let i : y.1 ≅ HomotopyCategory.mk M := I.preimageIso e
  have hI : I ⋙ indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) = twistedIndex k H X :=
    mapHomotopyCategory_comp_indexFunctor _ (automorphicFamily k H X).ι
  have hi : (twistedIndex k H X).IsHomLift (𝟙 (steps 1)) i.hom :=
    isHomLift_of_map hI (Eq.mpr (congrArg _ (I.map_preimage (Y := HomotopyCategory.mk M) e.hom)) he)
  let z : (twistedIndex k H X).Fiber (steps 1) := ⟨_, IsHomLift.codomain_eq _ (𝟙 (steps 1)) i.hom⟩
  let f : y ≅ z := ⟨⟨_, hi⟩, ⟨_, IsHomLift.lift_id_inv _ _ i⟩, Subtype.ext i.hom_inv_id,
    Subtype.ext i.inv_hom_id⟩
  obtain ⟨j⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1))
    hr rfl
  obtain ⟨g⟩ := sheafClass_eq_iff.1 ((sheafClass_colourCrystal_eq hL hH (M := M) (x := x) rfl z.2
    (0 : Fin 1)).trans (sheafClass_stepCrystals hL z).symm)
  exact ⟨(stepCrystals hL).mapIso f ≪≫ g.symm ≪≫ j.app N⟩

end SatakeTheory.OpenWindow

end
