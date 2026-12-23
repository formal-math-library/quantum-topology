import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.ChainExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.UniversalArrow

/-!
# Crystals of bounded complexes of finite projective modules are compact

On a smooth affine scheme crystals are complexes of modules over the operators, so the crystal of a
compact complex is compact.  Bounded complexes of finite projective modules are compact.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCardinalCompact_of_crystal`
* `SatakeTheory.CoarseFunctor.Joint.factorsFiniteSums_shift_Q`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums factorsFiniteSums_of_fullyFaithful)

namespace SatakeTheory.CoarseFunctor.Joint

/-- **Bounded complexes of finite projective modules are compact**, with their translates. -/
theorem factorsFiniteSums_shift_Q {D : Type u} [Ring D]
    [HasDerivedCategory.{u} (ModuleCat.{u} D)] (X : ChainComplex (ModuleCat.{u} D) ℕ)
    [∀ p, Module.Finite D (X.X p)] [∀ p, Projective (X.X p)] {r : ℕ}
    (hr : ∀ p, r < p → IsZero (X.X p)) (n : ℤ) :
    CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} D))
      ((DerivedCategory.Q.obj (X.extend ComplexShape.embeddingDownNat))⟦n⟧) := by
  let compact := CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} D))
  have : compact.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← Category.assoc, hs]⟩⟩
  have := Spencer.isStrictlyGE_extend hr
  exact compact.le_shift n _ (Spencer.prop_Q_of_finite_projective (a := -r) (b := 0) compact
    DerivedCategory.factorsFiniteSums_free _)

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- **The crystal of a compact complex is compact.** -/
theorem isCardinalCompact_of_crystal
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hK : CompactThick.factorsFiniteSums.{u} _ K)
    {x : (Prestack.QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k R))) : SSet.{u + 1}) _⦋0⦌}
    (hx : Nonempty ((crystal k R).obj K ≅ SSet.hoObj x)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 x := by
  let C : SSet.{u + 1} := Prestack.QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k R)))
  have hS : IsStableCategory C := Prestack.isStableCategory_qcoh _
  have := hS.quasicategory
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := hoPreadditive hS
  let := suspensionHasShift hS
  let := additive_shiftFunctor_hoFunctor hS
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hS
  let E := (crystal k R).asEquivalence
  let F : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k R)) := E.inverse
  have : F.IsEquivalence := inferInstanceAs E.inverse.IsEquivalence
  have : F.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts F
    Functor.additive_of_preservesBinaryBiproducts F
  obtain ⟨e⟩ := hx
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hS
    (Prestack.isCocomplete_qcoh _) _).2 (factorsFiniteSums_of_fullyFaithful (F := F)
      ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso
        (E.unitIso.app K ≪≫ E.inverse.mapIso e) hK))

end SatakeTheory.CoarseFunctor.Joint

end
