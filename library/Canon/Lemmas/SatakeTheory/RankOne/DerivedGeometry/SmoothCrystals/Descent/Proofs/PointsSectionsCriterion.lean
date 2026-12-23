import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.InfinityCat.Proofs.SectionsPartsEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.Proofs.PointsCoverDetection

/-!
# Descent of modules along the classical points of an affine covering

Let `X` be smooth and separated over a field of characteristic zero, with a finite affine
covering.  A functor from a cocomplete stable infinity-category to the modules on the classical
points of `X` is an equivalence when it is one on the points in each open of the covering, up to
localisations with fully faithful right adjoints whose values are Cartesian along the reflections
and that together detect zero objects.

## Main results

* `DerivedGeometry.ReductionPoint.exists_parts_criterion`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory MarkedPair

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Transports of modules have right adjoints, as functors of fibre categories. -/
theorem exists_adjunction_fibreCategory_moduleOne [InnerFibration (moduleOneProj k)]
    [Quasicategory (DGAlgebra k)] {s t : (DGAlgebra k) _⦋0⦌} (f : SSet.Edge s t) :
    ∃ (T : fibreCategory (moduleOneProj k) s ⟶ fibreCategory (moduleOneProj k) t)
      (R : fibreCategory (moduleOneProj k) t ⟶ fibreCategory (moduleOneProj k) s),
      IsAssociatedFunctor (moduleOneProj k) f T.hom ∧ Nonempty (InfinityCat.Adjunction T R) := by
  obtain ⟨T, R, hT, ha, -⟩ := exists_adjunction_transport_moduleOne f
    (fibreCategory (moduleOneProj k) s).property (fibreCategory (moduleOneProj k) t).property
  exact ⟨T, R, hT, ha⟩

namespace ReductionPoint

/-- **Descent of modules along the classical points of a finite affine covering.**  The parts come
with their tracks, so that the hypothesis on Cartesian values can be read on them. -/
theorem exists_parts_criterion [Smooth X.hom] [IsSeparated X.hom] {ι : Type} [Finite ι]
    (W : ι → X.left.Opens) (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ p, ∃ i, p ∈ W i) :
    ∃ H : ι → ((Δ[1] : SSet.{u + 1}) ⊗ nerve (ReductionPoint X) ⟶ nerve (ReductionPoint X)),
      (∀ i (y : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌),
        ∃ (N : (landsIn (W i)).FullSubcategory) (η : nerveEquiv y ⟶ (landsIn (W i)).ι.obj N),
          (landsIn (W i)).ι.IsUniversalArrowTo η ∧
          SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i) =
            ComposableArrows.mk₁ η) ∧
      ∀ [InnerFibration (moduleOneProj k)] {C : SSet.QCat.{u + 1}},
        IsStableCategory C.obj →
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → InfinityCat.HasColimitsOfShape L C.obj) →
        ∀ (Φ : C.obj ⟶ sectionsOver (moduleOneProj k) (nerveMap (forget X) ≫ resolvedPoints k))
          {D : ι → SSet.QCat.{u + 1}}, (∀ i, IsStableCategory (D i).obj) →
        ∀ (L : ∀ i, C ⟶ D i) (R : ∀ i, D i ⟶ C) (adj : ∀ i, InfinityCat.Adjunction (L i) (R i)),
          (∀ i, IsIso (adj i).homotopyCategoryAdjunction.counit) →
        ∀ (Φ' : ∀ i, (D i).obj ⟶ sectionsOver (moduleOneProj k)
            ((landsInPart (W i)).ι ≫ nerveMap (forget X) ≫ resolvedPoints k)),
          (∀ i, InfinityCat.IsEquivalence (Φ' i)) →
          (∀ i, AreNaturallyEquivalent ((L i).hom ≫ Φ' i)
            (Φ ≫ restriction (moduleOneProj k) (landsInPart (W i)).ι rfl)) →
          (∀ i (M : (D i).obj _⦋0⦌) (y : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌),
            SSet.IsCartesianEdge (moduleOneProj k) (SSet.yonedaEquiv
              (((lift (𝟙 Δ[1]) (SSet.const y) ≫ H i) :
                  (Δ[1] : SSet.{u + 1}) ⟶ nerve (ReductionPoint X)) ≫
                sectionsAt.value (moduleOneProj k)
                  (fst (nerve (ReductionPoint X)) Δ[0] ≫ nerveMap (forget X) ≫ resolvedPoints k)
                  (stdSimplex.obj₀Equiv.symm 0) (Φ.app _ ((R i).hom.app _ M))))) →
          (∀ x, (∀ i, IsZero (SSet.hoObj ((L i).hom.app _ x))) → IsZero (SSet.hoObj x)) →
          InfinityCat.IsEquivalence Φ := by
  obtain ⟨r, H, h₀, h₁, hA, hinv, htrack, hdet⟩ := exists_reflective_parts W hW hcover
  refine ⟨H, htrack, fun {_} {C} hC hCc Φ {D} hD L R adj hcounit Φ' hΦ' hsq hcart hdet₀ => ?_⟩
  have := quasicategory_dgAlgebra k
  exact MarkedPair.isEquivalence_of_reflective_parts.{u}
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
    (isStableCategory_moduleOne isStableCategory_moduleCategory)
    (fun s L hL => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory s hL)
    exists_adjunction_fibreCategory_moduleOne hC hCc Φ (fun i => landsInPart (W i)) r H h₀ h₁ hA
    hinv hD L R adj hcounit Φ' hΦ' hsq hcart hdet₀ hdet

end ReductionPoint

end SatakeTheory.RankOne.DerivedGeometry

end
