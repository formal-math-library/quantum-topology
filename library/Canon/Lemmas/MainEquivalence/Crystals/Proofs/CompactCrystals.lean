import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothDirectImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCovectors
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ProductCharts

/-!
# Compact crystals on smooth affine schemes

The free crystal on a smooth affine scheme is compact and detects crystals. Inverse images of
crystals preserve coproducts, and along smooth maps of affine schemes they keep compact crystals.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.factorsFiniteSums_freeCrystal`,
  `SatakeTheory.CoarseFunctor.Joint.isZero_of_freeCrystal`: the free crystal.
* `SatakeTheory.CoarseFunctor.Joint.factorsFiniteSums_inverse`: inverse images.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals have coproducts. -/
theorem hasCoproducts_crystals (F : CommAlgCat.{u} k ⥤ Type u) : HasCoproducts.{u} (Crystals F) :=
  have := (Prestack.isStableCategory_qcoh (ClassicalPrestack.ofFunctor F).deRham).quasicategory
  InfinityCat.DiscreteDiagram.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)

/-- Crystals on a scheme have small sets of morphisms. -/
theorem locallySmall_crystals (W : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType W.hom]
    [IsSeparated W.hom] : LocallySmall.{u} (Crystals ((Scheme.schemePoints (.of k)).obj W)) := by
  obtain ⟨_, hW⟩ := LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_schemePrestack
    (k := k) W
  have := (Prestack.isStableCategory_qcoh (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (.of k)).obj W)).deRham).quasicategory
  exact InfinityCat.locallySmall_hoFunctor hW.2.1

/-- Inverse images preserve coproducts. -/
instance preservesCoproducts_inverse {F F' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F') (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (inverse f) :=
  FurtherTheory.StableHomotopy.preservesCoproducts (Prestack.isCocomplete_qcoh _)
    (Prestack.preservesSmallColimits_underlyingPullback_field _) J

attribute [local instance] hasCoproducts_crystals

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- **Inverse images along smooth maps** keep compact crystals. -/
theorem factorsFiniteSums_inverse {f : A →ₐ[k] B} (hf : f.toRingHom.Smooth) {M : AffineCrystals k A}
    (hM : factorsFiniteSums.{u} _ M) :
    factorsFiniteSums.{u} _ ((inverse (pointsMap (specMap f))).obj M) := by
  obtain ⟨G, adj, _⟩ : ∃ (G : AffineCrystals k B ⥤ AffineCrystals k A)
      (_ : inverse (pointsMap (specMap f)) ⊣ G),
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G :=
    exists_adjunction_algHomPullback f hf
  have := adj.right_adjoint_additive
  exact factorsFiniteSums_obj adj hM

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k A]

variable (k A) in
/-- **The free crystal is compact.** -/
theorem factorsFiniteSums_freeCrystal : factorsFiniteSums.{u} _ (freeCrystal k A) := by
  have : (complexCrystal k A).asEquivalence.functor.Additive :=
    Functor.additive_of_preserves_binary_products (complexCrystal k A)
  exact factorsFiniteSums_obj (complexCrystal k A).asEquivalence.toAdjunction
    DerivedCategory.factorsFiniteSums_free

/-- **The free crystal detects crystals.** -/
theorem isZero_of_freeCrystal {X : AffineCrystals k A}
    (h : ∀ (n : ℤ) (f : (freeCrystal k A)⟦n⟧ ⟶ X), f = 0) : IsZero X := by
  let H := isFreeGenerator_crystalUnit k A
  refine H.isZero fun n => subsingleton_of_forall_eq 0 fun y => ?_
  have h₁ : H.lift y = 0 := by
    refine (shiftFunctor _ (-n)).map_injective ((cancel_mono
      ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).hom.app X)).1 ((h (-n) _).trans ?_))
    rw [Functor.map_zero, zero_comp]
  rw [← H.map_lift y, h₁, Functor.map_zero]
  rfl

end SatakeTheory.CoarseFunctor.Joint

end
