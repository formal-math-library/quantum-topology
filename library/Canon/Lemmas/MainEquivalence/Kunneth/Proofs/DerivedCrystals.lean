import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.DerivedTriangles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DerivedColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals on a smooth scheme as a derived category

The triangulated category of crystals on a smooth separated scheme of finite type is equivalent to
the derived category of D-modules.  The equivalence keeps shifts of objects, and it carries the
objects of distinguished triangles to those of distinguished triangles.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Section 4.

## Main result

* `MainEquivalence.exists_derivedCrystals`
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
  Pretriangulated SatakeTheory SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement (schemeDeRham)

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals on a smooth scheme** are the derived category of D-modules, with its shifts and
triangles. -/
theorem exists_derivedCrystals (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [HasDerivedCategory.{w} (DModule X)] {T : Prestack k}
    {f : T ⟶ schemeDeRham X} (hf : IsPointwiseEquivalence f) :
    ∃ E : DerivedCategory (DModule X) ⥤ StableHomotopy (isStableCategory_qcoh T), E.IsEquivalence ∧
      (∀ (K : DerivedCategory (DModule X)) (n : ℤ), Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧)) ∧
      ∀ S ∈ distTriang (DerivedCategory (DModule X)),
        ∃ S' ∈ distTriang (StableHomotopy (isStableCategory_qcoh T)),
          Nonempty (S'.obj₁ ≅ E.obj S.obj₁) ∧ Nonempty (S'.obj₂ ≅ E.obj S.obj₂) ∧
            Nonempty (S'.obj₃ ≅ E.obj S.obj₃) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨F, η, hη⟩ := exists_schemeStacks (k := k) (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := exists_crystalComparison_localization η hη
  obtain ⟨Y, rfl⟩ : ∃ Y : (smoothSeparatedFiniteType k).FullSubcategory, Y.obj = X :=
    ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨L, hL⟩ := hloc Y
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_functorDeRham_deRham (η.app Y)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hη Y))
  have : AlgebraicGeometry.IsNoetherian Y.obj.left := ClassicalLanglands.isNoetherian_left_of_smooth
  have hS := isStableCategory_qcoh (deRham (F.obj Y))
  have := hS.quasicategory
  let L' : nerve (CochainComplex (DModule Y.obj) ℤ) ⟶ (QCoh (deRham (F.obj Y)) : SSet.{u + 1}) := L
  have hloc : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule Y.obj) (ComplexShape.up ℤ))) L' :=
    isLocalizationAt_quasiIso_dModule hL.1
  let := hoPreadditive hS
  obtain ⟨E, ⟨e⟩, -⟩ := exists_derived_equivalence_of_isLocalizationAt hloc
  let E' : DerivedCategory (DModule Y.obj) ⥤ StableHomotopy hS := E.functor
  have h (K : DerivedCategory (DModule Y.obj)) (n : ℤ) :
      Nonempty (E'.obj (K⟦n⟧) ≅ (E'.obj K)⟦n⟧) := by
    let := suspensionHasShift hS
    let K₀ := DerivedCategory.Q.objPreimage K
    let i : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
    let j : DerivedCategory.Q.obj (K₀⟦n⟧) ≅ (DerivedCategory.Q.obj K₀)⟦n⟧ :=
      (DerivedCategory.Q.commShiftIso n).app K₀
    obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hS) hS n _ _).1
      (isShift_app_of_derived_iso.{w, u} hS hloc j)
    exact ⟨E'.mapIso ((shiftFunctor _ n).mapIso i.symm ≪≫ j.symm) ≪≫ e.app _ ≪≫ a.symm ≪≫
      (shiftFunctor (hoFunctor.obj _) n).mapIso ((e.app K₀).symm ≪≫ E'.mapIso i)⟩
  let P := hoPull (f ≫ ψ)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  have : P.IsEquivalence := (hf.comp hψ).isEquivalence_qcohHo_map
  have : E'.IsEquivalence := inferInstanceAs E.functor.IsEquivalence
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hS)
    (hD := isStableCategory_qcoh T) (preservesSmallColimits_underlyingPullback_field (f ≫ ψ))
  refine ⟨E' ⋙ P, inferInstance, fun K n => ⟨P.mapIso (h K n).some ≪≫ (P.commShiftIso n).app _⟩,
    fun S hS' => ?_⟩
  obtain ⟨S', hS', ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := exists_triangle_of_isLocalizationAt.{w, u} (hC := hS) hloc
    (E := E') (fun K => ⟨e.app K⟩) hS'
  exact ⟨_, P.map_distinguished _ hS', ⟨P.mapIso a⟩, ⟨P.mapIso b⟩, ⟨P.mapIso c⟩⟩

end MainEquivalence
