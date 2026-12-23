import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointClause
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointExt
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.SatakeTheory.IndProper.PointCohomology.ScalarPullback

/-!
# The point clause from crystals on smooth schemes

Where crystals on smooth separated schemes of finite type localise the complexes of D-modules, the
pushforward of the unit of a prestack with smooth proper underlying scheme to the point has the
de Rham cohomology of the scheme, shifted by twice the dimension, once that cohomology is symmetric
about the dimension.

## Main results

* `SatakeTheory.PointCohomology.hasPointCohomology_toPoint_of_crystals`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry
open SymmetricMonoidalInfinityCategory (IsUnitObject)

noncomputable section

namespace SatakeTheory.PointCohomology

open DerivedGeometry DerivedGeometry.Prestack

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] sectionsAlgebra

omit [CharZero k] in
/-- The global functions on a scheme isomorphic to `Spec k` are the constants. -/
theorem bijective_smul_id_structureModule_of_isIso
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsIso X.hom] :
    Function.Bijective fun a : k => a • 𝟙 (structureModule X) := by
  have hs : Function.Bijective (algebraMap k Γ(X.left, ⊤)) := by
    change Function.Bijective ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ ⊤ le_top).hom
    have : IsIso (X.hom.appLE ⊤ ⊤ le_top) := by
      change IsIso (X.hom.appLE ⊤ (X.hom ⁻¹ᵁ ⊤) le_rfl)
      rw [← X.hom.app_eq_appLE]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso
      ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top)
  have : Nontrivial Γ(X.left, ⊤) := hs.1.nontrivial
  exact ClassicalLanglands.bijective_smul_id_structureModule (X := X) hs.2

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

/-- **The point clause from crystals**: if crystals on smooth separated schemes of finite type
localise all complexes of D-modules, the left adjoint of pullback to a prestack with smooth proper
underlying scheme takes the unit to the shifted de Rham cohomology of the scheme, provided this
is symmetric. -/
theorem hasPointCohomology_toPoint_of_crystals
    (hcr : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      ∃ Φ Λ, IsCrystalPointComparison F Φ Λ ∧ ∀ X, ∃ L, IsCompatibleLocalization (Λ X) L)
    {Y : Prestack k} {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (d : ℕ)
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e)
    [SmoothOfRelativeDimension d Y₀.hom] [Smooth Y₀.hom] [IsProper Y₀.hom]
    (hDual : ∀ i j, i + j = 2 * d →
      Module.finrank k (CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) i) =
        Module.finrank k
          (CategoryTheory.Abelian.Ext (structureModule Y₀) (structureModule Y₀) j))
    (hW : ∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W))
    (hq : ∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1}))
    (L : (⟨QCoh (deRham Y), hq Y⟩ : QCat.{u + 1}) ⟶ ⟨QCoh (deRham (point k)), hq _⟩)
    (adj : InfinityCat.Adjunction L
      (ObjectProperty.homMk (underlyingPullback (deRhamMap (toPoint Y)))))
    (one : (QCoh (deRham Y) : SSet.{u + 1}) _⦋0⦌)
    (h1 : IsUnitObject (⟨_, dmodProj Y, hW Y⟩ : SymmetricMonoidalInfinityCategory) one) :
    (∀ (i : ℤ) (m : ℕ), (m : ℤ) = i + 2 * d →
      HasPointCohomology (L.hom.app _ one) i
        ((ClassicalLanglands.deRhamCohomology Y₀ m).obj (DModule.structureSheaf Y₀).obj)) ∧
      ∀ i : ℤ, i < -2 * (d : ℤ) →
        HasPointCohomology (L.hom.app _ one) i (ModuleCat.of k PUnit) := by
  let S := AlgebraicGeometry.Spec (CommRingCat.of k)
  obtain ⟨F, η, hη⟩ := exists_schemeStacks k (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := hcr F η hη
  -- substituting keeps the scheme syntactically the one of the comparison
  obtain ⟨X, rfl⟩ : ∃ X : (smoothSeparatedFiniteType k).FullSubcategory, X.obj = Y₀ :=
    ⟨⟨Y₀, ‹Smooth Y₀.hom›, inferInstance, inferInstance⟩, rfl⟩
  have : Smooth (Over.mk (𝟙 S)).hom := inferInstanceAs (Smooth (𝟙 S))
  have : IsSeparated (Over.mk (𝟙 S)).hom := inferInstanceAs (IsSeparated (𝟙 S))
  have : QuasiCompact (Over.mk (𝟙 S)).hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let X₀ : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨Over.mk (𝟙 S), ‹_›, ‹_›, ‹_›⟩
  have : IsIso X₀.obj.hom := inferInstanceAs (IsIso (𝟙 S))
  let f : X ⟶ X₀ := ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id _))
  obtain ⟨LX, hLX⟩ := hloc X
  obtain ⟨L₀, hL₀⟩ := hloc X₀
  obtain ⟨_, K, ⟨eK⟩, hu⟩ :=
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ X hLX
  obtain ⟨_, K₀, ⟨eK₀⟩, hu₀⟩ :=
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ X₀ hL₀
  obtain ⟨c, hc⟩ := exists_isPointwiseEquivalence_deRham_schemeStack (W := F.obj X)
    (isEquivalence_toAnimated k) he (η.app X) (hη X)
  have ht := isPointwiseEquivalence_deRhamMap_toPoint_of_final (W := F.obj X₀)
    (isEquivalence_toAnimated k) (η.app X₀) (hη X₀)
  have hθ := exists_scalarPullbackIso (fun _ h => h.1) hΛ f hLX hL₀ ⟨eK⟩ ⟨eK₀⟩
  have hY := isStableCategory_qcoh (deRham Y)
  let := hoPreadditive hY
  have := hasFiniteBiproducts_hoFunctor hY
  have hone := h1.isUnitVertex
  exact hasPointCohomology_leftAdjoint (C := ⟨QCoh (deRham Y), hq Y⟩) (hq _) adj one X.obj d
    (fun n => exists_unitExt_equiv hc ht hLX.1 hL₀.1 eK (IsUnitObject.isUnitVertex hu) eK₀
      (IsUnitObject.isUnitVertex hu₀)
      (bijective_smul_id_structureModule_of_isIso k X₀.obj) rfl rfl hθ hone n)
    (fun n hn => exists_subsingleton_hom_unit hc hLX.1 eK (IsUnitObject.isUnitVertex hu)
      rfl hone hn) hDual

end SatakeTheory.PointCohomology

end
