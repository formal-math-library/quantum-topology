import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageEquiv
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SectionCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothVanishing

/-!
# Crystals of D-modules on the spectrum of a smooth algebra

D-modules on the spectrum of a smooth algebra are modules over its differential operators, by their
sections.  The crystals of complexes of D-modules are those of the complexes of their sections.

## Main definitions and results

* `SatakeTheory.specSections`: the sections over the spectrum.
* `SatakeTheory.ExtendsReductionPoints.nonempty_specSections_iso`: crystals.
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint (IsDerivedInverseImage)

noncomputable section

namespace SatakeTheory

open SmoothCrystalsLight
open DerivedCategory (Q)

attribute [local instance] functionsModule

section Change

variable {k A R : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing R] [Algebra k R] [Algebra.Smooth k R] (f : A ≃ₐ[k] R)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ X) [IsIso p]
  (q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X) [IsIso q]
  [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

/-- Crystals of complexes over the operators of two isomorphic algebras. -/
theorem exists_crystals_alongEquiv
    (hpq : q = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f.toAlgHom).op ≫ p)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ} (c : CoordinateSystem k A (Fin n))
    {r : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      QCoh (schemeDeRham X)}
    (hr : AreNaturallyEquivalent (r ≫ restrictSchemeDeRham q)
      (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫ restrictFiniteType k R))
    {E : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      hoFunctor.obj (QCoh (schemeDeRham X) : SSet.{u + 1})}
    (e : Q ⋙ E ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map r)) :
    ∃ a : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ) ⟶
        QCoh (schemeDeRham X),
      AreNaturallyEquivalent (a ≫ restrictSchemeDeRham p)
        (PointModels.crystalSections (PointModels.isResolved_standard k A) ≫
          restrictFiniteType k A) ∧
      Nonempty ((alongEquiv f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⋙ E ≅
        nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map a)) := by
  let := f.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.Flat A R := Module.Flat.of_linearEquiv (M := A) (AddEquiv.toLinearEquiv
    f.symm.toRingEquiv.toAddEquiv fun a r => (f.symm.map_mul _ r).trans
      (congrArg (· * _) (f.symm_apply_apply a)))
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  obtain ⟨EA, a, -, ha, ⟨eA⟩, -⟩ := exists_derivedCategory_equivalence_schemeDeRham σ p hT
  obtain ⟨G, _, _, _, _, -, hG, ⟨j⟩⟩ := exists_inverseImage_crystals p q (𝟙 X)
    ((Category.comp_id _).trans hpq) hT ha eA hr e
  refine ⟨a, ha, ?_⟩
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A) (S := R)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (k := k) (A := A) (B := R) (G := G) hG
  have i : (hoFunctor.map (underlyingPullback
      (ReductionPoint.schemeDeRhamPrestackMap (𝟙 X)))).toFunctor = 𝟭 _ := by
    rw [ReductionPoint.schemeDeRhamPrestackMap_id, underlyingPullback_id, hoFunctor.map_id]
    rfl
  exact ⟨Functor.isoWhiskerRight (NatIso.mapHomologicalComplex
      (inverseImageEquivIso f fun _ => rfl) (ComplexShape.up ℤ)) (Q ⋙ E) ≪≫
    Functor.isoWhiskerRight ((inverseImage k A R).mapDerivedCategoryFactors.symm ≪≫
      Functor.isoWhiskerLeft Q d.symm) E ≪≫ Functor.isoWhiskerLeft Q (j ≪≫
        Functor.isoWhiskerLeft EA (eqToIso i)) ≪≫ eA⟩

end Change

attribute [local instance] smooth_hom isSeparated_hom sectionsAlgebra

section Spectrum

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The spectrum of a smooth algebra, as a smooth separated scheme of finite type. -/
def smoothSpec : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨(algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)),
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R)))),
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩

/-- The spectrum is affine. -/
theorem isAffineOpen_smoothSpec : IsAffineOpen (⊤ : (smoothSpec k R).obj.left.Opens) :=
  isAffineOpen_top (Spec (CommRingCat.of R))

/-- The functions on the spectrum are the algebra. -/
def smoothSpecFunctions : Γ((smoothSpec k R).obj.left, ⊤) ≃ₐ[k] R :=
  (affineFunctionsEquiv k (CommAlgCat.of k R)).symm

instance smooth_smoothSpecFunctions : Algebra.Smooth k Γ((smoothSpec k R).obj.left, ⊤) :=
  Algebra.Smooth.of_equiv (smoothSpecFunctions k R).symm

theorem openPoint_smoothSpec :
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (smoothSpecFunctions k R).toAlgHom).op ≫
      openPoint (isAffineOpen_smoothSpec k R) = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  change Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫
    (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec = 𝟙 _
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id]

instance isIso_openPoint_smoothSpec : IsIso (openPoint (isAffineOpen_smoothSpec k R)) := by
  have : IsIso (openPoint (isAffineOpen_smoothSpec k R)).left := by
    change IsIso (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  have : IsIso ((Over.forget _).map (openPoint (isAffineOpen_smoothSpec k R))) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

variable [CharZero k]

/-- **The sections over the spectrum** of a quasi-coherent D-module, as a module over the operators
of the algebra. -/
def specSections : DModule (smoothSpec k R).obj ⥤ ModuleCat.{u} (differentialOperators k R) :=
  openSections (isAffineOpen_smoothSpec k R) ⋙ alongEquiv (smoothSpecFunctions k R)

/-- D-modules on the spectrum are modules over the operators. -/
instance isEquivalence_specSections : (specSections k R).IsEquivalence := by
  have : (smoothSpec k R).obj.left.IsSeparated :=
    inferInstanceAs (Spec (CommRingCat.of R)).IsSeparated
  have := CoarseFunctor.isEquivalence_openSections (isAffineOpen_smoothSpec k R)
  exact inferInstanceAs (openSections (isAffineOpen_smoothSpec k R) ⋙
    alongEquiv (smoothSpecFunctions k R)).IsEquivalence

instance additive_specSections : (specSections k R).Additive :=
  inferInstanceAs (openSections (isAffineOpen_smoothSpec k R) ⋙
    alongEquiv (smoothSpecFunctions k R)).Additive

end Spectrum

section Comparison

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hT : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ} (c : CoordinateSystem k R (Fin n))
  {r : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
    QCoh (schemeDeRham (smoothSpec k R).obj)}
  (hr : AreNaturallyEquivalent (r ≫ restrictSchemeDeRham
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))))
    (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫ restrictFiniteType k R))
  {ER : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    hoFunctor.obj (QCoh (schemeDeRham (smoothSpec k R).obj) : SSet.{u + 1})}
  (eR : Q ⋙ ER ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map r))

include hT c hr eR in
/-- Crystals of complexes over the operators of the functions on the spectrum. -/
theorem exists_crystals_smoothSpec :
    ∃ a : nerve (CochainComplex (ModuleCat.{u}
          (differentialOperators k Γ((smoothSpec k R).obj.left, ⊤))) ℤ) ⟶
        QCoh (schemeDeRham (smoothSpec k R).obj),
      AreNaturallyEquivalent
        (a ≫ restrictSchemeDeRham (openPoint (isAffineOpen_smoothSpec k R)))
        (PointModels.crystalSections
          (PointModels.isResolved_standard k Γ((smoothSpec k R).obj.left, ⊤)) ≫
            restrictFiniteType k Γ((smoothSpec k R).obj.left, ⊤)) ∧
      Nonempty ((alongEquiv (smoothSpecFunctions k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          Q ⋙ ER ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map a)) := by
  have : LocallyOfFiniteType (smoothSpec k R).obj.hom :=
    locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have : IsSeparated (smoothSpec k R).obj.hom := isSeparated_algSpec (CommAlgCat.of k R)
  let q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ (smoothSpec k R).obj := 𝟙 _
  have : IsIso q := inferInstanceAs (IsIso (𝟙 _))
  exact (c.nonempty_of_algEquiv (smoothSpecFunctions k R).symm).elim fun cA =>
    exists_crystals_alongEquiv (smoothSpecFunctions k R)
      (openPoint (isAffineOpen_smoothSpec k R)) q (openPoint_smoothSpec k R).symm hT cA hr eR

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]

include hT c hr eR in
/-- **Crystals of K-flat complexes of D-modules on an affine scheme** are crystals of complexes of
modules over the operators. -/
theorem ExtendsReductionPoints.nonempty_specSections_iso
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E) :
    Nonempty (fromKFlat (smoothSpec k R).obj ⋙
        (specSections k R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⋙ ER ≅
      fromKFlat (smoothSpec k R).obj ⋙ Q ⋙ E (smoothSpec k R)) := by
  exact (exists_crystals_smoothSpec hT c hr eR).elim fun a ha => ha.2.elim fun eA =>
    hE.elim fun Φ h => h.elim fun Λ h => (h.2.2 (smoothSpec k R)).elim fun s hs => hs.elim
      fun l hl => hl.2.2.elim fun eX =>
        nonempty_openSections_iso h.1 h.2.1 hl.1 hl.2.1 (isAffineOpen_smoothSpec k R) hT eX ha.1 eA

end Comparison

end SatakeTheory

end
