import Canon.Lemmas.StatementNotions.EtaleCohomology.PushAcyclic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedDegreeTwo
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KummerQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LetterCoordinate
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenAcyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# Purity

Let the semi-invariant function `c` be a smooth coordinate of the closed substack of the functions
in `Z`. The torsion elements and the torsion cocycles of degree one have no higher direct images
from the open substack where `c` is invertible. So the sections of the constant sheaf of `Z` with
support in the zeros of `c` are the quotient of their direct images: the constant sheaf on the
zeros, with a Tate twist.

## Main results

* `WebsterWilliamson.QuotientStack.exists_support_constantSheaf_iso`: purity for a smooth
  coordinate, naturally in the closed substack.
* `WebsterWilliamson.hasPurity`: purity for the divisors of the letters of a braid word.
-/

universe w w'

open CategoryTheory StatementNotions.EtaleCohomology Limits StatementNotions.WebsterWilliamson

open Abelian (Ext)

noncomputable section

namespace WebsterWilliamson

open Charts

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {c : SemiInvariant S} {Z : Set (SemiInvariant S)} {ℓ : ℕ}
  [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ} {J : UnitsResolution.{0, 0} k}

variable (S F ℓ) in
/-- The free sheaves of the charts. -/
abbrev freeSheaves : ObjectProperty (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  .ofObj fun p : Chart S F ↦ Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])

section

variable [HasExt.{w} (Sheaf (openTopology F c.openPart) (ModuleCat.{0} ℤ_[ℓ]))]

theorem ext_freeSheaves_torsionSheaf_eq_zero {T : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (hT : freeSheaves S F ℓ T) {n i : ℕ} (x : Ext ((restriction F ℤ_[ℓ] c.openPart).obj T)
      ((restriction F ℤ_[ℓ] c.openPart).obj (torsionSheaf S F Z J.toFlasqueComplex n u)) (i + 1)) :
    x = 0 := by
  obtain ⟨q⟩ := hT
  exact ext_restriction_freeYoneda_torsionSheaf_eq_zero c q x

/-- The torsion cocycles of degree one have no higher direct images from the open substack where a
smooth coordinate is invertible. -/
theorem isPushAcyclic_torsionCycles [IsAlgClosed F] [NeZero (ℓ : k)] (hc : ∀ p : Chart S F,
    IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))) :
    IsPushAcyclic (restriction F ℤ_[ℓ] c.openPart) (freeSheaves S F ℓ) 0
      ((restriction F ℤ_[ℓ] c.openPart).obj (torsionCycles S F Z u J.toFlasqueComplex 1)) := by
  have := (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).rightAdjoint_preservesLimits
  have := (restrictionAdjunction F ℤ_[ℓ] c.openPart).leftAdjoint_preservesColimits
  have h : IsPushAcyclic (restriction F ℤ_[ℓ] c.openPart) (freeSheaves S F ℓ) 1
      ((restriction F ℤ_[ℓ] c.openPart).obj (torsionCycles S F Z u J.toFlasqueComplex 0)) :=
    isPushAcyclic_of_exact (awaySectionsAdjunction F c ℤ_[ℓ]) liftsLocally_freeYoneda
      ((torsionResolution S F Z u J).map (restriction F ℤ_[ℓ] c.openPart))
      (fun _ hT _ _ x ↦ ext_freeSheaves_torsionSheaf_eq_zero hT x)
      fun n ↦ exact_openSections u J hc n _
  have hS := (shortExact_torsionCycles S F Z u J 0).map_of_exact (restriction F ℤ_[ℓ] c.openPart)
  refine IsPushAcyclic.of_shortExact_of_eq_zero hS (fun T hT n x ↦ ?_) (d := 1) (e := 0) le_rfl h
  exact ext_freeSheaves_torsionSheaf_eq_zero (J := J) (u := u) (n := 0) hT x

/-- The direct image of a sheaf without higher direct images has no extensions by sheaves that
vanish on the open substack. -/
theorem ext_awaySections_eq_zero [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    {M : Sheaf (openTopology F c.openPart) (ModuleCat.{0} ℤ_[ℓ])}
    (hM : IsPushAcyclic (restriction F ℤ_[ℓ] c.openPart) (freeSheaves S F ℓ) 0 M)
    {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {n : ℕ}
    (hX : IsZero ((restriction F ℤ_[ℓ] c.openPart).obj X))
    (x : Ext X ((awaySections F c ℤ_[ℓ]).obj M) n) : x = 0 := by
  have := (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).rightAdjoint_preservesLimits
  have := (restrictionAdjunction F ℤ_[ℓ] c.openPart).leftAdjoint_preservesColimits
  have h (y : Ext ((restriction F ℤ_[ℓ] c.openPart).obj X) M n) : y = 0 := by
    rw [← y.mk₀_id_comp, hX.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  exact (bijective_pullExt (adj := awaySectionsAdjunction F c ℤ_[ℓ]) isSeparating_freeYoneda hM X
    n).injective ((h _).trans (h _).symm)

/-- The direct image of a sheaf without higher direct images has no derived sections with support in
the zeros of `c`. -/
theorem isZero_support_openSections {T : WeilSheaf S F ℤ_[ℓ]}
    (hT : IsPushAcyclic (restriction F ℤ_[ℓ] c.openPart) (freeSheaves S F ℓ) 0
      ((restriction F ℤ_[ℓ] c.openPart).obj T)) :
    IsZero ((kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((openSections S F c).obj T))) := by
  have : IsIso (restrictionAdjunction F ℤ_[ℓ] c.openPart).counit := isIso_counit
  have (Y : WeilSheaf S F ℤ_[ℓ]) :
      Mono ((extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).counit.app Y) :=
    mono_counit_app (openSubstack_of_hom F c.openPart) Y
  have := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  exact isZero_support_single_of_ext (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart)
    (restrictionAdjunction F ℤ_[ℓ] c.openPart) fun X n hX x ↦ ext_awaySections_eq_zero hT hX x

end

/-- A sheaf that vanishes where `c` is invertible is its derived sections with support in the zeros
of `c`. -/
theorem isIso_support {N : WeilSheaf S F ℤ_[ℓ]}
    (hN : IsZero ((restriction F ℤ_[ℓ] c.openPart).obj N)) :
    IsIso ((derivedMap (kernel.ι (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit) ≫
      (rightDerivedIdIso _).hom).app ((DerivedCategory.Plus.singleFunctor _ 0).obj N)) := by
  have : IsIso (restrictionAdjunction F ℤ_[ℓ] c.openPart).counit := isIso_counit
  have (Y : WeilSheaf S F ℤ_[ℓ]) :
      Mono ((extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).counit.app Y) :=
    mono_counit_app (openSubstack_of_hom F c.openPart) Y
  exact isIso_support_single (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart)
    (restrictionAdjunction F ℤ_[ℓ] c.openPart) hN

theorem isZero_support_torsionSheaf :
    IsZero ((kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex 0 u)))) :=
  have := HasExt.standard (Sheaf (openTopology F c.openPart) (ModuleCat.{0} ℤ_[ℓ]))
  isZero_support_openSections (.of_eq_zero fun _ hT _ x ↦ ext_freeSheaves_torsionSheaf_eq_zero hT x)

variable [IsAlgClosed F] [NeZero (ℓ : k)]

theorem isZero_support_torsionCycles (hc : ∀ p : Chart S F,
    IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))) :
    IsZero ((kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((openSections S F c).obj (torsionCycles S F Z u J.toFlasqueComplex 1)))) :=
  have := HasExt.standard (Sheaf (openTopology F c.openPart) (ModuleCat.{0} ℤ_[ℓ]))
  isZero_support_openSections (isPushAcyclic_torsionCycles hc)

variable (F ℓ c J) in
theorem exists_support_torsionCycles_iso (b : ℤ) :
    ∃ e : ∀ Z : Set (SemiInvariant S), (∀ p : Chart S F,
        IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))) →
      ((kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            (torsionCycles S F Z ((isUnit_natCard k ℓ).unit ^ (-(b - 1))) J.toFlasqueComplex 0)) ≅
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (constantSheaf F ℓ (insert c Z) (b - 1)))⟦(-2 : ℤ)⟧),
    ∀ (Z Z' : Set (SemiInvariant S)) (h : Z ⊆ Z') (hc) (hc'),
      (kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor _ 0).map
            (torsionCyclesMap F h _ J.toFlasqueComplex 0)) ≫ (e Z' hc').hom =
        (e Z hc).hom ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map
          (constantRestriction F ℓ (Set.insert_subset_insert h) (b - 1)))⟦(-2 : ℤ)⟧' := by
  refine ⟨fun Z hc ↦ rightDerivedDegreeTwoIso (hi := mono_openCycles _ J hc)
    (hq := (isLocalGenerator_kummerClass hc).epi_coefficient) (kernel.ι _) (exact_openCycles _ J hc)
      (isLocalGenerator_kummerClass hc).exact_coefficient isZero_support_torsionSheaf
      (isZero_support_torsionCycles hc)
      (isIso_support (isZero_restriction _ _ _ (Set.mem_insert c Z))), fun Z Z' h hc hc' ↦ ?_⟩
  exact rightDerivedDegreeTwoIso_naturality (A := WeilSheaf S F ℤ_[ℓ])
    (M := constantSheaf F ℓ (insert c Z) (b - 1)) (M' := constantSheaf F ℓ (insert c Z') (b - 1))
    (hi := mono_openCycles _ J hc)
    (hq := (isLocalGenerator_kummerClass hc).epi_coefficient) (hi' := mono_openCycles _ J hc')
    (hq' := (isLocalGenerator_kummerClass hc').epi_coefficient) _ _ _ _ _ _ _ _ _ _ _
    (openCycles_naturality c _ J h) (openSections_map_torsionBoundary_naturality c _ J h)
    (residue_naturality _ J hc h hc')

variable (F ℓ c) in
/-- **Purity.** The sections of the constant sheaf on a closed substack with support in the zeros of
a smooth coordinate are the constant sheaf on the zeros, twisted by `-1` and shifted by `-2`. This
is natural in the closed substack. -/
theorem exists_support_constantSheaf_iso (b : ℤ) :
    ∃ e : ∀ Z : Set (SemiInvariant S), (∀ p : Chart S F,
        IsSmoothCoordinate F (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))) →
      ((kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z b)) ≅
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (constantSheaf F ℓ (insert c Z) (b - 1)))⟦(-2 : ℤ)⟧),
    ∀ (Z Z' : Set (SemiInvariant S)) (h : Z ⊆ Z') (hc) (hc'),
      (kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor _ 0).map (constantRestriction F ℓ h b)) ≫
            (e Z' hc').hom =
        (e Z hc).hom ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map
          (constantRestriction F ℓ (Set.insert_subset_insert h) (b - 1)))⟦(-2 : ℤ)⟧' := by
  obtain ⟨J⟩ := exists_unitsResolution k
  obtain ⟨e, he⟩ := exists_support_torsionCycles_iso F c ℓ J b
  obtain ⟨α, hα⟩ := exists_constantSheaf_iso F ℓ b
    (u := (isUnit_natCard k ℓ).unit ^ (-(b - 1))) (by rw [neg_sub]) J
  refine ⟨fun Z hc ↦
    (kernel (restrictionAdjunction F ℤ_[ℓ] c.openPart).unit).rightDerivedFunctorPlus.mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso (α Z)) ≪≫ e Z hc, fun Z Z' h hc hc' ↦ ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, Category.assoc, ← he Z Z' h hc hc', ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp, hα]

end QuotientStack

/-- **Purity for the divisors of the letters of a braid word.** -/
theorem hasPurity {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [Field k] [Fintype k]
    (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ)
    [Fact ℓ.Prime] [NeZero (ℓ : k)] : HasPurity w k F ℓ := fun a Z b ha ↦ by
  rw [Finset.coe_insert, Set.image_insert_eq]
  obtain ⟨e, -⟩ := QuotientStack.exists_support_constantSheaf_iso F (braidStack.letter w k a) ℓ b
  exact ⟨e _ fun p ↦ braidStack.isSmoothCoordinate_letter p Z ha⟩

end WebsterWilliamson
