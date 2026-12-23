import Canon.Lemmas.CategoryTheory.Triangulated.UnitSplittingOfHoms
import Canon.Lemmas.InfinityCat.Proofs.LocalizationLineHoms
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.ReachedAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GmCrystals
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GmPullbackScalars
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SchemePresentable
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmFrames
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.CoordinateEtale
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField

/-!
# Pushforward from the de Rham prestack of the multiplicative group

The structure sheaf of the de Rham prestack of the multiplicative group is compact, so pushforward
to the point preserves colimits.  Its extensions by itself are the de Rham cohomology, a line in
degrees zero and one, so the pushforward of the unit is the unit plus its desuspension, the unit
of the adjunction being the inclusion of the first summand.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Gaitsgory and Rozenblyum, Crystals and D-modules, 2.1; Mustaţă, D-modules and
singularities, Example 6.16.

## Main results

* `LanglandsSpectral.exists_pushforward_deRhamGm`: the cocontinuous pushforward;
* `LanglandsSpectral.nonempty_iso_unit_structureSheaf`: the structure sheaf is the unit;
* `LanglandsSpectral.exists_splitting_unit_deRhamGm`: the pushforward of the unit.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite Simplicial SSet
open MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.SmoothCrystals
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  CobordismGeneral.Localisation Polynomial LaurentPolynomial
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- A functor isomorphic to a composite sees the scalars of an endomorphism ring as the composite
does. -/
theorem exists_scalars_of_functor_iso {ι : Type*} {A M B : Type*} [Category* A] [Category* M]
    [Category* B] {T : A ⥤ M} [T.Full] [T.Faithful] {F : M ⥤ B} {F₀ : A ⥤ B} (θ : T ⋙ F ≅ F₀)
    {x : A} {a : M} {b : B} (v : T.obj x ≅ a) (w : F.obj a ≅ b) {sA : ι → (a ⟶ a)}
    {sB : ι → (b ⟶ b)} (hA : Function.Bijective sA)
    (h : ∀ i, F.map (sA i) ≫ w.hom = w.hom ≫ sB i) :
    ∃ (s : ι → (x ⟶ x)) (z : F₀.obj x ≅ b), Function.Bijective s ∧
      ∀ i, F₀.map (s i) ≫ z.hom = z.hom ≫ sB i := by
  let e : (x ⟶ x) ≃ (a ⟶ a) :=
    (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans (Iso.homCongr v v)
  refine ⟨e.symm ∘ sA, (θ.app x).symm ≪≫ F.mapIso v ≪≫ w, e.symm.bijective.comp hA, fun i => ?_⟩
  have h₁ := θ.inv.naturality_assoc (e.symm (sA i)) (F.map v.hom ≫ w.hom)
  have h₂ : T.map (e.symm (sA i)) ≫ v.hom = v.hom ≫ sA i := by
    have := e.apply_symm_apply (sA i)
    simp only [e, Equiv.trans_apply, Iso.homCongr_apply, Functor.FullyFaithful.homEquiv_apply]
        at this ⊢
    rw [← this]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc,
    Function.comp_apply, Functor.comp_map] at h₁ ⊢
  rw [h₁, ← F.map_comp_assoc, h₂, F.map_comp, Category.assoc, h]

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne

/-- A unit at `e` is split with complement the desuspension when, through a fully faithful functor
`T`, the endomorphisms of `e` are scalars, which act on the image as a line in degrees `0`, `1`. -/
theorem LanglandsSpectral.exists_splitting_unit_of_scalars {ι : Type*} {A M B : Type*}
    [Category* A] [Category* M] [Category* B] [HasZeroObject A] [Preadditive A] [HasShift A ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [HasShift M ℤ] [HasShift B ℤ]
    {T : A ⥤ M} [T.Full] [T.Faithful] [T.CommShift ℤ] {F : M ⥤ B} {F₀ : A ⥤ B} [F₀.CommShift ℤ]
    (θ : T ⋙ F ≅ F₀) {R₀ : B ⥤ A} (adj₀ : F₀ ⊣ R₀) {e : A}
    (hdet : ∀ x : A, (∀ (n : ℤ) (g : e⟦n⟧ ⟶ x), g = 0) → IsZero x)
    {a : M} {b : B} (v : T.obj e ≅ a) (w : F.obj a ≅ b) {sA : ι → (a ⟶ a)} {sB : ι → (b ⟶ b)}
    (hsA : Function.Bijective sA) (hA : ∀ n : ℤ, n ≠ 0 → Subsingleton (a⟦n⟧ ⟶ a))
    (hw : ∀ i, F.map (sA i) ≫ w.hom = w.hom ≫ sB i) (hsB : Function.Bijective sB)
    (hB : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → Subsingleton (b⟦n⟧ ⟶ b)) (ε : b ⟶ b⟦(1 : ℤ)⟧)
    (hε : Function.Bijective fun i => sB i ≫ ε) :
    ∃ (p : R₀.obj (F₀.obj e) ⟶ e) (s : R₀.obj (F₀.obj e) ⟶ e⟦(-1 : ℤ)⟧)
      (j : e⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e)),
      adj₀.unit.app e ≫ p = 𝟙 e ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e : _ ⟶ R₀.obj (F₀.obj e)) + s ≫ j = 𝟙 _ := by
  obtain ⟨s, z, hs, hsz⟩ := LanglandsSpectral.exists_scalars_of_functor_iso θ v w hsA hw
  have h₂ : ∀ n : ℤ, n ≠ 0 → ∀ g : e⟦n⟧ ⟶ e, g = 0 := fun n hn g => by
    have := hA n hn
    have : Subsingleton (e⟦n⟧ ⟶ e) :=
      ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans (Iso.homCongr
        ((T.commShiftIso n).app e ≪≫ (shiftFunctor _ n).mapIso v) v)).subsingleton
    exact Subsingleton.elim _ _
  have h₃ : Function.Bijective fun f : e ⟶ e => F₀.map f := by
    rw [← Function.Bijective.of_comp_iff _ hs,
      show (fun f : e ⟶ e => F₀.map f) ∘ s = (Iso.homCongr z.symm z.symm) ∘ sB from
        _root_.funext fun r => ((Iso.eq_comp_inv z).2 (hsz r)).trans (Category.assoc _ _ _)]
    exact (Equiv.bijective _).comp hsB
  have h₄ : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → Subsingleton ((F₀.obj e)⟦n⟧ ⟶ F₀.obj e) :=
    fun n hn hn' => by
    have := hB n hn hn'
    exact (Iso.homCongr ((shiftFunctor _ n).mapIso z) z).subsingleton
  have h₅ : Function.Bijective fun f : e ⟶ e =>
      F₀.map f ≫ z.hom ≫ ε ≫ (z.inv⟦(1 : ℤ)⟧' ) := by
    rw [← Function.Bijective.of_comp_iff _ hs,
      show (fun f : e ⟶ e => F₀.map f ≫ z.hom ≫ ε ≫ (z.inv⟦(1 : ℤ)⟧' )) ∘ s =
          (Iso.homCongr z.symm ((shiftFunctor _ (1 : ℤ)).mapIso z.symm)) ∘ fun i => sB i ≫ ε from
        _root_.funext fun r => by simp [reassoc_of% (hsz r)]]
    exact (Equiv.bijective _).comp hε
  exact adj₀.exists_splitting_unit_of_hom_bijective hdet h₂ h₃ h₄ _ h₅

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- The field has no coordinates. -/
def fieldCoordinates (k : Type u) [Field k] : CoordinateSystem k k (Fin 0) where
  coord := Fin.elim0
  basis := Module.Basis.empty _
  basis_apply i := i.elim0

end SatakeTheory.RankOne.LanglandsSpectral

open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

attribute [local instance] functionsModule

variable (k : Type u) [Field k]

/-- The point, as a scheme. -/
abbrev terminalScheme : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
    Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The spectrum of the field is the point. -/
abbrev fromFieldSpectrum :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ terminalScheme k :=
  Over.mkIdTerminal.from _

/-- The spectrum of the field is the point. -/
theorem isIso_fromFieldSpectrum : IsIso (fromFieldSpectrum k) := by
  have : IsIso ((Over.forget _).map (fromFieldSpectrum k)) := by
    change IsIso (fromFieldSpectrum k).left
    have h : (fromFieldSpectrum k).left =
        Spec.map (CommRingCat.ofHom (algebraMap k k)) :=
      (Category.comp_id _).symm.trans (Over.w _)
    rw [h, Algebra.algebraMap_self]
    exact inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  exact isIso_of_reflects_iso _ (Over.forget _)

variable [CharZero k]

/-- Pullback from the point to the de Rham prestack of the point is an equivalence. -/
theorem isEquivalence_underlyingPullback_toPoint_terminal :
    InfinityCat.IsEquivalence
      (underlyingPullback (toPoint (schemeDeRham (terminalScheme k)))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : IsIso (schemeDeRham (terminalScheme k)).proj :=
    LanglandsSpectral.isIso_proj_schemeDeRham_point k
  exact isEquivalence_underlyingPullback_of_rlp _
    (MorphismProperty.rlp_of_isIso _ (schemeDeRham (terminalScheme k)).proj)

/-- **The structure sheaf of the multiplicative group is compact** over its de Rham prestack. -/
theorem isCardinalCompact_structureSheaf_deRhamGm :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (structureSheaf
        (schemeDeRham (gmSpec (CommRingCat.of k)))) := by
  let R := k[T;T⁻¹]
  have : Algebra.Smooth k R := CoordinateSystem.smooth_laurent k
  obtain ⟨σ, _, _, _, _⟩ := (CoordinateSystem.laurent k).exists_formallyEtale
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  let := HasDerivedCategory.standard (ModuleCat.{u} (differentialOperators k R))
  obtain ⟨c, hc, hcr⟩ := exists_crystals_localisation_schemeDeRham σ (𝟙 (gmSpec (CommRingCat.of k)))
    (isEquivalence_toAnimated k)
  refine isCardinalCompact_structureSheaf_of_functions (𝟙 (gmSpec (CommRingCat.of k))) hcr hc ?_
  exact (CompactThick.factorsFiniteSums.{u} _).prop_of_iso
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso _)).app (ModuleCat.of _ R))
    (functions_laurent_mem k _ DerivedCategory.factorsFiniteSums_free)

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- Pushforward to the point exists and preserves colimits when the sheaves have small fillers and
the structure sheaf is compact. -/
theorem exists_pushforward_toPoint {G : Prestack k}
    (hG : HasSmallFillers.{u} (Prestack.QCoh G : SSet.{u + 1}))
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (structureSheaf G)) :
    ∃ Gq : underlyingQCat (qcohMonoidal hq G) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.point k)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
        (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq) ∧
      SSet.PreservesSmallColimits.{u} Gq.hom := by
  let f := underlyingFunctor (C := qcohMonoidal hq (Prestack.point k)) (D := qcohMonoidal hq G)
    (isSymMonFunctor_pullback hq (toPoint G))
  have := (isStableCategory_qcoh (Prestack.point k)).quasicategory
  have : Quasicategory (Prestack.QCoh G : SSet.{u + 1}) := (isStableCategory_qcoh G).quasicategory
  obtain ⟨Gq, ⟨adj⟩⟩ := exists_adjunction_of_overObjects f fun d =>
    exists_isStronglyFinal_overObjects
      (isPresentable_qcoh_point (k := k) (underlyingQCat
        (qcohMonoidal hq (Prestack.point k))).property) hG f.hom
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_underlyingPullback_field
          (toPoint G)))
      d
  refine ⟨Gq, ⟨adj⟩, InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator.{u,
      u + 1} adj
    (isStableCategory_qcoh (Prestack.point k)) (isStableCategory_qcoh G)
    (isCocomplete_qcoh (Prestack.point k))
    (isCocomplete_qcoh G) (x := structureSheaf (Prestack.point k))
    (isCompactGenerator_structureSheaf_point (k := k)) ?_⟩
  change SSet.IsCardinalCompact.{u} Cardinal.aleph0
    ((underlyingPullback (toPoint G)).app _ (structureSheaf (Prestack.point k)))
  rw [underlyingPullback_structureSheaf (π := toPoint G)]
  exact hc

/-- **Pushforward from the de Rham prestack of the multiplicative group to the point exists and
preserves colimits.** -/
theorem exists_pushforward_deRhamGm :
    ∃ Gq : underlyingQCat (qcohMonoidal hq (schemeDeRham (gmSpec (CommRingCat.of k)))) ⟶
        underlyingQCat (qcohMonoidal hq (Prestack.point k)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
        (D := qcohMonoidal hq (schemeDeRham (gmSpec (CommRingCat.of k))))
        (isSymMonFunctor_pullback hq (toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))))) Gq) ∧
      SSet.PreservesSmallColimits.{u} Gq.hom := by
  have : Algebra.Smooth k k[T;T⁻¹] := CoordinateSystem.smooth_laurent k
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k k[T;T⁻¹])
  have := isSeparated_algSpec (CommAlgCat.of k k[T;T⁻¹])
  exact exists_pushforward_toPoint k hq
    (hasSmallFillers_qcoh_deRham_schemePrestack (gmSpec (CommRingCat.of k)))
    (isCardinalCompact_structureSheaf_deRhamGm k)

/-- The structure sheaf of the point is the unit. -/
theorem nonempty_iso_unit_structureSheaf :
    Nonempty ((underlyingToColours (qcohMonoidal hq (Prestack.point k))).obj
      (SSet.hoObj (structureSheaf (Prestack.point k))) ≅ 𝟙_ _) :=
  nonempty_objColour_iso_unit ((isUnitVertex_structureSheaf (Prestack.point k)).isUnitObject
    (isSymmetricMonoidal_qcohProj hq (Prestack.point k)))

section Scalars

variable
  [Preadditive (hoFunctor.obj (QCoh (schemeDeRham (terminalScheme k)) : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (QCoh (schemeDeRham (terminalScheme k)) : SSet.{u + 1})) ℤ]
  (φA : SuspensionIso (QCoh (schemeDeRham (terminalScheme k)) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh (schemeDeRham (terminalScheme k)) : SSet.{u + 1})) (1 : ℤ)))
  [Preadditive (hoFunctor.obj (QCoh (schemeDeRham (gmSpec (CommRingCat.of k))) : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (QCoh (schemeDeRham (gmSpec (CommRingCat.of k))) : SSet.{u + 1})) ℤ]
  (φB : SuspensionIso (QCoh (schemeDeRham (gmSpec (CommRingCat.of k))) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh (schemeDeRham (gmSpec (CommRingCat.of k))) : SSet.{u + 1}))
        (1 : ℤ)))

/-- The structure map of the multiplicative group. -/
abbrev laurentStructureMap : gmSpec (CommRingCat.of k) ⟶ terminalScheme k :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (structureMap k k k[T;T⁻¹])).op ≫ fromFieldSpectrum k

omit [Quasicategory (DGAlgebra k)] in
include φA φB in
/-- The scalars on the structure sheaves of the de Rham prestacks of the point and of the
multiplicative group. -/
theorem exists_scalars_deRhamGm :
    ∃ (a : hoFunctor.obj (QCoh (schemeDeRham (terminalScheme k)) : SSet.{u + 1}))
      (b : hoFunctor.obj (QCoh (schemeDeRham (gmSpec (CommRingCat.of k))) : SSet.{u + 1}))
      (_ : SSet.hoObj (structureSheaf (schemeDeRham (terminalScheme k))) ≅ a)
      (w : (hoFunctor.map (underlyingPullback
        (ReductionPoint.schemeDeRhamPrestackMap (laurentStructureMap k)))).toFunctor.obj a ≅ b)
      (sA : k → (a ⟶ a)) (sB : k → (b ⟶ b)) (ε : b ⟶ b⟦(1 : ℤ)⟧),
      Function.Bijective sA ∧ (∀ n : ℤ, n ≠ 0 → Subsingleton (a⟦n⟧ ⟶ a)) ∧
      (∀ r, (hoFunctor.map (underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap
        (laurentStructureMap k)))).toFunctor.map (sA r) ≫ w.hom = w.hom ≫ sB r) ∧
      Function.Bijective sB ∧ (∀ n : ℤ, n ≠ 0 → n ≠ -1 → Subsingleton (b⟦n⟧ ⟶ b)) ∧
      Function.Bijective fun r => sB r ≫ ε := by
  let R := k[T;T⁻¹]
  have : Algebra.Smooth k R := CoordinateSystem.smooth_laurent k
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  have := isIso_fromFieldSpectrum k
  have : LocallyOfFiniteType (terminalScheme k).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  have : IsSeparated (terminalScheme k).hom := inferInstanceAs (IsSeparated (𝟙 _))
  have : Algebra.Smooth k k := {}
  obtain ⟨σA, _, _, _, _⟩ := (fieldCoordinates k).exists_formallyEtale
  obtain ⟨σB, _, _, _, _⟩ := (CoordinateSystem.laurent k).exists_formallyEtale
  obtain ⟨cA, hcA, hA⟩ := exists_crystals_localisation_schemeDeRham σA (fromFieldSpectrum k)
    (isEquivalence_toAnimated k)
  obtain ⟨cB, hcB, hB⟩ := exists_crystals_localisation_schemeDeRham (R := k[T;T⁻¹]) σB
      (𝟙 (gmSpec (CommRingCat.of k)))
    (isEquivalence_toAnimated k)
  obtain ⟨w, hw⟩ := exists_iso_pullback_crystals_smul (B := k[T;T⁻¹]) (fromFieldSpectrum k)
    (𝟙 (gmSpec (CommRingCat.of k))) (laurentStructureMap k) (Category.id_comp _) hcA hA hcB hB
  obtain ⟨iA⟩ := nonempty_iso_structureSheaf_crystals (fromFieldSpectrum k) hA
  obtain ⟨hA₀, hA₁⟩ := exists_ext_functions_base k
  obtain ⟨hB₀, hB₁, hB₂⟩ := exists_ext_functions_laurent k
  have hSA := isStableCategory_qcoh (schemeDeRham (terminalScheme k))
  have hSB := isStableCategory_qcoh (schemeDeRham (gmSpec (CommRingCat.of k)))
  have := hSA.quasicategory
  have := hSB.quasicategory
  obtain ⟨ε, hε⟩ := exists_bijective_map_smul_comp (R := k) hSB φB hcB rfl
    (K := functionsComplex k R) (Iso.refl _) 1 hB₁
  exact ⟨_, _, iA, w, _, _, ε,
    bijective_map_smul (R := k) hSA φA hcA rfl (K := functionsComplex k k) (Iso.refl _) hA₀,
    fun n hn => subsingleton_shift_hom (R := k) hSA φA hcA rfl (K := functionsComplex k k)
      (Iso.refl _) fun m hm => hA₁ m (by omega),
    hw, bijective_map_smul (R := k) hSB φB hcB rfl (K := functionsComplex k R) (Iso.refl _) hB₀,
    fun n hn hn' => subsingleton_shift_hom (R := k) hSB φB hcB rfl (K := functionsComplex k R)
      (Iso.refl _) fun m hm => hB₂ m (by omega),
    hε⟩

end Scalars

variable
  [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))
    n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  (φ₀ : SuspensionIso (underlyingSSet (qcohMonoidal hq (Prestack.point k)))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) (1 : ℤ)))
  (hd₀ : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ₀ T)

include hd₀ in
/-- **The pushforward of the unit from the de Rham prestack of the multiplicative group** is the
unit plus its desuspension, the unit of the adjunction being the first inclusion. -/
theorem exists_splitting_unit_deRhamGm
    {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (schemeDeRham (gmSpec (CommRingCat.of k)))))}
    (hF₀ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (schemeDeRham (gmSpec (CommRingCat.of k))))
      (isSymMonFunctor_pullback hq (toPoint (schemeDeRham (gmSpec (CommRingCat.of k)))))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq
        (schemeDeRham (gmSpec (CommRingCat.of k))))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀) :
    let e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
      SSet.hoObj (structureSheaf (Prestack.point k))
    ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _ := by
  intro e₀
  let GA := schemeDeRham (terminalScheme k)
  let GB := schemeDeRham (gmSpec (CommRingCat.of k))
  have hSA : IsStableCategory (QCoh GA : SSet.{u + 1}) := isStableCategory_qcoh _
  have hSB : IsStableCategory (QCoh GB : SSet.{u + 1}) := isStableCategory_qcoh _
  have hS₀ : IsStableCategory (QCoh (Prestack.point k) : SSet.{u + 1}) := isStableCategory_qcoh _
  have := hSA.quasicategory
  have := hSB.quasicategory
  have := hS₀.quasicategory
  let := hoPreadditive hSA
  let := hasZeroObject_hoFunctor hSA.exists_zero
  let := suspensionHasShift hSA
  let := additive_shiftFunctor_hoFunctor hSA
  let := cofiberPretriangulated hSA (suspensionShiftIso hSA)
  let := hoPreadditive hSB
  let := hasZeroObject_hoFunctor hSB.exists_zero
  let := suspensionHasShift hSB
  let := additive_shiftFunctor_hoFunctor hSB
  let := cofiberPretriangulated hSB (suspensionShiftIso hSB)
  obtain ⟨a, b, i, w, sA, sB, ε, hsA, hA, hw, hsB, hB, hε⟩ :=
    exists_scalars_deRhamGm k (suspensionShiftIso hSA) (suspensionShiftIso hSB)
  let T : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1}) ⥤ hoFunctor.obj
    (QCoh GA : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback (toPoint GA))).toFunctor
  have : T.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_terminal k)
  have hcomp : underlyingPullback (toPoint GA) ≫
      underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap (laurentStructureMap k)) =
        underlyingPullback (toPoint GB) := by
    rw [← underlyingPullback_comp, toPoint_ext (_ ≫ _) (toPoint GB)]
  let θ : T ⋙ (hoFunctor.map (underlyingPullback
      (ReductionPoint.schemeDeRhamPrestackMap (laurentStructureMap k)))).toFunctor ≅ F₀ :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      ((congrArg (fun g => (hoFunctor.map g).toFunctor) hcomp).trans hF₀.symm))
  obtain ⟨hT, -⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (toPoint GA)) hSA.exists_zero
    φ₀ (suspensionShiftIso hSA) hS₀.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    hd₀ (fun _ => Iff.rfl)
  obtain ⟨hF, -⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (toPoint GB)) hSB.exists_zero
    φ₀ (suspensionShiftIso hSB) hS₀.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    hd₀ (fun _ => Iff.rfl)
  let : T.CommShift ℤ := hT
  let : F₀.CommShift ℤ := hF₀ ▸ hF
  exact exists_splitting_unit_of_scalars θ adj₀
    (fun x hx => isZero_of_isCompactGenerator hS₀ hd₀
      (isCompactGenerator_structureSheaf_point (k := k)) hx)
    (eqToIso (congrArg SSet.hoObj (underlyingPullback_structureSheaf (toPoint GA))) ≪≫ i)
    w hsA hA hw hsB hB ε hε

end SatakeTheory.RankOne.LanglandsSpectral

end
