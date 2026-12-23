import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartArrows

/-!
# Shriek images of crystals on charts

A crystal with unit values on a smooth affine scheme is a finite module over the operators.  If it
has a shriek image along a map to a prestack, then on each smooth chart this is the shriek image of
such a module along a homomorphism of algebras.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isInitial_slice`: slices over charts.
* `SatakeTheory.CoarseFunctor.Joint.exists_finite_single_iso`: finite modules.
* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrowTo_chartComplex`: shriek images on charts.
-/

noncomputable section

universe u

open CategoryTheory Opposite Limits Simplicial AlgebraicGeometry SSet InfinityCat TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
open DerivedGeometry.Prestack (QCoh sheafPullback underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

section Slices

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- **A coproduct with the value at an initial point** is an initial point of the slice. -/
theorem exists_isInitial_slice {a : W.obj} (ha : IsInitial a) {b c : V.obj} {m : F.obj a ⟶ c}
    {n : b ⟶ c}
    (h : ∀ {y : V.obj} (f : F.obj a ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g) :
    ∃ (z : (sliceTotal F b).obj) (_ : IsInitial z), W.p.obj z.1 = V.p.obj c := by
  obtain ⟨w, φ, hφ⟩ := W.exists_lift a (eqToHom (F.w_obj a).symm ≫ V.p.map m)
  have e : W.p.obj w = V.p.obj c :=
    IsHomLift.codomain_eq W.p (eqToHom (F.w_obj a).symm ≫ V.p.map m) φ
  have hφ' : W.p.map φ = eqToHom (F.w_obj a).symm ≫ V.p.map m ≫ eqToHom e.symm := by
    simpa using IsHomLift.fac' W.p (eqToHom (F.w_obj a).symm ≫ V.p.map m) φ
  obtain ⟨χ, hχ, hχ'⟩ := V.exists_factor m (F.map φ) (eqToHom (e.symm.trans (F.w_obj w).symm))
    (by simp [map_map_eq, hφ'])
  let z₀ : (sliceTotal F b).obj := ⟨w, n ≫ χ⟩
  have hex (z : (sliceTotal F b).obj) : Nonempty (z₀ ⟶ z) := by
    obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h (F.map (ha.to z.1)) z.2
    obtain ⟨f, hf, hf'⟩ := W.exists_factor φ (ha.to z.1)
      (eqToHom e ≫ V.p.map s ≫ eqToHom (F.w_obj z.1)) (by
        have h₁ := congrArg V.p.map hs
        rw [V.p.map_comp, map_map_eq] at h₁
        simp [hφ', reassoc_of% h₁])
    have h₂ : χ ≫ F.map f = s := V.hom_ext_of_factor m (by simp [map_map_eq, hχ, hf]) (by
      rw [reassoc_of% hχ', ← F.map_comp, hf', hs])
    exact ⟨⟨f, (Category.assoc _ _ _).trans ((congrArg (n ≫ ·) h₂).trans hs')⟩⟩
  refine ⟨z₀, IsInitial.ofUniqueHom (fun z => (hex z).some) fun z f => ?_, e⟩
  generalize (hex z).some = g
  have h₁ (f : z₀ ⟶ z) : m ≫ χ ≫ F.map f.1 = F.map (ha.to z.1) ∧ n ≫ χ ≫ F.map f.1 = z.2 :=
    ⟨by rw [reassoc_of% hχ', ← F.map_comp, ha.hom_ext (φ ≫ f.1) (ha.to z.1)],
      (Category.assoc _ _ _).symm.trans f.2⟩
  have h₂ := (h _ _).unique (h₁ f) (h₁ g)
  refine CategoryOfElements.ext _ _ _ (W.hom_ext_of_factor φ ?_ (ha.hom_ext _ _))
  exact (cancel_mono _).1 ((cancel_epi _).1
    (by simpa [hχ, map_map_eq] using congrArg V.p.map h₂))

end Slices

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Crystals on a prestack with an initial point are complexes on its affine scheme. -/
theorem isEquivalence_chartComplex {P : ClassicalPrestack k} {x : P.obj} (hx : IsInitial x)
    [Algebra.Smooth k (P.p.obj x)] : (chartComplex x).IsEquivalence := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily k
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  let T := elementsProj P (coyoneda.obj (op x))
  have : T.toFunctor.Full := ⟨fun f => ⟨⟨f, hx.hom_ext _ _⟩, rfl⟩⟩
  have : T.toFunctor.Faithful := ⟨fun h => CategoryOfElements.ext _ _ _ h⟩
  have h₁ : (sheafPullback (deRhamMap T)).IsEquivalence :=
    Prestack.isEquivalence_qcohHo_map_of_rlp _ (MorphismProperty.of_isPullback
      (isPullback_deRhamPoints T)
      (trivialFibrations_nerveMap T.toFunctor fun y => ⟨⟨y, hx.to y⟩, rfl⟩))
  have h₂ := isEquivalence_sheafPullback_chartToScheme P x
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh P.deRham)
    (hD := isStableCategory_qcoh (elementsPrestack P (coyoneda.obj (op x))).deRham)
    (areNaturallyEquivalent_chartToScheme P x)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨α⟩ := h
  have := @Functor.isEquivalence_of_iso _ _ _ _ _ _ α.symm h₁
  have : (chartRestriction x).IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (chartRestriction x) _ h₂ this
  exact inferInstanceAs (chartRestriction x ⋙ toComplex x).IsEquivalence

open SmoothCrystals (inverseImage functionsModule inverseImageFunctions)

attribute [local instance] functionsModule

section Values

variable {C : Type u} [CommRing C] [Algebra k C] [Algebra.Smooth k C]
  {K : DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
  (h : IsUnitValued C ((crystal k C).obj K))

include h

/-- In coordinates a crystal with unit values is a finite module. -/
theorem exists_finite_single_iso_of_coordinates {n : ℕ} (c : CoordinateSystem k C (Fin n)) :
    ∃ N : ModuleCat.{u} (differentialOperators k C), Module.Finite C N ∧
      Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj N) := by
  obtain ⟨x, hx, ⟨i⟩⟩ := h
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  obtain ⟨E, hE, hE'⟩ := extendsCrystalSections_crystal k C c
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k C)
  have := isSeparated_algSpec (CommAlgCat.of k C)
  obtain ⟨N, hN, ⟨j⟩⟩ := exists_finite_single_iso_schemeDeRham (σ := σ)
    (𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))) (isEquivalence_toAnimated k)
    hE hE' hx
  exact ⟨N, hN, ⟨(crystal k C).preimageIso (i.symm ≪≫ j)⟩⟩

/-- **A crystal with unit values is a finite module** over the operators. -/
theorem exists_finite_single_iso :
    ∃ N : ModuleCat.{u} (differentialOperators k C), Module.Finite C N ∧
      Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj N) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k C))
  have key (B : Type u) [CommRing B] [Algebra C B] [Algebra k B] [IsScalarTower k C B]
      [Algebra.Smooth C B] (hB : ∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n))) :
      (∀ m : ℤ, m ≠ 0 → IsZero ((inverseImage k C B).obj ((H m).obj K))) ∧
        Module.Finite B (B ⊗[C] (H 0).obj K) := by
    obtain ⟨n, ⟨c⟩⟩ := hB
    have : Algebra.Smooth k B := Algebra.Smooth.comp k C B
    have : Module.Flat C B := inferInstance
    obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
      (R := C) (S := B)
    let f := IsScalarTower.toAlgHom k C B
    have hB : IsUnitValued B ((crystal k B).obj ((derivedPullback f).obj K)) := by
      obtain ⟨x, hx, ⟨i⟩⟩ := isUnitValued_algPullback C B _ h
      exact ⟨x, hx, ⟨i ≪≫ (derivedPullbackCompCrystal f).symm.app K⟩⟩
    obtain ⟨N, hN, ⟨j⟩⟩ := exists_finite_single_iso_of_coordinates hB c
    obtain ⟨G, -, -, -, -, -, hG⟩ := exists_derivedInverseImage (k := k) C B
    obtain ⟨a⟩ := (isInverseImageAlong_derivedPullback f).nonempty_iso (f := f)
      hG.isInverseImageAlong
    obtain ⟨d⟩ := hG.nonempty_iso_mapDerivedCategory
    have e (m : ℤ) : (inverseImage k C B).obj ((H m).obj K) ≅
        (DerivedCategory.homologyFunctor _ m).obj ((DerivedCategory.singleFunctor _ 0).obj N) :=
      ((inverseImage k C B).mapDerivedHomologyIso m).symm.app K ≪≫
        (DerivedCategory.homologyFunctor _ m).mapIso ((a ≪≫ d).symm.app K ≪≫ j)
    refine ⟨fun m hm => IsZero.of_iso ?_ (e m), ?_⟩
    · rcases lt_or_gt_of_ne hm with hm | hm
      · exact DerivedCategory.isZero_of_isGE _ 0 m hm
      · exact DerivedCategory.isZero_of_isLE _ 0 m hm
    · let i : (inverseImage k C B).obj ((H 0).obj K) ≅ N :=
        e 0 ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N
      have := Module.Finite.of_surjective (SmoothCrystals.functionsMap i.inv)
        (ConcreteCategory.bijective_of_isIso i.inv).2
      exact Module.Finite.equiv (inverseImageFunctions ((H 0).obj K))
  have hz (m : ℤ) (hm : m ≠ 0) : IsZero ((H m).obj K) := by
    refine ModuleCat.isZero_iff_subsingleton.2 (not_nontrivial_iff_subsingleton.1 fun _ => ?_)
    obtain ⟨f, hf⟩ := exists_away_inverseImage_nontrivial ((H m).obj K)
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away f) f
    obtain ⟨hc, hN⟩ := hf (Localization.Away f)
    exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero ((key _ hc).1 m hm))
  have hf : Module.Finite C ((H 0).obj K) := by
    obtain ⟨s, hs, hc⟩ := Presentation.exists_finset_coordinates (k := k) (A := C) C
    have (g : s) : IsLocalizedModule.Away g.1
        (TensorProduct.mk C (Localization.Away g.1) ((H 0).obj K) 1) :=
      (isLocalizedModule_iff_isBaseChange (.powers g.1) (Localization.Away g.1) _).2
        (TensorProduct.isBaseChange C _ _)
    refine Module.Finite.of_localizationSpan_finite' s hs (Rₚ := fun g => Localization.Away g.1)
      (fun g => TensorProduct.mk C (Localization.Away g.1) ((H 0).obj K) 1) fun g => ?_
    have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away g.1) g.1
    exact (key _ (hc g.1 g.2 _).1).2
  have : K.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun m hm => hz m hm.ne
  have : K.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun m hm => hz m hm.ne'
  obtain ⟨N, ⟨i⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K 0
  let j : (H 0).obj K ≅ N :=
    (H 0).mapIso i ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N
  exact ⟨N, .of_surjective (SmoothCrystals.functionsMap j.hom)
    (ConcreteCategory.bijective_of_isIso j.hom).2, ⟨i⟩⟩

end Values

open SatakeTheory.Transforms (nonempty_map_comp_chartComplex)
open LanglandsSpectral (sliceBase sliceMap deRhamMap_sliceMap_comp)

variable {W V : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {a : W.obj}
  (ha : IsInitial a) {b c : V.obj} [Algebra.Smooth k (V.p.obj b)] [Algebra.Smooth k (V.p.obj c)]
  (hb : ∀ x : V.obj, ∃ (c : V.obj) (m : x ⟶ c) (n : b ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : V.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {m : F.obj a ⟶ c} {n : b ⟶ c}
  (h : ∀ {y : V.obj} (f : F.obj a ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
  {M : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} (hM : HasUnitValues M)
  {B : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
  {e : Edge M ((underlyingPullback (deRhamMap F)).app _ B)}
  (he : IsUniversalArrow (underlyingPullback (deRhamMap F)) e)

include ha hb h hM he in
/-- **Shriek images of crystals with unit values on charts** are shriek images of finite modules. -/
theorem exists_isUniversalArrowTo_chartComplex :
    ∃ (f : V.p.obj b →ₐ[k] V.p.obj c)
      (N : ModuleCat.{u} (differentialOperators k (V.p.obj c))) (_ : Module.Finite (V.p.obj c) N)
      (η : (DerivedCategory.singleFunctor _ 0).obj N ⟶
        (derivedPullback f).obj ((chartComplex b).obj (hoObj B))),
      (derivedPullback f).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  -- the slices
  let η : hoObj M ⟶ (sheafPullback (deRhamMap F)).obj (hoObj B) :=
    Truncated.HomotopyCategory.homMk e.toTruncated
  have hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η := fun Z => by
    obtain ⟨z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Z
    exact he.bijective_homMk z
  have hk := isKeptUniversal_sliceMap F hb hη
  obtain ⟨z, hz, hc⟩ := exists_isInitial_slice F ha h
  let b₁ : (sliceBase b).obj := ⟨b, 𝟙 b⟩
  let hb₁ : IsInitial b₁ := IsInitial.ofUniqueHom (fun y => ⟨y.2, Category.id_comp y.2⟩)
    fun y f => CategoryOfElements.ext _ _ _ ((Category.id_comp f.1).symm.trans f.2)
  have : Algebra.Smooth k ((sliceBase b).p.obj b₁) := ‹Algebra.Smooth k (V.p.obj b)›
  have : Algebra.Smooth k ((sliceTotal F b).p.obj z) := by
    change Algebra.Smooth k (W.p.obj z.1)
    rwa [hc]
  have := isEquivalence_chartComplex hz
  have := isEquivalence_chartComplex hb₁
  obtain ⟨d⟩ := nonempty_map_comp_chartComplex (sliceMap F b) (hb₁.to ((sliceMap F b).obj z))
  have h₁ := (Functor.IsUniversalArrowTo.map_equivalence_iff d.symm _).2 hk
  -- the source
  let C : CommAlgCat.{u} k := (sliceTotal F b).p.obj z
  let M₁ := (sheafPullback (deRhamMap (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op b))))).obj
    (hoObj M)
  obtain ⟨N, hN, ⟨i⟩⟩ : ∃ N : ModuleCat.{u} (differentialOperators k C), Module.Finite C N ∧
      Nonempty ((chartComplex z).obj M₁ ≅ (DerivedCategory.singleFunctor _ 0).obj N) := by
    refine exists_finite_single_iso ?_
    obtain ⟨x, hx, ⟨j⟩⟩ := exists_hasUnitValues_sheafPullback
      (deRhamMap (pointFunctor (sliceTotal F b) (𝟙 (pointSpec z))))
      (exists_hasUnitValues_sheafPullback _ ⟨M, hM, ⟨Iso.refl _⟩⟩ :
        ∃ x, HasUnitValues x ∧ Nonempty (hoObj x ≅ M₁))
    exact ⟨x, hx, ⟨j ≪≫ ((crystal k C).asEquivalence.counitIso.app _).symm⟩⟩
  -- the target
  obtain ⟨d'⟩ := nonempty_map_comp_chartComplex (elementsProj V (coyoneda.obj (op b)))
    (w := b₁) (𝟙 b)
  obtain ⟨j⟩ : Nonempty (derivedPullback (imageMap (elementsProj V (coyoneda.obj (op b)))
      (w := b₁) (𝟙 b)).hom ≅ 𝟭 _) := by
    have h : (imageMap (elementsProj V (coyoneda.obj (op b))) (w := b₁) (𝟙 b)).hom =
        AlgHom.id k (V.p.obj b) :=
      congrArg CommAlgCat.Hom.hom ((Category.comp_id _).trans (V.p.map_id b))
    rw [h]
    exact (isInverseImageAlong_derivedPullback _).nonempty_id_iso
  let t := (j.app _).symm ≪≫ d'.app (hoObj B)
  have h₂ := (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff t.inv _).2 h₁)
  have key : ∃ C : CommAlgCat.{u} k, C = V.p.obj c ∧ ∃ (_ : Algebra.Smooth k C)
      (f : V.p.obj b →ₐ[k] C) (N : ModuleCat.{u} (differentialOperators k C))
      (_ : Module.Finite C N) (η : (DerivedCategory.singleFunctor _ 0).obj N ⟶
        (derivedPullback f).obj ((chartComplex b).obj (hoObj B))),
      (derivedPullback f).IsUniversalArrowTo η := ⟨C, hc, ‹_›, _, N, hN, _, h₂⟩
  obtain ⟨_, rfl, _, h⟩ := key
  exact h

end SatakeTheory.CoarseFunctor.Joint

end
