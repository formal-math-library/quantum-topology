import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules

/-!
# Crystals of external products of finitely many D-modules

Let complexes of D-modules on smooth schemes be compared with crystals, compatibly with external
products of two D-modules.  Then finitely many D-modules, each placed in one degree, have an
external product on the product of the schemes: its crystal is the tensor product of the pullbacks
of their crystals, it vanishes where one of the factors does, and the dimensions add.  The same
holds on open parts of the product.

The proof is an induction over the number of factors, in the monoids of isomorphism classes of
crystals.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Chen, Geometric Representation Theory I, Lecture 11, Construction 4.1.

## Main results

* `SatakeTheory.exists_isTensorOfCrystals`: finitely many factors;
* `SatakeTheory.exists_isTensorOfCrystals_of_isOpenImmersion`: open parts of the product.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsSatake
open ClassicalLanglands (dimensionLocus IsZeroOn)
open DerivedCategory (singleFunctor)
open DerivedGeometry.PerfectStacks (qcohTensorCategory)
open DerivedGeometry.Prestack (QCoh SheafClasses exists_sheafClass_eq isSymmetricMonoidal_qcoh
  pullbackClass pullbackClass_pullbackClass pullbackClass_sheafClass qcohProj schemeDeRham
  sheafClass sheafClass_eq_iff underlyingPullback underlyingPullback_id)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {X Y : (smoothSeparatedFiniteType k).FullSubcategory}

variable {M : DModule X.obj} {N : DModule Y.obj} {U : X.obj.left.Opens} {V : Y.obj.left.Opens}

/-- External products vanish where one of the factors does. -/
theorem dModulesOff_externalDModule (hM : dModulesOff X U M) (hN : dModulesOff Y V N) :
    dModulesOff (smoothProd X Y) ((prod.fst : X.obj ⨯ Y.obj ⟶ X.obj).left ⁻¹ᵁ U ⊔
      (prod.snd : X.obj ⨯ Y.obj ⟶ Y.obj).left ⁻¹ᵁ V) (externalDModule M N) := by
  have : Smooth (X.obj ⨯ Y.obj).hom := (smoothProd X Y).property.1
  have key {Z : (smoothSeparatedFiniteType k).FullSubcategory} {O : Z.obj.left.Opens}
      {K : DModule Z.obj} (hK : dModulesOff Z O K) (W : Z.obj.left.Opens)
      (hW : Disjoint (W : Set Z.obj.left) (O : Set Z.obj.left)ᶜ) : IsZeroOn K.obj W := fun W' hW' =>
    dModulesOff_iff_isZeroOn.1 hK W' (hW'.trans (Set.disjoint_compl_right_iff_subset.1 hW))
  refine dModulesOff_iff_isZeroOn.2 ?_
  have h := isZeroOn_pairModule (prod.fst : X.obj ⨯ Y.obj ⟶ X.obj) prod.snd
    U.isOpen.isClosed_compl V.isOpen.isClosed_compl (key hM) (key hN)
    ((prod.fst : X.obj ⨯ Y.obj ⟶ X.obj).left ⁻¹ᵁ U ⊔ (prod.snd : X.obj ⨯ Y.obj ⟶ Y.obj).left ⁻¹ᵁ V)
    (Set.disjoint_left.2 fun z hz ⟨h₁, h₂⟩ => hz.elim h₁ h₂)
  rwa [← externalProduct_obj_obj] at h

/-- Inverse images vanish on preimages. -/
theorem dModulesOff_transferDModule (f : Y.obj ⟶ X.obj) (hM : dModulesOff X U M) :
    dModulesOff Y (f.left ⁻¹ᵁ U) ((transferDModule f).obj M) :=
  dModulesOff_iff_isZeroOn.2 (ClassicalLanglands.isZeroOn_transferPullback f M.property
    (dModulesOff_iff_isZeroOn.1 hM))

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}))

variable {E}

variable (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

variable (hE : TakesExternalProducts E) {m : ℕ}
  (L : Fin (m + 1) → (smoothSeparatedFiniteType k).FullSubcategory)
  (M : ∀ i, DModule (L i).obj) (e : Fin (m + 1) → ℤ) (U : ∀ i, (L i).obj.left.Opens)
  (hM : ∀ i, dModulesOff (L i) (U i) (M i)) (r : Fin (m + 1) → ℕ)
  (hr : ∀ i, (U i : Set (L i).obj.left)ᶜ ⊆ dimensionLocus (L i).obj (r i))

include hE hM hr

/-- **External products of finitely many D-modules**: on the product of the schemes there is a
D-module whose crystals are the tensor products of the pullbacks of the crystals of the factors. -/
theorem exists_isTensorOfCrystals :
    ∃ (Z : (smoothSeparatedFiniteType k).FullSubcategory) (pr : ∀ i, Z.obj ⟶ (L i).obj)
      (N : DModule Z.obj), Nonempty (IsLimit (Fan.mk Z.obj pr)) ∧
        dModulesOff Z (⨆ i, (pr i).left ⁻¹ᵁ U i) N ∧
        ((⨆ i, (pr i).left ⁻¹ᵁ U i : Z.obj.left.Opens) : Set Z.obj.left)ᶜ ⊆
          dimensionLocus Z.obj (∑ i, r i) ∧
        IsTensorOfCrystals E M e pr N (∑ i, e i) := by
  simp only [isTensorOfCrystals_iff]
  induction m with
  | zero =>
    let p : ∀ i, (L 0).obj ⟶ (L i).obj := Fin.cases (𝟙 _) fun i => i.elim0
    have hU : ⨆ i, (p i).left ⁻¹ᵁ U i = U 0 :=
      le_antisymm (iSup_le (Fin.cases le_rfl fun i => i.elim0))
        (le_iSup (fun i => (p i).left ⁻¹ᵁ U i) 0)
    refine ⟨L 0, p, M 0, ⟨Fan.IsLimit.mk _ (fun s => s.proj 0) (fun s => Fin.cases
      (Category.comp_id _) fun i => i.elim0) fun s f h => ?_⟩, ?_, ?_, ?_⟩
    · exact (Category.comp_id f).symm.trans (h 0)
    · rw [hU]
      exact hM 0
    · rw [hU]
      simpa using hr 0
    · rw [Fin.prod_univ_one, Fin.sum_univ_one]
      exact (pullCrystalClass_id _ _).symm
  | succ m ih =>
    obtain ⟨Z, pr, N, ⟨hl⟩, hN, hd, hT⟩ := ih (fun i => L i.succ) (fun i => M i.succ)
      (fun i => e i.succ) (fun i => U i.succ) (fun i => hM i.succ) (fun i => r i.succ)
      fun i => hr i.succ
    let p : ∀ i, (L 0).obj ⨯ Z.obj ⟶ (L i).obj := Fin.cases prod.fst fun i => prod.snd ≫ pr i
    have hU : ⨆ i, (p i).left ⁻¹ᵁ U i = (prod.fst : (L 0).obj ⨯ Z.obj ⟶ _).left ⁻¹ᵁ U 0 ⊔
        (prod.snd : (L 0).obj ⨯ Z.obj ⟶ _).left ⁻¹ᵁ (⨆ i, (pr i).left ⁻¹ᵁ U i.succ) := by
      rw [← (finSuccEquiv (m + 1)).symm.iSup_comp, iSup_option, Scheme.Hom.preimage_iSup]
      rfl
    refine ⟨smoothProd (L 0) Z, p, externalDModule (M 0) N, ⟨Fan.IsLimit.mk _ (fun s =>
      prod.lift (s.proj 0) (Fan.IsLimit.lift hl fun i => s.proj i.succ)) (fun s i => ?_)
      fun s f h => ?_⟩, ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact prod.lift_fst _ _
      | succ i => exact (prod.lift_snd_assoc _ _ _).trans (Fan.IsLimit.fac hl _ i)
    · refine prod.hom_ext ((h 0).trans (prod.lift_fst _ _).symm) (Fan.IsLimit.hom_ext hl _ _
        fun i => ?_)
      rw [prod.lift_snd, Fan.IsLimit.fac, Category.assoc]
      exact h i.succ
    · rw [hU]
      exact dModulesOff_externalDModule (hM 0) hN
    · rw [hU, Fin.sum_univ_succ]
      exact fun z hz => LanglandsSatake.mem_dimensionLocus_prod (hr 0 fun h => hz (.inl h))
        (hd fun h => hz (.inr h))
    · rw [Fin.sum_univ_succ, Fin.prod_univ_succ, hE.dModuleClass_externalDModule, hT, map_prod]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => (pullCrystalClass_comp _ _ _).symm)

include hloc hp in
/-- **External products on open parts of products** of schemes. -/
theorem exists_isTensorOfCrystals_of_isOpenImmersion
    {W : (smoothSeparatedFiniteType k).FullSubcategory} (q : ∀ i, W.obj ⟶ (L i).obj)
    {c : Fan fun i => (L i).obj} (hc : IsLimit c) [IsOpenImmersion (Fan.IsLimit.lift hc q).left] :
    ∃ N : DModule W.obj, dModulesOff W (⨆ i, (q i).left ⁻¹ᵁ U i) N ∧
      ((⨆ i, (q i).left ⁻¹ᵁ U i : W.obj.left.Opens) : Set W.obj.left)ᶜ ⊆
        dimensionLocus W.obj (∑ i, r i) ∧ IsTensorOfCrystals E M e q N (∑ i, e i) := by
  obtain ⟨Z, pr, N, ⟨hl⟩, hN, hd, hT⟩ := exists_isTensorOfCrystals hE L M e U hM r hr
  let j : W.obj ⟶ Z.obj := Fan.IsLimit.lift hl q
  have hj (i) : j ≫ pr i = q i := Fan.IsLimit.fac hl q i
  have hj' : Fan.IsLimit.lift hc q ≫ (hc.conePointUniqueUpToIso hl).hom = j :=
    hc.lift_comp_conePointUniqueUpToIso_hom hl
  have : IsOpenImmersion j.left := by
    rw [← hj', Over.comp_left]
    infer_instance
  have hU : ⨆ i, (q i).left ⁻¹ᵁ U i = j.left ⁻¹ᵁ ⨆ i, (pr i).left ⁻¹ᵁ U i := by
    simp only [← hj, Scheme.Hom.preimage_iSup, Over.comp_left, Scheme.Hom.comp_preimage]
  refine ⟨(transferDModule j).obj N, hU ▸ dModulesOff_transferDModule j hN, ?_, ?_⟩
  · rw [hU]
    exact fun x hx => ClassicalLanglands.preimage_dimensionLocus_le j _ (hd hx)
  · rw [isTensorOfCrystals_iff] at hT ⊢
    rw [dModuleClass_transferDModule hloc hp, hT, map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      (pullCrystalClass_comp _ _ _).symm.trans (by rw [hj])

end SatakeTheory

end
