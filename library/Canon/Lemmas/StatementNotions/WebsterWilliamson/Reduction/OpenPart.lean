import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.EmptyVertex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.MapsEquiv
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.OpenFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenImmersion

/-!
# The groups on the open part of a linear stack

The functions on the linear stack of a braid word that vanish on the loci are supported on the open
part, and there they are all functions. So their extensions are the extensions on the open part.

## Main definitions

* `WebsterWilliamson.openInclusion`: the inclusion of the open part.
* `WebsterWilliamson.openFunctionsHom`: the functions that vanish on the loci, among all functions.

## Main results

* `WebsterWilliamson.isSupportedOn_openFunctions`: they are supported on the open part.
* `WebsterWilliamson.isMapsEquiv_openFrobenius`: their groups are those of the open part.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson.Edge

attribute [local instance] Abelian.hasFiniteBiproducts

namespace linearStack

variable {ι κ : Type} [Fintype κ] {χ : ι → κ → ℤ} {C C' : Set (Finset ι)} {k : Type} [CommRing k]
  (h : C ⊆ C')

theorem isSmooth_inclusion : (inclusion χ k h).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  let v : openPoints C B := y
  let g₀ : (linearStack χ C' k).Group (B ⧸ I) := g
  let u : openPoints C' (B ⧸ I) := g₀ • mapPoint f x
  have huv : u.1 = Ideal.Quotient.mk I ∘ v.1 :=
    congrArg (fun y : openPoints C (B ⧸ I) ↦ y.1) hg
  have hv : ∀ J ∈ C', Ideal.span (v.1 '' J) = ⊤ := fun J hJ ↦ by
    have h₁ : (Ideal.span (v.1 '' J)).map (Ideal.Quotient.mk I) = ⊤ := by
      rw [Ideal.map_span, ← Set.image_comp, ← huv]
      exact u.2 J hJ
    have h₂ : Ideal.span (v.1 '' J) ⊔ I = ⊤ := by
      have := Ideal.comap_map_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
        (Ideal.span (v.1 '' J))
      rwa [h₁, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, eq_comm] at this
    obtain ⟨a, ha, i, hi, hai⟩ := Submodule.mem_sup.1 (h₂ ▸ Submodule.mem_top : (1 : B) ∈ _)
    have hi' : IsNilpotent i := ⟨2, by
      have := Ideal.pow_mem_pow hi 2
      rwa [hI] at this⟩
    refine Ideal.eq_top_of_isUnit_mem _ ha ?_
    rw [← sub_eq_of_eq_add hai.symm]
    exact hi'.isUnit_one_sub
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx B I hI (⟨v.1, hv⟩ : openPoints C' B) f g₀
    (show (u : openPoints C' (B ⧸ I)) = _ from Subtype.ext huv)
  exact ⟨f', g', h₁, h₂, (congrArg (inclusion χ k h).onPoints h₃ :)⟩

end linearStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (χ : Coordinate w → Fin (w.length + 1) × Fin n → ℤ)

variable (k) in
/-- The inclusion of the open part where the coordinates of no locus have a common zero. -/
abbrev openInclusion : Map (linearStack χ (Set.range locus) k) (linearStack χ ∅ k) :=
  linearStack.inclusion χ k (Set.empty_subset _)

theorem isSupportedOn_openFunctions (I : Finset (Fin w.length)) :
    IsSupportedOn (openInclusion k χ) ((openFunctions (F := F) (ℓ := ℓ) χ).obj I) := by
  intro q x P
  let c := linearStack.coordinate χ ∅ k
  by_cases hP : ∃ b, ∀ j ∈ locus (w := w) b, (c j).value q.point ∈ P.asIdeal
  · obtain ⟨b, hb⟩ := hP
    let J : Finset (Coordinate w) := I.map .inr
    let Z : Finset (Index w) ⥤ Set (SemiInvariant (linearStack χ ∅ k)) :=
      withLoci.obj J ⋙ semiInvariantSets c
    let M := (Functor.const ℕᵒᵖ).obj (ModuleCat.of ℤ_[ℓ] (ℤ →₀ ℤ_[ℓ]))
    let G := Z ⋙ locallyConstantFunctor F M (regularAut ℓ)
    let K := cubeComplex.obj G
    let y : (layerSheaf M (regularAut ℓ) Z 0).obj.obj (.op q) := (K.iCycles 0).hom.app (.op q) x
    have hy : ∀ T, cubeValue P T y = 0 := fun T ↦ by
      by_cases hT : (T.card : ℤ) = 0 ∧ P ∈ q.locus (Z.obj T)
      · obtain rfl : T = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hT.1)
        have hP : P ∈ q.locus (Z.obj {b}) := by
          rintro _ ⟨j, hj, rfl⟩
          obtain hj | hj := Finset.mem_union.1 hj
          · exact hT.2 _ ⟨j, Finset.mem_union_left _ hj, rfl⟩
          · exact hb j (by simpa using hj)
        have h₁ := cubeValue_cubeD (zero_add 1) y (T := {b}) (by simp) hP
        have h₂ : (cubeD G 0 1).hom.app (.op q) y = 0 :=
          ConcreteCategory.congr_hom (congr(($(K.iCycles_d 0 1)).hom.app (.op q))) x
        rw [h₂, map_zero, Finset.sum_singleton, Finset.erase_singleton] at h₁
        rw [← one_smul ℤ (cubeValue P ∅ y), ← edgeSign_mul_self b {b}, mul_smul, ← h₁, smul_zero]
      · rw [cubeValue, dif_neg hT, LinearMap.zero_apply]
    obtain ⟨q', f, hf, hf', h⟩ := exists_map_eq_zero hy
    refine ⟨q', f, hf, hf', .inr ?_⟩
    have := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (.op q')).map_mono (K.iCycles 0)
    refine (ModuleCat.mono_iff_injective ((K.iCycles 0).hom.app (.op q'))).1 this ?_
    exact (ConcreteCategory.congr_hom ((K.iCycles 0).hom.naturality f.op) x).trans
      (h.trans (map_zero ((K.iCycles 0).hom.app (.op q')).hom).symm)
  · push Not at hP
    choose j hj hj' using hP
    let v : openPoints ∅ q.ring := q.point
    let s : q.ring := ∏ b, v.1 (j b)
    have hs : s ∉ P.asIdeal := fun h ↦ by
      obtain ⟨b, -, hb⟩ := (P.2.prod_mem_iff).1 h
      exact hj' b hb
    have : Algebra.Etale q.ring (Localization.Away s) := .of_isLocalizationAway s
    let f := q.ofEtaleMap (Localization.Away s)
    have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
    refine ⟨_, f, q.isEtale_ofEtaleMap _, hr.ge hs, .inl
      ⟨(⟨fun i ↦ algebraMap q.ring _ (v.1 i), ?_⟩ :
        openPoints (Set.range locus) (Localization.Away s)), Subtype.ext rfl⟩⟩
    rintro _ ⟨b, rfl⟩
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j b, hj b, rfl⟩) ?_
    exact isUnit_of_dvd_unit
      (map_dvd _ (Finset.dvd_prod_of_mem (fun b ↦ v.1 (j b)) (Finset.mem_univ b)))
      (IsLocalization.Away.algebraMap_isUnit s)

variable (k) in
/-- The coordinates of letters, as coordinates with the empty set of loci. -/
def letterCoordinates :
    (Monotone.functor (f := Finset.map .inr) fun _ _ h ↦ Finset.map_subset_map.2 h) ⋙
      (withLoci ⋙ (evaluation _ _).obj ∅) ⋙ semiInvariantSets (linearStack.coordinate χ ∅ k) ≅
        semiInvariantSets fun a ↦ linearStack.coordinate χ ∅ k (.inr a) :=
  NatIso.ofComponents fun I ↦ eqToIso <| by
    change linearStack.coordinate χ ∅ k '' (I.map .inr ∪ (∅ : Finset (Index w)).biUnion locus :) =
      (fun a ↦ linearStack.coordinate χ ∅ k (.inr a)) '' I
    rw [Finset.biUnion_empty, Finset.union_empty, Finset.coe_map, Set.image_image]
    rfl

/-- The functions that vanish on the loci, as functions on the zeros of the coordinates. -/
def openFunctionsHom : openFunctions (F := F) (ℓ := ℓ) χ ⟶
    regularFunctor F ℓ fun a ↦ linearStack.coordinate χ ∅ k (.inr a) :=
  Functor.whiskerLeft _ (lociHom _) ≫
    Functor.whiskerRight (letterCoordinates k χ).hom (locallyConstantFunctor F _ (regularAut ℓ))

theorem openFrobenius_openFunctionsHom : openFrobenius (F := F) (ℓ := ℓ) χ ≫ openFunctionsHom χ =
    openFunctionsHom (k := k) χ ≫ regularFrobenius F ℓ _ := by
  ext I : 2
  have h₁ := NatTrans.congr_app
    (lociComplexMap_lociHom (regularFrobenius F ℓ (linearStack.coordinate χ ∅ k))) (I.map .inr)
  have h₂ := (valueEndFunctor F _ (regularAut ℓ)).naturality ((letterCoordinates k χ).hom.app I)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm

theorem isZero_inverseImage_regularFunctor (hφ : (openInclusion k χ).IsSmooth)
    {J : Finset (Coordinate w)} {b : Index w} (h : locus b ≤ J) :
    IsZero ((inverseImage hφ ℤ_[ℓ]).obj
      ((regularFunctor F ℓ (linearStack.coordinate χ ∅ k)).obj J)) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ LocallyConstant.ext fun P ↦ (P.1.2.ne_top ?_).elim))))
  let v : openPoints (Set.range locus) p.unop.ring := p.unop.point
  refine top_le_iff.1 ((v.2 _ ⟨b, rfl⟩).ge.trans (Ideal.span_le.2 ?_))
  rintro _ ⟨j, hj, rfl⟩
  exact P.2 _ ⟨j, h hj, rfl⟩

variable [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

theorem isMapsEquiv_openFrobenius :
    IsMapsEquiv ℤ_[ℓ] K
      (regularFrobenius F ℓ fun a ↦ linearStack.coordinate χ (Set.range locus) k (.inr a))
      (constantFunctor F ℓ (fun a ↦ linearStack.coordinate χ (Set.range locus) k (.inr a)) 0 ⋙
        DerivedCategory.singleFunctor _ 0)
      (openFrobenius χ)
      (constantFunctor F ℓ (fun a ↦ linearStack.coordinate χ ∅ k (.inr a)) 0 ⋙
        DerivedCategory.singleFunctor _ 0) := by
  let φ := openInclusion k χ
  let hφ : φ.IsSmooth := linearStack.isSmooth_inclusion _
  let U := inverseImage (F := F) hφ ℤ_[ℓ]
  let c (a : Fin w.length) := linearStack.coordinate χ ∅ k (.inr a)
  let L := constantFunctor F ℓ c 0
  have h (I) : IsIso (U.map ((openFunctionsHom (F := F) (ℓ := ℓ) χ).app I)) := by
    have h₁ := isIso_map_toEmptyVertex U (withLoci.obj (I.map .inr) ⋙
      regularFunctor F ℓ (linearStack.coordinate χ ∅ k)) fun b ↦
        isZero_inverseImage_regularFunctor χ hφ (b := b) fun j hj ↦
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_singleton_self b, hj⟩)
    have h₃ := IsIso.comp_isIso' h₁ (Functor.map_isIso U
      ((locallyConstantFunctor F _ (regularAut ℓ)).map ((letterCoordinates k χ).hom.app I)))
    exact (U.map_comp _ _).symm ▸ h₃
  have h' : IsIso (Functor.whiskerRight (openFunctionsHom χ) U) :=
    (NatTrans.isIso_iff_isIso_app _).2 h
  let e : openFunctions χ ⋙ U ≅
      regularFunctor F ℓ fun a ↦ linearStack.coordinate χ (Set.range locus) k (.inr a) :=
    asIso (Functor.whiskerRight (openFunctionsHom χ) U) ≪≫ inverseImageIso _ (regularAut ℓ) hφ c
  have := hasExt_of_hasDerivedCategory
    (Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
  have := hasExt_of_hasDerivedCategory
    (Sheaf (etaleTopology (linearStack χ (Set.range locus) k) F) (ModuleCat.{0} ℤ_[ℓ]))
  have h₁ := IsMapsEquiv.of_functor (R := ℤ_[ℓ]) (K := K) (t := openFrobenius χ) U L fun I J n ↦
    bijective_mapExtAddHom_of_isSupportedOn hφ (fun _ ↦ Function.bijective_id)
      (fun _ _ _ _ _ h ↦ Subtype.ext congr(($h : openPoints ∅ _).1))
        (isSupportedOn_openFunctions χ I) _ n
  refine IsMapsEquiv.symm
    (h₁.trans (.of_iso e ?_ (Functor.isoWhiskerRight (inverseImageIso _ _ hφ c) _)))
  have h₂ := whiskerRight_inverseImage_comp_inverseImageIso_hom (F := F) _ (regularAut ℓ) hφ c
  have h₃ := congrArg (Functor.whiskerRight · U)
    (openFrobenius_openFunctionsHom (F := F) (ℓ := ℓ) χ)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at h₃
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans
    ((Category.assoc _ _ _).trans ((congrArg (Functor.whiskerRight _ U ≫ ·) h₂).trans
      (Category.assoc _ _ _).symm)))

end WebsterWilliamson
