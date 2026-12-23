import Canon.Lemmas.MainEquivalence.Exchange.Proofs.HalfTwistedIntegrals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExchangedImages
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares

/-!
# Signs of sheaves on products

A central involution of a prestack in groupoids acts on the points of its products with any
prestack, and so on the sheaves there.  It fixes the sheaves from the second factor.  So the direct
images on a stack of products of half-twisted crystals with sheaves on another prestack are
half-twisted.

## Main definitions and results

* `SatakeTheory.MainEquivalence.prodPoints`: the action on the points of a product.
* `SatakeTheory.MainEquivalence.map_centralSign_comp_of_points`: signs before arrows to products.
* `SatakeTheory.MainEquivalence.exists_halfTwisted_iso_of_isDirectImage`: direct images of
  half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsTheory.Hecke ClassicalLanglands AlgebraicGeometry
open DerivedGeometry.Prestack (qcohMonoidal dgPoints dgPointsMap dgPointsMap_comp prod
  isPullback_dgPointsMap_prod pullbackColourMap)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [CommRing k] {B : ClassicalPrestack k} {β : B.baseCenter} (hβ : β * β = 1)
  (Y : Prestack k)

/-- **The action of a central involution on the points of a product.** -/
def prodPoints : (dgPoints (prod B.deRham Y) : SSet.{u + 1}) ⊗
    nerve (SingleObj (ULift.{u + 1} ℤˣ)) ⟶ dgPoints (prod B.deRham Y) :=
  (isPullback_dgPointsMap_prod B.deRham Y).lift (fst _ _ ≫ dgPointsMap (prod.snd _ _))
    (dgPointsMap (prod.fst _ _) ▷ _ ≫ centrePoints (involutionHom.{u} β hβ)) (by
      rw [Category.assoc, Category.assoc, centrePoints_algebra, Prestack.dgPointsMap_algebra,
        whiskerRight_fst_assoc, Prestack.dgPointsMap_algebra])

theorem prodPoints_fst : prodPoints hβ Y ≫ dgPointsMap (prod.fst B.deRham Y) =
    dgPointsMap (prod.fst B.deRham Y) ▷ _ ≫ centrePoints (involutionHom.{u} β hβ) :=
  (isPullback_dgPointsMap_prod B.deRham Y).lift_snd _ _ _

theorem prodPoints_snd : prodPoints hβ Y ≫ dgPointsMap (prod.snd B.deRham Y) =
    fst _ _ ≫ dgPointsMap (prod.snd B.deRham Y) :=
  (isPullback_dgPointsMap_prod B.deRham Y).lift_fst _ _ _

/-- The unit moves no point. -/
theorem lift_basePoint_prodPoints : CartesianMonoidalCategory.lift (𝟙 (dgPoints _ : SSet.{u + 1}))
    (SSet.const (MonoidAction.basePoint (ULift.{u + 1} ℤˣ))) ≫ prodPoints hβ Y = 𝟙 _ := by
  refine (isPullback_dgPointsMap_prod B.deRham Y).hom_ext ?_ ?_
  · rw [Category.assoc, prodPoints_snd, lift_fst_assoc]
  · have h := dgPointsMap (prod.fst B.deRham Y) ≫=
      lift_basePoint_centrePoints (involutionHom.{u} β hβ)
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at h
    rw [Category.assoc, prodPoints_fst, ← Category.assoc, lift_whiskerRight, Category.id_comp, h]

/-- The action keeps the algebras. -/
theorem prodPoints_algebra : prodPoints hβ Y ≫ dgPoints.algebra (prod B.deRham Y) =
    fst _ _ ≫ dgPoints.algebra (prod B.deRham Y) := by
  rw [← Prestack.dgPointsMap_algebra (prod.snd B.deRham Y), ← Category.assoc, prodPoints_snd,
    Category.assoc]

end Points

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours additive_sheafToColours

/-- **Signs before arrows to products**: let the units `1` and `-1` act on the points of `W`, and
by central involutions on two prestacks below it.  If the sign of a crystal `N` is minus one, so is
that of a crystal `F` before arrows to products of `N` with a sheaf from fixed points. -/
theorem map_centralSign_comp_of_points [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W Y : Prestack k} {B T : ClassicalPrestack k}
    {β : B.baseCenter} (hβ : β * β = 1) {γ : T.baseCenter} (hγ : γ * γ = 1)
    {G : (dgPoints W : SSet.{u + 1}) ⊗ nerve (SingleObj (ULift.{u + 1} ℤˣ)) ⟶ dgPoints W}
    (hG : CartesianMonoidalCategory.lift (𝟙 (dgPoints W : SSet.{u + 1}))
      (SSet.const (MonoidAction.basePoint (ULift.{u + 1} ℤˣ))) ≫ G = 𝟙 _)
    (hGa : G ≫ dgPoints.algebra W = fst _ _ ≫ dgPoints.algebra W) {p : W ⟶ B.deRham}
    (hp : dgPointsMap p ▷ _ ≫ centrePoints (involutionHom.{u} β hβ) = G ≫ dgPointsMap p)
    {d : W ⟶ T.deRham}
    (hd : dgPointsMap d ▷ _ ≫ centrePoints (involutionHom.{u} γ hγ) = G ≫ dgPointsMap d)
    {s : W ⟶ Y} (hs : G ≫ dgPointsMap s = fst _ _ ≫ dgPointsMap s) {F : ColoursQCoh hm B.deRham}
    {N : ColoursQCoh hm T.deRham} {V : ColoursQCoh hm Y}
    (a : (pullbackColourMap hm p).obj F ⟶
      (pullbackColourMap hm d).obj N ⊗ (pullbackColourMap hm s).obj V)
    (hN : centralSign hm T γ hγ N = -𝟙 N) :
    (pullbackColourMap hm p).map (centralSign hm B β hβ F) ≫ a =
      (pullbackColourMap hm p).map (-𝟙 F) ≫ a := by
  have := additive_pullbackColours hm p
  have := additive_pullbackColours hm d
  let c := sectionsCentre (moduleFamilyProj k) (dgPoints.algebra W) G hG hGa involution
  let σ (A : ColoursQCoh hm W) : A ⟶ A :=
    transHom (P := sectionsIndex (moduleFamilyProj k) (dgPoints.algebra W)) c
      (sectionsIndex_map_centre _ _ _ _ _ _) A
  have hσ {A A' : ColoursQCoh hm W} (f : A ⟶ A') : f ≫ σ A' = σ A ≫ f :=
    Subtype.ext (c.naturality f.1)
  have hσ' (A A' : ColoursQCoh hm W) : σ (A ⊗ A') = σ A ⊗ₘ σ A' :=
    transHom_tensorColour (isOperatorCategory_homotopyIndex (qcohMonoidal hm W)) _ _ A A'
  have h₁ {D : ClassicalPrestack k} {δ : D.baseCenter} (hδ : δ * δ = 1) {q : W ⟶ D.deRham}
      (hq : dgPointsMap q ▷ _ ≫ centrePoints (involutionHom.{u} δ hδ) = G ≫ dgPointsMap q)
      (A : ColoursQCoh hm D.deRham) : (pullbackColourMap hm q).map (centralSign hm D δ hδ A) =
        σ ((pullbackColourMap hm q).obj A) := by
    have key : ∀ f : (Prestack.QCohTensor D.deRham : SSet.{u + 1}) ⟶ Prestack.QCohTensor W,
        sectionsPullback (moduleFamilyProj k) (dgPointsMap q) (Prestack.dgPointsMap_algebra _) = f →
        (hoFunctor.map f).toFunctor.map ((sectionsCentre (moduleFamilyProj k)
          (dgPoints.algebra D.deRham) (centrePoints (involutionHom.{u} δ hδ))
          (lift_basePoint_centrePoints _) (centrePoints_algebra _) involution).app A.1) =
        c.app ((hoFunctor.map f).toFunctor.obj A.1) := by
      rintro _ rfl
      exact sectionsFunctor_map_centre _ _ _ _ _ _ _ _ _ _ hq _ _
    exact Subtype.ext (key _ (sectionsPullback_dgPointsMap _))
  have h₂ : σ ((pullbackColourMap hm s).obj V) = 𝟙 _ := by
    have key : ∀ f : (Prestack.QCohTensor Y : SSet.{u + 1}) ⟶ Prestack.QCohTensor W,
        sectionsPullback (moduleFamilyProj k) (dgPointsMap s) (Prestack.dgPointsMap_algebra _) = f →
        c.app ((hoFunctor.map f).toFunctor.obj V.1) = 𝟙 _ := by
      rintro _ rfl
      exact sectionsCentre_app_eq_id _ _ _ _ _ _ _ _ hs _ _
    exact Subtype.ext (key _ (sectionsPullback_dgPointsMap _))
  rw [h₁ hβ hp, ← hσ, hσ', h₂, ← h₁ hγ hd, hN, Functor.map_neg, CategoryTheory.Functor.map_id,
    tensorHom_id]
  refine (congrArg (a ≫ ·) (Functor.map_neg (tensorRight _))).trans ?_
  rw [CategoryTheory.Functor.map_id, Preadditive.comp_neg, Functor.map_neg, Preadditive.neg_comp,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg Neg.neg (Category.comp_id a)

/-- **Direct images of half-twisted crystals are half-twisted**, also after a product with a sheaf
on another prestack. -/
theorem exists_halfTwisted_iso_of_isDirectImage {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    {W : ClassicalPrestack k} {L : StackLine W} {Y : Prestack k} {c : Y ⟶ tuplesDeRham X ι}
    {d : prod (squareRootGerbe L).deRham Y ⟶ ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    (hd : d ≫ Tori.bundlePart X (squareRootGerbe L) ι = prod.fst _ _)
    (hd' : d ≫ Tori.tuplePart (squareRootGerbe L) ι = prod.snd _ _ ≫ c)
    (N : HoHalfTwistedProd L (pointsStack X ι)) (V : sheafColours Y)
    {F : sheafColours (squareRootGerbe L).deRham}
    {a : (colourPullback (prod.fst (squareRootGerbe L).deRham Y)).obj F ⟶
      (colourPullback d).obj ((toSheafColours _).obj ((ofHalfTwistedProd L _).obj N)) ⊗
        (colourPullback (prod.snd _ _)).obj V} (ha : IsDirectImage _ a) :
    ∃ F' : HoHalfTwisted L, Nonempty ((toSheafColours _).obj ((ofHalfTwisted L).obj F') ≅ F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let Z := squareRootGerbe L
  have hβ := gerbeCentre_mul_self L
  let γ := prodNegCentre (k := .of k) L (pointsStack X ι)
  have hγ : γ * γ = 1 := prodNegCentre_mul_self (k := .of k) L _
  have hd₀ : dgPointsMap d ▷ _ ≫ centrePoints (involutionHom.{u} γ hγ) =
      prodPoints hβ Y ≫ dgPointsMap d := by
    refine (isPullback_dgPointsMap_of_proj (isPullback_bundlePart Z)).hom_ext ?_ ?_
    · have h := centrePoints_natural (involutionHom.{u} γ hγ) (involutionHom.{u} _ hβ)
        (ClassicalPrestack.fiberProductFst _ _) fun m x => by
          obtain ⟨m⟩ := m
          rcases Int.units_eq_one_or m with rfl | rfl
          · rw [show (⟨1⟩ : ULift.{u + 1} ℤˣ) = 1 from rfl, map_one, map_one]
            rfl
          · rw [involutionHom_neg_one, involutionHom_neg_one]
            rfl
      have e : dgPointsMap d ≫ dgPointsMap (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductFst _ _)) = dgPointsMap (prod.fst Z.deRham Y) :=
        (dgPointsMap_comp _ _).symm.trans (congrArg dgPointsMap hd)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.symm)).trans ?_
      rw [← comp_whiskerRight_assoc, e, ← prodPoints_fst, Category.assoc]
      exact congrArg (_ ≫ ·) e.symm
    · have h := centrePoints_natural (involutionHom.{u} γ hγ) 1
        (ClassicalPrestack.fiberProductSnd _ _) fun m x => by
          obtain ⟨m⟩ := m
          rcases Int.units_eq_one_or m with rfl | rfl
          · rw [show (⟨1⟩ : ULift.{u + 1} ℤˣ) = 1 from rfl, map_one, map_one]
            rfl
          · rw [involutionHom_neg_one]
            rfl
      rw [centrePoints_one, whiskerRight_fst] at h
      have e : dgPointsMap d ≫ dgPointsMap (Tori.tuplePart Z ι) =
          dgPointsMap (prod.snd Z.deRham Y) ≫ dgPointsMap c :=
        (dgPointsMap_comp _ _).symm.trans ((congrArg dgPointsMap hd').trans (dgPointsMap_comp _ _))
      have h' : centrePoints (involutionHom.{u} γ hγ) ≫ dgPointsMap (Tori.tuplePart Z ι) =
          fst _ _ ≫ dgPointsMap (Tori.tuplePart Z ι) := by
        rw [Tori.tuplePart, dgPointsMap_comp, reassoc_of% h]
      rw [Category.assoc, h', whiskerRight_fst_assoc, e, Category.assoc, e, ← Category.assoc,
        ← prodPoints_snd, Category.assoc]
  have hN := (centralSign_eq_neg_iff hm γ hγ N.as.as.1).2
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 N.as.as.2)
  have hF := (ha F).1 (map_centralSign_comp_of_points hm hβ hγ (lift_basePoint_prodPoints hβ Y)
    (prodPoints_algebra hβ Y) (prodPoints_fst hβ Y).symm hd₀ (prodPoints_snd hβ Y) a hN)
  have : (toSheafColours Z.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Z.deRham)
  let M := (toSheafColours Z.deRham).objPreimage F
  let i := (toSheafColours Z.deRham).objObjPreimageIso F
  exact ⟨SSet.hoObj ⟨M.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((centralSign_eq_neg_iff hm (gerbeCentre L) hβ M.as.as).1
      (centralSign_eq_neg_of_iso hm _ i hF))⟩, ⟨i⟩⟩

end SatakeTheory.MainEquivalence

end
