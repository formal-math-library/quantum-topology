import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PairDescent
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TwistedDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.MainEquivalence.GerbePullback

/-!
# Half-twisted crystals on pairs of roots

Let the exterior product of two lines be the pullback of a third one along an equivalence.  The
half-twisted crystals for the third line are those crystals on pairs of square roots of the first
two on which each of the two signs is minus one.  So exterior products of half-twisted crystals are
such, and maps from an exterior product to one of them only see the half-twisted summand of a
factor.

## Main definitions

* `SatakeTheory.MainEquivalence.onRootPairs`: half-twisted crystals for a product of lines, on pairs
  of roots.
* `SatakeTheory.MainEquivalence.IsRootProduct`: products of roots, for crystals.

## Main results

* `MainEquivalence.bijective_retract_of_involution`: maps from the part of an object on which an
  involution is minus one.
* `SatakeTheory.MainEquivalence.bijective_halfTwisted_summand`: maps from exterior products.
* `SatakeTheory.MainEquivalence.full_faithful_exteriorRoots`: pullback to pairs of roots.
* `SatakeTheory.MainEquivalence.essImage_exteriorRoots`: exterior products of half-twisted crystals.
* `SatakeTheory.MainEquivalence.isRootProduct_exteriorRoots`: exterior products of roots.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor

namespace MainEquivalence

/-- **Maps from the part of an object on which an involution is minus one.** -/
theorem bijective_retract_of_involution {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [IsIdempotentComplete C]
    (Φ : C ⥤ D) [Φ.Additive] {F G : C} (r : Retract G F) {t : F ⟶ F} (ht : t ≫ t = 𝟙 F)
    [IsIso (𝟙 F + 𝟙 F)] {Z : D} (hZ : ∀ f : Φ.obj F ⟶ Z, Φ.map t ≫ f = -f)
    (h : ∀ {H : C} (i : H ⟶ F) (s : F ⟶ H), i ≫ s = 𝟙 H → i ≫ t = -i → i ≫ r.r ≫ r.i = i) :
    Function.Bijective fun f : Φ.obj G ⟶ Z => Φ.map r.r ≫ f := by
  refine ⟨fun f g e => ?_, fun f => ⟨Φ.map r.i ≫ f, ?_⟩⟩
  · have := congrArg (Φ.map r.i ≫ ·) e
    simpa [← Φ.map_comp_assoc] using this
  · have hz : f - Φ.map (r.r ≫ r.i) ≫ f = 0 :=
      SatakeTheory.CoarseFunctor.eq_zero_of_involution Φ ht (hZ _) fun i s his hi => by
        rw [Preadditive.comp_sub, ← Φ.map_comp_assoc, h i s his hi, sub_self]
    simpa using (sub_eq_zero.1 hz).symm

end MainEquivalence

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours additive_sheafToColours

section Summand

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : ClassicalPrestack k} {M : StackLine Y}
  (T : ClassicalPrestack k)

/-- **Maps from an exterior product** to a crystal on which the sign of the second factor is minus
one only see the half-twisted summand of the second factor. -/
theorem bijective_halfTwisted_summand
    {B y : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj y : hoFunctor.obj (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}))
      (hoObj B))
    (hr : ∀ H ∈ (halfTwisted M).obj (op ⦋0⦌), ∀ f : (hoObj H : hoFunctor.obj
      (QCoh (squareRootGerbe M).deRham : SSet.{u + 1})) ⟶ hoObj B, (f ≫ r.r) ≫ r.i = f)
    {K Z : ColoursQCoh hm (T.prod (squareRootGerbe M)).deRham}
    (hK : centralSign hm _ (prodCentre (1 : T.baseCenter) (gerbeCentre M))
      (prodCentre_mul_self (mul_one 1) (gerbeCentre_mul_self M)) K = 𝟙 K)
    (hZ : centralSign hm _ (prodCentre (1 : T.baseCenter) (gerbeCentre M))
      (prodCentre_mul_self (mul_one 1) (gerbeCentre_mul_self M)) Z = -𝟙 Z) :
    Function.Bijective fun f :
        (pullbackColourMap hm (deRhamMap (prodSnd T (squareRootGerbe M)))).obj
          ((sheafToColours hm _).obj (hoObj y)) ⊗ K ⟶ Z =>
      (pullbackColourMap hm (deRhamMap (prodSnd T (squareRootGerbe M)))).map
        ((sheafToColours hm _).map r.r) ▷ K ≫ f := by
  let G := squareRootGerbe M
  let P := T.prod G
  let p : P.deRham ⟶ G.deRham := deRhamMap (prodSnd T G)
  let β : P.baseCenter := prodCentre (1 : T.baseCenter) (gerbeCentre M)
  have hβ : β * β = 1 := prodCentre_mul_self (mul_one 1) (gerbeCentre_mul_self M)
  have hγ := gerbeCentre_mul_self M
  have : (pullbackColourMap hm p).Additive := additive_pullbackColours hm p
  have := isIdempotentComplete_colours hm G.deRham
  let Φ := pullbackColourMap hm p ⋙ tensorRight K
  have : Φ.Additive := inferInstance
  let c (x : (QCoh G.deRham : SSet.{u + 1}) _⦋0⦌) : ColoursQCoh hm G.deRham :=
    (sheafToColours hm G.deRham).obj (hoObj x)
  let R : Retract (c y) (c B) := r.map (sheafToColours hm G.deRham)
  have : IsIso (𝟙 (c B) + 𝟙 (c B)) := by
    let x : hoFunctor.obj (underlyingSSet (qcohMonoidal hm G.deRham)) := hoObj B
    have h₀ : IsIso (𝟙 x + 𝟙 x) := @Prestack.isIso_id_add_id k _ _ G.deRham
      (preadditiveSheaves hm G.deRham) (hoObj B)
    have h₁ : (sheafToColours hm G.deRham).map (𝟙 x + 𝟙 x) = 𝟙 (c B) + 𝟙 (c B) := by
      rw [Functor.map_add, CategoryTheory.Functor.map_id]
    rw [← h₁]
    infer_instance
  refine _root_.MainEquivalence.bijective_retract_of_involution Φ R
    (centralSign_comp_self hm G (gerbeCentre M) hγ (c B)) (fun f => ?_) fun {H} i s his hi => ?_
  · have h₁ : Φ.map (centralSign hm G (gerbeCentre M) hγ (c B)) =
        centralSign hm P β hβ (Φ.obj (c B)) := by
      refine Eq.trans ?_ (centralSign_tensor hm P β hβ _ K).symm
      rw [hK, tensorHom_id]
      exact congrArg (· ▷ K) (map_centralSign hm β hβ (prodSnd T G) (gerbeCentre M) hγ
        (fun _ => rfl) _)
    rw [h₁, ← centralSign_naturality, hZ, Preadditive.comp_neg, Category.comp_id]
  · obtain ⟨H₀, ⟨j⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm G.deRham) H
    have hH : j.hom ≫ centralSign hm G (gerbeCentre M) hγ H = -j.hom := by
      rw [← Category.comp_id (centralSign _ _ _ _ H), ← his,
        ← reassoc_of% (centralSign_naturality hm G (gerbeCentre M) hγ i),
        reassoc_of% hi, Preadditive.neg_comp, his, Preadditive.comp_neg, Category.comp_id]
    have hH₀ : H₀ ∈ (halfTwisted M).obj (op ⦋0⦌) := by
      refine (vertex_mem_fullSubcomplex_iff _).2
        ((centralSign_eq_neg_iff hm (gerbeCentre M) hγ H₀).1 ?_)
      rw [← cancel_mono j.hom, ← centralSign_naturality]
      exact hH.trans (by rw [Preadditive.neg_comp, Category.id_comp])
    have hE : (sheafToColours hm G.deRham).IsEquivalence :=
      isEquivalence_underlyingToColours (qcohMonoidal hm G.deRham)
    obtain ⟨f, hf⟩ := (sheafToColours hm G.deRham).map_surjective (X := hoObj H₀) (Y := hoObj B)
      (j.hom ≫ i)
    have h := congrArg (sheafToColours hm G.deRham).map (hr H₀ hH₀ f)
    rw [Functor.map_comp, Functor.map_comp, hf, Category.assoc, Category.assoc,
      cancel_epi j.hom] at h
    exact h

end Summand

section Signs

open TensorProduct

variable {k : Type u} [Field k] {X Y W : ClassicalPrestack k}
  {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

/-- The sign of the first root is the sign of the product. -/
theorem exteriorRoots_map_negFst (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    (exteriorRoots φ).map ((prodCentre (gerbeCentre L) 1).1.app P) =
      (gerbeCentre L₀).1.app ((exteriorRoots φ).obj P) := by
  let Q := (toRootPairs L M).obj P
  let ψ : Q ⟶ Q := (toRootPairs L M).map ((prodCentre (gerbeCentre L) 1).1.app P)
  have h : (squareRootGerbeTensor _ _).map ψ =
      negHom ((squareRootGerbeTensor _ _).obj Q) := by
    refine SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul x y =>
      let R := (X.prod Y).p.obj (rootPairs.fstRoot Q).point
      let N := transportModule (rootPairs.base_eq Q) (rootPairs.sndRoot Q).root
      let a : (rootPairs.fstRoot Q).root := x
      let b : N := y
      change (-a) ⊗ₜ[R] b = -(a ⊗ₜ[R] b)
      rw [TensorProduct.neg_tmul]
    | add u v hu hv =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ _ _).symm)
  exact (congrArg (squareRootGerbeMap F φ).map h).trans (squareRootGerbeMap_negHom F φ _)

/-- The sign of the second root is the sign of the product. -/
theorem exteriorRoots_map_negSnd (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    (exteriorRoots φ).map ((prodCentre 1 (gerbeCentre M)).1.app P) =
      (gerbeCentre L₀).1.app ((exteriorRoots φ).obj P) := by
  have h : (prodCentre 1 (gerbeCentre M)).1.app P =
      (prodCentre (gerbeCentre L) (gerbeCentre M)).1.app P ≫
        (prodCentre (gerbeCentre L) 1).1.app P :=
    ClassicalPrestack.FiberProductPoint.Hom.ext ((gerbeNeg L).hom_inv_id_app P.fst).symm
      (Category.comp_id _).symm
  rw [h, Functor.map_comp, exteriorRoots_map_neg, exteriorRoots_map_negFst]
  exact Category.id_comp _

end Signs

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y W : ClassicalPrestack k}
  {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}

section Products

variable (x : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
  (squareRootGerbe L₀).toBasedCategory)

/-- Half-twisted crystals for a line, on the pairs of roots of two lines that give its roots. -/
abbrev onRootPairs : StableHomotopy (isStableCategory_halfTwisted L₀) ⥤
    ColoursQCoh hm ((squareRootGerbe L).prod (squareRootGerbe M)).deRham :=
  ofHalfTwisted L₀ ⋙ CoarseFunctor.toColours hm _ ⋙ pullbackColourMap hm (deRhamMap x)

/-- **Products of roots**, for crystals: a functor from pairs of roots of two lines to the roots of
a third one that takes each of the two signs to the sign, and such that the crystals on the roots of
the third line are a full part of those on pairs, with all exterior products of half-twisted
crystals. -/
structure IsRootProduct : Prop where
  full : (pullbackColourMap hm (deRhamMap x)).Full
  faithful : (pullbackColourMap hm (deRhamMap x)).Faithful
  map_negFst (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    x.map ((prodCentre (gerbeCentre L) 1).1.app P) = (gerbeCentre L₀).1.app (x.obj P)
  map_negSnd (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    x.map ((prodCentre 1 (gerbeCentre M)).1.app P) = (gerbeCentre L₀).1.app (x.obj P)
  essImage {A : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (_ : A ∈ (halfTwisted L).obj (op ⦋0⦌))
    {B : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    (_ : B ∈ (halfTwisted M).obj (op ⦋0⦌)) : (onRootPairs hm x).essImage
      ((pullbackColourMap hm (deRhamMap (prodSnd _ _))).obj ((sheafToColours hm _).obj (hoObj B)) ⊗
        (pullbackColourMap hm (deRhamMap (prodFst _ _))).obj ((sheafToColours hm _).obj (hoObj A)))

namespace IsRootProduct

variable {hm x} (h : IsRootProduct hm x)

include h

/-- The sign of the second root is minus one on half-twisted crystals for the third line. -/
theorem centralSign_onRootPairs (N : StableHomotopy (isStableCategory_halfTwisted L₀)) :
    centralSign hm _ (prodCentre (1 : (squareRootGerbe L).baseCenter) (gerbeCentre M))
      (prodCentre_mul_self (mul_one 1) (gerbeCentre_mul_self M)) ((onRootPairs hm x).obj N) =
        -𝟙 _ := by
  obtain ⟨N, rfl⟩ : ∃ x : (halfTwisted L₀ : SSet.{u + 1}) _⦋0⦌, hoObj x = N := ⟨N.as.as, rfl⟩
  refine (map_centralSign hm _ _ x (gerbeCentre L₀) (gerbeCentre_mul_self L₀)
    h.map_negSnd _).symm.trans ?_
  have := additive_pullbackColours hm (deRhamMap x)
  exact (congrArg _ ((centralSign_eq_neg_iff hm (gerbeCentre L₀) (gerbeCentre_mul_self L₀) N.1).2
    ((vertex_mem_fullSubcomplex_iff _).1 N.2))).trans
      ((Functor.map_neg _).trans (congrArg _ (CategoryTheory.Functor.map_id _ _)))

/-- **Maps from exterior products to half-twisted crystals** for the product of the lines only see
the half-twisted summand of the second factor. -/
theorem bijective_comp_onRootPairs
    {B y : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj y : hoFunctor.obj (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}))
      (hoObj B))
    (hr : ∀ H ∈ (halfTwisted M).obj (op ⦋0⦌), ∀ f : (hoObj H : hoFunctor.obj
      (QCoh (squareRootGerbe M).deRham : SSet.{u + 1})) ⟶ hoObj B, (f ≫ r.r) ≫ r.i = f)
    (K : ColoursQCoh hm (squareRootGerbe L).deRham)
    (N : StableHomotopy (isStableCategory_halfTwisted L₀)) :
    Function.Bijective fun f : (pullbackColourMap hm (deRhamMap (prodSnd _ _))).obj
        ((sheafToColours hm _).obj (hoObj y)) ⊗
          (pullbackColourMap hm (deRhamMap (prodFst _ _))).obj K ⟶ (onRootPairs hm x).obj N =>
      (pullbackColourMap hm (deRhamMap (prodSnd _ _))).map ((sheafToColours hm _).map r.r) ▷
        (pullbackColourMap hm (deRhamMap (prodFst _ _))).obj K ≫ f :=
  bijective_halfTwisted_summand hm _ r hr
    (centralSign_eq_id hm _ _ (prodFst _ _) (fun _ => rfl) _) (h.centralSign_onRootPairs N)

end IsRootProduct

end Products

variable {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  (hF : IsPointEquivalence F)
  (hW : ∀ x : (squareRootGerbe L₀).obj, IsReduced ((squareRootGerbe L₀).p.obj x) →
    ∃ w : (squareRootGerbe L₀).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((squareRootGerbe L₀).p.obj w) ∧
        IsReduced ((squareRootGerbe L₀).p.obj w))

include hF hW

/-- Pullback of crystals to pairs of roots is full and faithful. -/
theorem full_faithful_exteriorRoots :
    (pullbackColourMap hm (deRhamMap (exteriorRoots φ))).Full ∧
      (pullbackColourMap hm (deRhamMap (exteriorRoots φ))).Faithful := by
  have : (sheafPullback (deRhamMap (exteriorRoots φ))).Full :=
    ⟨fun f => (bijective_map_exteriorRoots φ hF hW _ _).2 f⟩
  have : (sheafPullback (deRhamMap (exteriorRoots φ))).Faithful :=
    ⟨fun e => (bijective_map_exteriorRoots φ hF hW _ _).1 e⟩
  exact ⟨full_colourPullback _, faithful_colourPullback _⟩

/-- **Exterior products of half-twisted crystals** are half-twisted crystals for the product of the
lines. -/
theorem essImage_exteriorRoots {A : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hA : A ∈ (halfTwisted L).obj (op ⦋0⦌))
    {B : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    (hB : B ∈ (halfTwisted M).obj (op ⦋0⦌)) :
    (onRootPairs hm (exteriorRoots φ)).essImage
      ((pullbackColourMap hm (deRhamMap (prodSnd (squareRootGerbe L) (squareRootGerbe M)))).obj
        ((sheafToColours hm _).obj (hoObj B)) ⊗
      (pullbackColourMap hm (deRhamMap (prodFst (squareRootGerbe L) (squareRootGerbe M)))).obj
        ((sheafToColours hm _).obj (hoObj A))) := by
  let G := squareRootGerbe L
  let G' := squareRootGerbe M
  let G₀ := squareRootGerbe L₀
  let P := G.prod G'
  let p₁ : P.deRham ⟶ G.deRham := deRhamMap (prodFst G G')
  let p₂ : P.deRham ⟶ G'.deRham := deRhamMap (prodSnd G G')
  let E : P.deRham ⟶ G₀.deRham := deRhamMap (exteriorRoots φ)
  have := quasicategory_qcoh P.deRham
  have := (full_faithful_exteriorRoots hm φ hF hW).2
  obtain ⟨N, hN⟩ := exists_sheafClass_eq
    (pullbackClass p₁ (sheafClass A) * pullbackClass p₂ (sheafClass B))
  obtain ⟨C, ⟨e⟩⟩ := exists_iso_exteriorRoots φ hF hW (hoCentre_prodCentre_app_eq_id hA hB hN)
  obtain ⟨C, rfl⟩ : ∃ x : (QCoh G₀.deRham : SSet.{u + 1}) _⦋0⦌, hoObj x = C := ⟨C.as.as, rfl⟩
  let c (X : Prestack k) (x : (QCoh X : SSet.{u + 1}) _⦋0⦌) : ColoursQCoh hm X :=
    (sheafToColours hm X).obj (hoObj x)
  let T := (pullbackColourMap hm p₂).obj (c _ B) ⊗ (pullbackColourMap hm p₁).obj (c _ A)
  have i₁ : Nonempty (T ≅ c _ N) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      (Eq.trans ?_ (hN.trans (mul_comm _ _)).symm)
    refine (Skeleton.toSkeleton_tensorObj _ _).trans ?_
    rw [toSkeleton_pullbackColourMap hm, toSkeleton_pullbackColourMap hm]
  obtain ⟨i₁⟩ := i₁
  let i₂ : (pullbackColourMap hm E).obj (c _ C) ≅ c _ N :=
    ((toColoursPull hm E).app (hoObj C)).symm ≪≫ (sheafToColours hm P.deRham).mapIso e
  let i : (pullbackColourMap hm E).obj (c _ C) ≅ T := i₂ ≪≫ i₁.symm
  have hC : C ∈ (halfTwisted L₀).obj (op ⦋0⦌) := by
    let β : P.baseCenter := prodCentre (gerbeCentre L) 1
    have hβ : β * β = 1 := prodCentre_mul_self (gerbeCentre_mul_self L) (mul_one 1)
    refine (vertex_mem_fullSubcomplex_iff _).2 ((centralSign_eq_neg_iff hm (gerbeCentre L₀)
      (gerbeCentre_mul_self L₀) C).1 ((pullbackColourMap hm E).map_injective ?_))
    have := additive_pullbackColours hm p₁
    have := additive_pullbackColours hm E
    have h₁ : centralSign hm P β hβ ((pullbackColourMap hm p₁).obj (c _ A)) = -𝟙 _ := by
      refine (map_centralSign hm β hβ (prodFst G G') (gerbeCentre L) (gerbeCentre_mul_self L)
        (fun _ => rfl) _).symm.trans ?_
      rw [(centralSign_eq_neg_iff hm (gerbeCentre L) (gerbeCentre_mul_self L) A).2
        ((vertex_mem_fullSubcomplex_iff _).1 hA)]
      exact ((pullbackColourMap hm p₁).map_neg).trans
        (congrArg _ ((pullbackColourMap hm p₁).map_id _))
    have h₂ : centralSign hm P β hβ ((pullbackColourMap hm p₂).obj (c _ B)) = 𝟙 _ :=
      centralSign_eq_id hm β hβ (prodSnd G G') (fun _ => rfl) _
    have hT : centralSign hm P β hβ T = -𝟙 _ := by
      refine (centralSign_tensor hm P β hβ _ _).trans ?_
      rw [h₁, h₂, id_tensorHom]
      exact ((MonoidalCategory.tensorLeft _).map_neg).trans
        (congrArg _ ((MonoidalCategory.tensorLeft _).map_id _))
    refine (map_centralSign hm β hβ (exteriorRoots φ) (gerbeCentre L₀) (gerbeCentre_mul_self L₀)
      (exteriorRoots_map_negFst φ) _).trans ?_
    rw [← cancel_mono i.hom, ← centralSign_naturality, hT, Functor.map_neg,
      CategoryTheory.Functor.map_id, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Category.id_comp]
  let C' : (halfTwisted L₀ : SSet.{u + 1}) _⦋0⦌ := ⟨C, hC⟩
  exact ⟨hoObj C', ⟨i⟩⟩

/-- **Exterior products of roots** are products of roots. -/
theorem isRootProduct_exteriorRoots : IsRootProduct hm (exteriorRoots φ) where
  full := (full_faithful_exteriorRoots hm φ hF hW).1
  faithful := (full_faithful_exteriorRoots hm φ hF hW).2
  map_negFst := exteriorRoots_map_negFst φ
  map_negSnd := exteriorRoots_map_negSnd φ
  essImage := essImage_exteriorRoots hm φ hF hW

end SatakeTheory.MainEquivalence

end
