import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.ConstantFunctions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClosedPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeRigidity

/-!
# Constant functions of a prestack with an equivalence given by a kernel

Let `A` be discrete, `q` a point of it along which pullback is universally left adjointable, and let
a kernel on `U × A` that is trivial on the slice at `q` have an equivalence as its functor.  Then
pullback from the point to `U` is fully faithful.  This applies to the de Rham prestack of a
separated scheme of finite type and a rational point.

See more: Laumon, *Transformation de Fourier généralisée*, §2, for the functions on the universal
extension.

## Main results

* `LanglandsSpectral.RK1.full_and_faithful_of_kernel`: the general statement.
* `LanglandsSpectral.RK1.full_and_faithful_of_kernel_pointsDeRham`: for a rational point.
* `LanglandsSpectral.RK1.pullbackClass_slice_eq_one`: multiplicative kernels are trivial there.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory AlgebraicGeometry InfinityCat InfinityFoundations DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The map to a fibre product over a discrete prestack from a product on points is an isomorphism
on points. -/
theorem isIso_points_lift_of_isPullback {V X Y W : Prestack k}
    (hV : IsDiscreteLeftFibration V.proj) {f : X ⟶ V} {g : Y ⟶ V} {p : W ⟶ X} {q : W ⟶ Y}
    (h : p ≫ f = q ≫ g)
    (hW : IsPullback (Hom.points p) (Hom.points q) (Hom.points f) (Hom.points g)) :
    IsIso (Hom.points (fibreProduct.lift p q h)) := by
  have hd := fibreProduct.isPullback_of_discrete hV f g
  have hκ : Hom.points (fibreProduct.lift p q h) = (hW.isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst _ _ h)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd _ _ h))
  exact hκ ▸ inferInstance

/-- An arrow that an identity functor carries to a universal arrow is invertible. -/
theorem isIso_of_isUniversalArrowTo_id {C : Type*} [Category* C] {F : C ⥤ C} (hF : F = 𝟭 C)
    {M N N' : C} {η : M ⟶ N} (e : F.obj N = F.obj N')
    (h : F.IsUniversalArrowTo (F.map η ≫ eqToHom e)) : IsIso η := by
  subst hF
  have : IsIso (η ≫ eqToHom e) := isIso_of_coyoneda_map_bijective _ fun W => h W
  exact IsIso.of_isIso_comp_right η (eqToHom e)

omit [Quasicategory (DGAlgebra k)] in
/-- A multiplicative invertible class is trivial on the slice at a point fixed by the operation. -/
theorem pullbackClass_slice_eq_one {U A B : Prestack k} {c : SheafClasses (Prestack.prod U A)}
    (hc : IsUnit c) {m p r : B ⟶ A}
    (hmul : pullbackClass (Prestack.prod.map (𝟙 U) m) c =
      pullbackClass (Prestack.prod.map (𝟙 U) p) c * pullbackClass (Prestack.prod.map (𝟙 U) r) c)
    {s : Prestack.point k ⟶ B} {q : Prestack.point k ⟶ A} (hm : s ≫ m = q) (hp : s ≫ p = q)
    (hr : s ≫ r = q) :
    pullbackClass (Prestack.prod.lift (𝟙 U) (toPoint U ≫ q)) c = 1 := by
  have h := congrArg (pullbackClass (Prestack.prod.lift (𝟙 U) (toPoint U ≫ s))) hmul
  have key : ∀ g : B ⟶ A, s ≫ g = q → Prestack.prod.lift (𝟙 U) (toPoint U ≫ s) ≫
      Prestack.prod.map (𝟙 U) g = Prestack.prod.lift (𝟙 U) (toPoint U ≫ q) := fun g hg => by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.map_snd, ← Category.assoc, Prestack.prod.lift_snd,
        Prestack.prod.lift_snd, Category.assoc, hg]
  rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, key m hm, key p hp, key r hr] at h
  exact (hc.map (pullbackClass _)).mul_eq_left.1 h.symm

include hq in
/-- **Pullback from the point is fully faithful** when a kernel trivial on a slice gives an
equivalence. -/
theorem full_and_faithful_of_kernel {U A : Prestack k} (hA : IsDiscreteLeftFibration A.proj)
    {q : Prestack.point k ⟶ A} (hu : IsUniversallyLeftAdjointable q)
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod U A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod U A))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd U A))) S)
    {T : (QCoh (Prestack.prod U A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod U A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod U A) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod U A)).IsTensorProduct T)
    {K : (QCoh (Prestack.prod U A) : SSet.{u + 1}) _⦋0⦌}
    (hl : InfinityCat.IsEquivalence (X := (QCoh U : SSet.{u + 1}))
      (Y := (QCoh A : SSet.{u + 1})) (underlyingPullback (Prestack.prod.fst U A) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (hK : pullbackClass (Prestack.prod.lift (𝟙 U) (toPoint U ≫ q)) (sheafClass K) = 1) :
    (hoPullback (toPoint U)).Full ∧ (hoPullback (toPoint U)).Faithful := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ U
  have := hQ A
  have := hQ (Prestack.prod U A)
  have := hQ (Prestack.point k)
  have := hq.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let sl : U ⟶ Prestack.prod U A := Prestack.prod.lift (𝟙 U) (toPoint U ≫ q)
  let pr := Prestack.prod.snd U A
  have hsl : toPoint U ≫ q = sl ≫ pr := (Prestack.prod.lift_snd _ _).symm
  -- the two squares on points
  have hpt : ∀ Z : Prestack k, Hom.points (toPoint Z) = Z.proj := fun Z =>
    (Category.comp_id _).symm.trans (Hom.points_proj (toPoint Z))
  have hq₁ : Hom.points q ≫ A.proj = 𝟙 _ := Hom.points_proj q
  have : Mono (Hom.points q) := @mono_of_mono _ _ _ _ _ _ A.proj (hq₁ ▸ inferInstanceAs
    (Mono (𝟙 (Prestack.point k).points)))
  have hsq₀ : IsPullback (Hom.points (𝟙 (Prestack.point k))) (Hom.points (𝟙 (Prestack.point k)))
      (Hom.points q) (Hom.points q) :=
    IsKernelPair.id_of_mono _
  have hsq₁ : IsPullback (Hom.points (toPoint U)) (Hom.points sl) (Hom.points q)
      (Hom.points pr) := by
    refine (IsPullback.of_right ?_ (congrArg Hom.points hsl.symm)
      (RankOne.DerivedPoint.isPullback_points_prod U A)).flip
    have h₁ : Hom.points sl ≫ Hom.points (Prestack.prod.fst U A) = 𝟙 U.points :=
      congrArg Hom.points (Prestack.prod.lift_fst (𝟙 U) (toPoint U ≫ q))
    rw [h₁, hq₁]
    exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (IsIso.id _) (IsIso.id _)
      ⟨(Category.id_comp _).trans ((hpt U).symm.trans (Category.comp_id _).symm)⟩
  -- pullback to the slice
  have he : hoPullback q ⋙ hoPullback (toPoint U) = hoPullback pr ⋙ hoPullback sl := by
    rw [← hoPullback_comp, ← hoPullback_comp, hsl]
  obtain ⟨TU, hTU⟩ := Operators.exists_tensorProduct (qcohMonoidal hq U)
  have hK' : sheafClass ((underlyingPullback sl).app (op ⦋0⦌) K) = 1 := by
    rw [← pullbackClass_sheafClass]
    exact hK
  have h₁ := ((areNaturallyEquivalent_pullback_tensor_const hq sl K hT hTU).symm.comp_left
      (underlyingPullback (Prestack.prod.fst U A))).trans
    (((areNaturallyEquivalent_tensor_of_eq_one hq hK' hTU).comp_left
      (underlyingPullback sl)).comp_left (underlyingPullback (Prestack.prod.fst U A)))
  rw [Category.comp_id, ← underlyingPullback_comp, Prestack.prod.lift_fst,
    underlyingPullback_id] at h₁
  obtain ⟨i⟩ := h₁.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor] at i
  let τ := (hoFunctor.map (lift (𝟙 _) (SSet.const K) ≫ T)).toFunctor
  have hE := isEquivalence_hoFunctor_map hl
  rw [hoFunctor.map_comp, hoFunctor.map_comp, Cat.Hom.comp_toFunctor,
    Cat.Hom.comp_toFunctor] at hE
  have : (hoPullback (Prestack.prod.fst U A) ⋙ τ ⋙
      (hoFunctor.map S.hom).toFunctor).IsEquivalence := hE
  refine @fullyFaithful_of_kernel_equivalence _ _ _ _ _ _ _ _ _ _ _ _ _ (eqToIso he)
    adjS.homotopyCategoryAdjunction (hoPullback (Prestack.prod.fst U A)) τ this i fun b => ?_
  obtain ⟨v, η, hη, hk⟩ := hu.exists_isKeptUniversal (isEquivalence_toAnimated k) b
  refine ⟨v, η, hη, ?_, ?_⟩
  · have := isIso_points_lift_of_isPullback hA rfl hsq₀
    have : (sheafPullback (fibreProduct.lift (𝟙 (Prestack.point k)) (𝟙 _)
        (rfl : 𝟙 _ ≫ q = 𝟙 _ ≫ q))).IsEquivalence :=
      (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ _)).isEquivalence_qcohHo_map
    have h := isUniversalArrowTo_of_isKeptUniversal (p := 𝟙 (Prestack.point k)) (q := 𝟙 _)
      rfl rfl (hk _ q)
    exact isIso_of_isUniversalArrowTo_id (sheafPullback_id (Prestack.point k)) _ h
  · have := isIso_points_lift_of_isPullback hA hsl hsq₁
    have : (sheafPullback (fibreProduct.lift (toPoint U) sl
        (hsl.trans rfl))).IsEquivalence :=
      (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ _)).isEquivalence_qcohHo_map
    have h := isUniversalArrowTo_of_isKeptUniversal (p := toPoint U) (q := sl) hsl rfl (hk _ pr)
    rw [eqToIso.hom]
    exact (congrArg (fun a => (hoPullback sl).IsUniversalArrowTo
        ((hoPullback (toPoint U)).map η ≫ a))
      (eqToHom_app he v)).mpr h

include hq in
/-- **Pullback from the point is fully faithful** when a kernel on the product with a scheme,
trivial on the slice at a rational point, gives an equivalence. -/
theorem full_and_faithful_of_kernel_pointsDeRham
    {J : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (hJ : IsSeparatedFiniteType J)
    (q₀ : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ J)
    {q : Prestack.point k ⟶ pointsDeRham J}
    (hq₀ : ∃ e : Prestack.point k ⟶ pointsDeRham
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))),
      e ≫ pointsDeRhamMap q₀ = q) {U : Prestack k}
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod U (pointsDeRham J))) ⟶
      underlyingQCat (qcohMonoidal hq (pointsDeRham J))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (pointsDeRham J))
      (D := qcohMonoidal hq (Prestack.prod U (pointsDeRham J)))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd U (pointsDeRham J)))) S)
    {T : (QCoh (Prestack.prod U (pointsDeRham J)) : SSet.{u + 1}) ⊗
        (QCoh (Prestack.prod U (pointsDeRham J)) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod U (pointsDeRham J)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod U (pointsDeRham J))).IsTensorProduct T)
    {K : (QCoh (Prestack.prod U (pointsDeRham J)) : SSet.{u + 1}) _⦋0⦌}
    (hl : InfinityCat.IsEquivalence (X := (QCoh U : SSet.{u + 1}))
      (Y := (QCoh (pointsDeRham J) : SSet.{u + 1}))
      (underlyingPullback (Prestack.prod.fst U (pointsDeRham J)) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (hK : pullbackClass (Prestack.prod.lift (𝟙 U) (toPoint U ≫ q)) (sheafClass K) = 1) :
    (hoPullback (toPoint U)).Full ∧ (hoPullback (toPoint U)).Faithful := by
  obtain ⟨e, rfl⟩ := hq₀
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨_, _, _⟩ := id hJ
  let B := Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))
  have : IsIso (pointsDeRham B).proj := isIso_proj_schemeDeRham_final (k := k)
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (Hom.points e ≫ (pointsDeRham B).proj) := (Hom.points_proj e).symm ▸ inferInstance
  have : IsIso (Hom.points e) := IsIso.of_isIso_comp_right _ (pointsDeRham B).proj
  have he : IsPointwiseEquivalence e :=
    isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ (Hom.points e))
  have : IsClosedImmersion q₀.left := by
    have h : q₀.left ≫ J.hom = 𝟙 _ := Over.w q₀
    have : IsClosedImmersion (q₀.left ≫ J.hom) := by rw [h]; infer_instance
    exact IsClosedImmersion.of_comp q₀.left J.hom
  have hu := ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion q₀ hJ
  exact full_and_faithful_of_kernel hq (isDiscreteLeftFibration_functorDeRham _)
    (isUniversallyLeftAdjointable_iff_forall.2 fun A s =>
      (hasKeptUniversalArrows_comp_iff he _ s).2 (isUniversallyLeftAdjointable_iff_forall.1 hu A s))
    adjS hT hl hK

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
