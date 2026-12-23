import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TransformUnderlying
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TransformExists

/-!
# The functor on sheaves of an integral transform on a product

The transform from `QCoh(Y)` to `QCoh(D)` with kernel `K` on `Y × D` takes a sheaf to the
pushforward of the product of its pullback with `K`: for the Fourier transform in rank one this
is `M ↦ p_*(q^* M ⊗ P)`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsSpectral.RK1.areNaturallyEquivalent_sheaf_transform`: on a product.
* `LanglandsSpectral.RK1.exists_sheaf_fourierTransform`: for a Fourier transform.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

/-- A functor that is equivalent to a composite, continued along two squares. -/
theorem areNaturallyEquivalent_of_squares {A M B B₁ C C₁ E E₁ : SSet.{u}} [Quasicategory C]
    [Quasicategory C₁] {F : A ⟶ M} {σ : M ⟶ C} {a : C ⟶ C₁} {s : A ⟶ B} {b : B ⟶ E} {c : E ⟶ E}
    {G' : E ⟶ C} {e : E ⟶ E₁} {G : E₁ ⟶ C₁} {L : E₁ ⟶ E₁} {e' : B ⟶ B₁} {p : B₁ ⟶ E₁}
    (hu : AreNaturallyEquivalent (F ≫ σ) (s ≫ b ≫ c ≫ G'))
    (hG : AreNaturallyEquivalent (G' ≫ a) (e ≫ G)) (hc : c ≫ e = e ≫ L) (hb : b ≫ e = e' ≫ p) :
    AreNaturallyEquivalent (F ≫ σ ≫ a) ((s ≫ e') ≫ p ≫ L ≫ G) := by
  have h₁ := hu.comp_right a
  have h₂ := hG.comp_left (s ≫ b ≫ c)
  simp only [Category.assoc] at h₁ h₂ ⊢
  refine h₁.trans (h₂.trans ?_)
  rw [reassoc_of% hc, reassoc_of% hb]
  exact areNaturallyEquivalent_refl _

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Y D : Prestack k}

include hq in
/-- **The functor on sheaves of a transform on a product**: pullback, product with the kernel and
pushforward. -/
theorem areNaturallyEquivalent_sheaf_transform
    {hD₀ : Quasicategory (QCoh D : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1}))
    {hE₀ : Quasicategory (QCoh (Prestack.prod Y D) : SSet.{u + 1})}
    (hE : InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod Y D) : SSet.{u + 1}))
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Y D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq (Prestack.prod Y D))
        (isSymMonFunctor_pullback hq (prod.snd Y D))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {T : (underlying (qcohMonoidal hq (Prestack.prod Y D)).proj : SSet.{u + 1}) ⊗
      underlying (qcohMonoidal hq (Prestack.prod Y D)).proj ⟶
        underlying (qcohMonoidal hq (Prestack.prod Y D)).proj}
    (hT : (qcohMonoidal hq (Prestack.prod Y D)).IsTensorProduct T)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcohProj (Prestack.prod Y D))) : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
        (tensoredQCohAlgebra D)}
    (hΦ : IsIntegralTransform.{u} (associativeMonoidal (pointMonoidal k))
        (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) (monoidalPullback (toPoint D))
      (monoidalPullback (prod.fst Y D)) (monoidalPullback (prod.snd Y D))
      (monoidalPullback_proj (prod.snd Y D)) Φ)
    (K : (deltaUnderlying 1 (associativeMonoidal (qcohProj (Prestack.prod Y D))) : SSet.{u + 1})
      _⦋0⦌)
    {F : tensoredQCoh Y ⟶ tensoredQCoh D}
    (hF : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
        (tensoredQCohAlgebra D) F)
    (hK : F = (homVertexEquiv _ _).symm (Φ.app _ K).1) :
    AreNaturallyEquivalent (hF.underlying ≫ sheafFunctor D)
      (sheafFunctor Y ≫ underlyingPullback (prod.fst Y D) ≫
        (lift (𝟙 _) (SSet.const ((associativeUnderlying _).app _ K)) ≫ T) ≫ G.hom) := by
  subst hK
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq D
  have := isSymmetricMonoidal_qcohProj hq (Prestack.prod Y D)
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj Y)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj D)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal
    (qcohProj (Prestack.prod Y D))).isCoCartesianFibration.1
  have hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj D)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hT₀ : Quasicategory
      (deltaUnderlying 1 (associativeMonoidal (qcohProj (Prestack.prod Y D))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying (qcohProj D)
  have := isIso_associativeUnderlying (qcohProj (Prestack.prod Y D))
  have := isIso_associativeUnderlying (qcohMonoidal hq (Prestack.prod Y D)).proj
  let ΦC : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ underlyingQCat (qcohMonoidal hq D) :=
    ObjectProperty.homMk (associativeUnderlying (qcohProj D))
  let ΦT : (⟨_, hT₀⟩ : SSet.QCat.{u + 1}) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.prod Y D)) :=
    ObjectProperty.homMk (associativeUnderlying (qcohProj (Prestack.prod Y D)))
  have hΦC : InfinityCat.IsEquivalence ΦC.hom :=
    isEquivalence_of_isIso (associativeUnderlying (qcohProj D))
  have hΦT : InfinityCat.IsEquivalence ΦT.hom :=
    isEquivalence_of_isIso (associativeUnderlying (qcohProj (Prestack.prod Y D)))
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
      (InfinityCat.fibreMap (monoidalPullback (prod.snd Y D)) (monoidalPullback_proj (prod.snd Y D))
        (NDelta.corolla 1)) : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hT₀⟩) adj hΦC hΦT
    (fibreMap_monoidalPullback_associativeUnderlying (prod.snd Y D) ▸
      areNaturallyEquivalent_refl _)
  have hG'c : SSet.PreservesSmallColimits.{u} G'.hom :=
    preservesSmallColimits_of_comp_isEquivalence hΦC
      (preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hD.hasColimitsOfShape hK)
        (fun K hK _ _ hc => (hΦT.preservesSmallColimits K hK _ _ hc).comp
          fun _ hc' => hG K hK _ _ hc') hG'.symm)
  have hTc := preservesColimitsInEachVariable_qcoh_of_field hq (Prestack.prod Y D) hT
  have hT' : Quasicategory (underlying (qcohMonoidal hq (Prestack.prod Y D)).proj : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq (Prestack.prod Y D))).property
  let aE := associativeUnderlying (qcohMonoidal hq (Prestack.prod Y D)).proj
  let P : (deltaUnderlying 1 (associativeMonoidal (qcohMonoidal hq (Prestack.prod Y D)).proj) :
      SSet.{u + 1}) ⊗ (deltaUnderlying 1
        (associativeMonoidal (qcohMonoidal hq (Prestack.prod Y D)).proj) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcohMonoidal hq (Prestack.prod Y D)).proj) :
        SSet.{u + 1}) := (aE ⊗ₘ aE) ≫ T ≫ inv aE
  have hPK : ∀ K', lift (𝟙 _) (SSet.const K') ≫ P =
      (aE ≫ lift (𝟙 _) (SSet.const (aE.app _ K')) ≫ T) ≫ inv aE := fun K' => by
    simp only [P, lift_map_assoc, Category.id_comp, const_comp, comp_lift_assoc, Category.comp_id,
      comp_const, Category.assoc]
  have hpb : ∀ {U V : Prestack k} (h : U ⟶ V),
      SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (monoidalPullback h)
        (monoidalPullback_proj h)
        (NDelta.corolla.{u + 1} 1)) := fun h =>
    preservesSmallColimits_fibreMap_monoidalPullback hq h
      (preservesSmallColimits_underlyingPullback_field h)
  have hu := areNaturallyEquivalent_underlying_transform (A := qcohMonoidal hq (Prestack.point k))
    (C := qcohMonoidal hq D) (E := qcohMonoidal hq (Prestack.prod Y D))
    isCompactlyGenerated_qcoh_point
    (fun x hx => isDualisable_qcoh_point hx)
    (isPresentablySymmetricMonoidal_qcoh_of_isPresentable hq hD)
    (isPresentablySymmetricMonoidal_qcoh_of_isPresentable hq hE)
    (isDeltaMonoidal_associativeMonoidal (qcohProj Y)) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _)
    (by rw [← monoidalPullback_comp, ← monoidalPullback_comp, comp_toPoint, comp_toPoint])
    (hpb _) (hpb _) adj' hG'c (P := P) hT.isMonoidalProduct (fun K' => by
      rw [hPK]
      exact PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso aE).preservesSmallColimits (hTc.1 _))
        (isEquivalence_of_isIso (inv aE)).preservesSmallColimits) hΦ K hF
  have hS : ∀ (W : Prestack k) (h : monoidalPullback (toPoint W) ≫
      associativeMonoidal (qcohProj W) = associativeMonoidal (pointMonoidal k)),
      sheafFunctor W = leftModuleOfFunctor.fibreSource h 0 ≫ associativeUnderlying (qcohProj W) :=
    fun W h => (cancel_mono (QCoh W).ι).1 rfl
  rw [hS D (isMonoidalFunctor_monoidalPullback hq _).1,
    hS Y (isMonoidalFunctor_monoidalPullback hq _).1]
  refine areNaturallyEquivalent_of_squares hu hG' (L := lift (𝟙 _) (SSet.const (aE.app _ K)) ≫ T) ?_
    (fibreMap_monoidalPullback_associativeUnderlying (prod.fst Y D))
  rw [hPK, Category.assoc]
  exact congrArg (_ ≫ ·) (IsIso.inv_hom_id aE)

open ClassicalLanglands _root_.LanglandsStatement in
include hq in
/-- **A Fourier transform on sheaves is `M ↦ p_*(q^* M ⊗ P)`** for a Poincaré bundle `P`. -/
theorem exists_sheaf_fourierTransform
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {Z : Prestack k}
    (hLS : IsPerfectArtinStack (LanglandsStatement.localSystems X Z))
    {hD₀ : Quasicategory (QCoh (picardPrestack X).deRham : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh (picardPrestack X).deRham : SSet.{u + 1}))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : tensoredQCoh (LanglandsStatement.localSystems X Z) ⟶
       tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F)
    (h : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra
      (LanglandsStatement.localSystems X Z))
      (tensoredQCohAlgebra (picardPrestack X).deRham) F)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod (LanglandsStatement.localSystems X Z)
       (picardPrestack X).deRham)) ⟶
      underlyingQCat (qcohMonoidal hq (picardPrestack X).deRham)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq (picardPrestack X).deRham)
        (D := qcohMonoidal hq (Prestack.prod (LanglandsStatement.localSystems X Z)
          (picardPrestack X).deRham))
        (isSymMonFunctor_pullback hq (prod.snd (LanglandsStatement.localSystems X Z)
          (picardPrestack X).deRham))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {T : (underlying (qcohMonoidal hq
          (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham)).proj :
          SSet.{u + 1}) ⊗
      underlying (qcohMonoidal hq (Prestack.prod (LanglandsStatement.localSystems X Z)
        (picardPrestack X).deRham)).proj ⟶
        underlying (qcohMonoidal hq (Prestack.prod (LanglandsStatement.localSystems X Z)
          (picardPrestack X).deRham)).proj}
    (hT : (qcohMonoidal hq
      (Prestack.prod (LanglandsStatement.localSystems X Z)
        (picardPrestack X).deRham)).IsTensorProduct T) :
    ∃ P, HasPoincareLaws L a m P ∧
      AreNaturallyEquivalent (h.underlying ≫ sheafFunctor (picardPrestack X).deRham)
        (sheafFunctor (LanglandsStatement.localSystems X Z) ≫
          underlyingPullback (prod.fst (LanglandsStatement.localSystems X Z)
            (picardPrestack X).deRham) ≫
            (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) := by
  obtain ⟨Φ, K, hΦ, hP, hK⟩ := hF
  obtain ⟨_, hE⟩ := exists_isPresentable_qcoh_prod hLS hD
  exact ⟨_, hP, areNaturallyEquivalent_sheaf_transform hq hD hE adj hG hT hΦ K h hK⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1
