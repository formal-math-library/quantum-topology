import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.EquivalencePush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.TensorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainGerbe
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionTransformation

/-!
# Values of colours at moving points as direct images

A colour acts at one of several points of the curve on crystals on bundles with a root and a tuple
of points.  The value is the direct image, from the chains by which it acts, of the product of its
crystal and the given one.  At a bundle with a tuple of points over an algebra it is a direct image
from the modifications of the bundle at this point.

## Main definitions

* `SatakeTheory.HeckeSlices.actionCrystal`: the crystal of a colour on the chains by which it acts.
* `SatakeTheory.HeckeSlices.IsColourImage`: the values of a colour.
* `SatakeTheory.HeckeSlices.actionChains`: the chains with a given last bundle and tuple of points.
* `SatakeTheory.HeckeSlices.actionSlice`: their modifications.

## Main results

* `SatakeTheory.HeckeSlices.isColourImage_of_isAction`: actions give values.
* `SatakeTheory.HeckeSlices.IsColourImage.exists_isPushed`: the value at a bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory CartesianMonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.Transforms SatakeTheory.Transforms.Crystals
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec pointFunctor elementsProj)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh sheafClass sheafPullback pullbackClass)
open LanglandsStatement.HeckeActionOperad (heckeObject)

noncomputable section

namespace SatakeTheory.HeckeSlices

/-- **The product of a universal arrow** is fixed by the centre. -/
theorem hoCentre_app_eq_id_of_hasProductArrow {k : Type u} [Field k] [CharZero k]
    {W Y V : ClassicalPrestack k} [Quasicategory (QCoh W.deRham : SSet.{u + 1})] {z : W.baseCenter}
    {S T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {r : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {K : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} {M N : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {F : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌} (h : HasProductArrow z S T K M N)
    (hF : pullbackClass (deRhamMap S) (sheafClass M) =
      sheafClass ((Prestack.underlyingPullback (deRhamMap r)).app _ F)) :
    (W.hoCentre z).app ((toStable _).obj ((ofStable _).obj (hoObj K) ⊗
      (pull r).obj ((ofStable _).obj (hoObj F)))) = 𝟙 _ := by
  obtain ⟨P, -, -, hP, h⟩ := h
  obtain ⟨i⟩ := Prestack.sheafClass_eq_mul_iff.1 (h.trans (congrArg (sheafClass _ * ·) hF))
  let j : (ofStable _).obj (hoObj P) ≅ (ofStable _).obj (hoObj K) ⊗
      (pull r).obj ((ofStable _).obj (hoObj F)) :=
    i ≪≫ whiskerLeftIso _ ((pullIso r).symm.app (hoObj F))
  exact CatCenter.app_eq_id_of_iso _ (M := hoObj P)
    ((ofStable _).asEquivalence.unitIso.app (hoObj P) ≪≫ (toStable _).mapIso j) hP

/-- One colour acts at one label. -/
theorem isStep_label {t : ℕ} (ψ : Fin (0 + 1) → Fin t) :
    IsStep (ρ := mapOperation (colourAction.{u + 1} 0 ψ)) fun _ : PUnit.{u + 1} => ψ 0 where
  exists_actingInputs := by
    obtain ⟨a, ha, h⟩ := (isStep_colourAction.{u} ψ).exists_actingInputs
    refine ⟨a, ha, fun i => (h i).trans ⟨fun ⟨j, hj⟩ => ⟨⟨⟩, ?_⟩, fun ⟨_, hi⟩ => ⟨⟨0⟩, hi⟩⟩⟩
    rw [← hj]
    exact congrArg ψ (Subsingleton.elim (α := Fin 1) _ _)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {t : ℕ} (ψ : Fin (0 + 1) → Fin t)

section Chains

variable (e : (squareRootGerbe L).obj)
  (x : ULift.{u} (Fin t) → (specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X))

/-- The bundle with its root and a tuple of points of the curve. -/
abbrev actionTuple : (rootedTuples L t).obj :=
  tupleAt (ρ := mapOperation (colourAction.{u + 1} 0 ψ)) e x

/-- The chains by which a colour acts with a given last bundle and tuple of points. -/
abbrev actionChains : ClassicalPrestack k :=
  sliceTotal (lastTuple L ψ) (actionTuple ψ e x)

/-- They are chains. -/
abbrev actionChainsι : (actionChains ψ e x).toBasedCategory ⥤ᵇ (actionFibre L ψ).toBasedCategory :=
  elementsProj _ _

/-- Their modifications. -/
abbrev actionSlice : (actionChains ψ e x).toBasedCategory ⥤ᵇ
    (Hecke.targetSlice (bundleAt e) (oneTuple (x ⟨ψ 0⟩))).toBasedCategory :=
  chainSlice (ρ := mapOperation (colourAction.{u + 1} 0 ψ)) e x (isStep_label ψ)

/-- The modifications of the bundle with a root at the bundle before. -/
abbrev sliceRoots (x : specOver (bundleAt e).algebra ⟶ X) : ClassicalPrestack k :=
  squareRootGerbe (L.pullback (sliceSource (bundleAt e) x))

/-- The chains with a given last bundle are the modifications with a root. -/
abbrev actionRoots :
    (actionChains ψ e x).toBasedCategory ⥤ᵇ (sliceRoots e (x ⟨ψ 0⟩)).toBasedCategory :=
  chainGerbe e (isStep_label ψ) x

/-- The parameters of a chain with a given last bundle are those of its modification. -/
theorem slicePoint_lastTuple : slicePoint (lastTuple L ψ) (actionTuple ψ e x) =
    (actionRoots ψ e x).comp ((squareRootGerbeProj _).comp (sliceBase (bundleAt e) (x ⟨ψ 0⟩))) :=
  ClassicalPrestack.ext_of_valueAt fun _ => congrArg (((Scheme.schemePoints (.of k)).obj
    (testScheme (bundleAt e).algebra)).map (𝟙 _)) (Category.comp_id _)

/-- The change of the sign of the root at the first bundle of a chain with a given last bundle. -/
def actionCentre : (actionChains ψ e x).baseCenter :=
  elementsCentre (startCentre L _) _ fun y t => by
    obtain ⟨φ, hφ, -⟩ := exists_startCentre_chainGerbe e (isStep_label ψ) x ⟨y, t⟩
    exact hφ ▸ φ.2

/-- It is the change of the sign of the root of a modification. -/
theorem actionRoots_map_actionCentre (z : (actionChains ψ e x).obj) :
    (actionRoots ψ e x).map ((actionCentre ψ e x).1.app z) =
      (gerbeCentre _).1.app ((actionRoots ψ e x).obj z) := by
  obtain ⟨φ, hφ, h⟩ := exists_startCentre_chainGerbe e (isStep_label ψ) x z
  exact (congrArg (actionRoots ψ e x).map (CategoryOfElements.ext _ _ _ hφ.symm)).trans h

variable [CharZero k] [∀ W : ClassicalPrestack k, Quasicategory (QCoh W.deRham : SSet.{u + 1})]

variable {ψ} in
/-- A crystal on the modifications with a root is fixed by the change of its sign if it comes from
one on the chains that is. -/
theorem gerbeCentre_app_eq_id {K : Crystals (actionFibre L ψ)}
    (hK : ((actionFibre L ψ).hoCentre (startCentre L _)).app ((toStable _).obj K) = 𝟙 _)
    {M : Crystals (sliceRoots e (x ⟨ψ 0⟩))}
    (i : (pull (actionRoots ψ e x)).obj M ≅ (pull (actionChainsι ψ e x)).obj K) :
    ((sliceRoots e (x ⟨ψ 0⟩)).hoCentre (gerbeCentre _)).app ((toStable _).obj M) = 𝟙 _ := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have hq : IsPointEquivalence (actionRoots ψ e x) := isPointEquivalence_chainGerbe _ _ _
  have : (sheafPullback (deRhamMap (actionRoots ψ e x))).IsEquivalence :=
    hq.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have h₁ := (hoCentre_app_pull_iff (F := actionChainsι ψ e x) (β := actionCentre ψ e x)
    (γ := startCentre L _) (fun _ => rfl) K).2
      ((congrArg (sheafPullback (deRhamMap (actionChainsι ψ e x))).map hK).trans
        (CategoryTheory.Functor.map_id _ _))
  have h₂ := ((actionChains ψ e x).hoCentre (actionCentre ψ e x)).app_eq_id_of_iso
    ((toStable _).mapIso i.symm) h₁
  exact (sheafPullback (deRhamMap (actionRoots ψ e x))).map_injective
    (((hoCentre_app_pull_iff (actionRoots_map_actionCentre ψ e x) M).1 h₂).trans
      (CategoryTheory.Functor.map_id _ _).symm)

end Chains

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- The crystal of a colour on the chains by which it acts. -/
abbrev actionCrystal : Transforms.Crystals (actionFibre L ψ) :=
  (Crystals.ofStable _).obj (hoObj (chainSheaf hG hv₀))

variable {A : Type u} [CommRing A] [Algebra k A] {W W' : Transforms.Crystals (rootedTuples L t)}
  (α : A →ₐ[k] End W) (β : A →ₐ[k] End W')

/-- **The value of a colour at a label** on a crystal on the bundles with a root and a tuple of
points is the direct image, from the chains by which the colour acts, of its product with the
crystal of the colour.  On this product the sign of the root at the first bundle does nothing. -/
structure IsColourImage : Prop where
  isPushed : IsPushed (lastTuple L ψ)
    (tensorAction (actionCrystal ψ hG hv₀) (mapAction (pull (firstTuple L ψ)) α)) β
  startCentre_app : ((actionFibre L ψ).hoCentre (startCentre L _)).app
    ((toStable _).obj (actionCrystal ψ hG hv₀ ⊗ (pull (firstTuple L ψ)).obj W)) = 𝟙 _

variable {ψ} {hG} {hv₀} {α} {β} (hH : HopfAlgebra.IsReductive k H)

include hH

/-- **Actions of colours give their values.** -/
theorem isColourImage_of_isAction
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {K : SSet.{u + 1}} (hK : IsStableCategory K)
    {M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin t))) : SSet.{u + 1})}
    (h : IsAction χ hχ ψ (SSet.const c₀ : K ⟶ _) (M ≫ crystalsToFibre hG t)
      (N ≫ crystalsToFibre hG t)) {F : StableHomotopy hK}
    (α : A →ₐ[k] End ((StableHomotopy.map hK (isStableCategory_qcoh (rootedTuples L t).deRham)
      (M ≫ (halfTwistedProd L _).ι)).obj F))
    (β : A →ₐ[k] End ((StableHomotopy.map hK (isStableCategory_qcoh (rootedTuples L t).deRham)
      (N ≫ (halfTwistedProd L _).ι)).obj F))
    (hαβ : ∀ a, ∃ f : F ⟶ F, (StableHomotopy.map hK (isStableCategory_qcoh _)
        (M ≫ (halfTwistedProd L _).ι)).map f = α a ∧
      (StableHomotopy.map hK (isStableCategory_qcoh _) (N ≫ (halfTwistedProd L _).ι)).map f = β a) :
    IsColourImage ψ hG hv₀ (mapAction (ofStable _) α) (mapAction (ofStable _) β) := by
  have (W : ClassicalPrestack k) := Prestack.quasicategory_qcoh W.deRham
  constructor
  · obtain ⟨P, η, η₀, η₁, ⟨x, pr, t, hP⟩, hη⟩ := exists_actionTransformation hG hv₀ hH hc₀ h
    exact Crystals.isPushed_of_isUniversalArrow hK hP (isStableCategory_halfTwistedProd L _) η₀ η₁
      hη α β fun a => (hαβ a).imp fun f hf => ⟨hf.1, ((Functor.congr_hom (StableHomotopy.map_comp
        (hD := isStableCategory_halfTwistedProd L _) N (halfTwistedProd L _).ι) f).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm.trans hf.2⟩
  · obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective F
    have e (V : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin t))) : SSet.{u + 1})) :
        (SSet.const F : Δ[0] ⟶ _) ≫ V ≫ crystalsToFibre hG t =
          SSet.const (V.app _ F) ≫ crystalsToFibre hG t :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ crystalsToFibre hG t) (SSet.const_comp _ _))
    have h' : IsAction χ hχ ψ (SSet.const c₀ : Δ[0] ⟶ _)
        (SSet.const (M.app _ F) ≫ crystalsToFibre hG t)
        (SSet.const (N.app _ F) ≫ crystalsToFibre hG t) :=
      (congr (congrArg₂ (IsAction χ hχ ψ) (SSet.comp_const _ _) (e M)) (e N)).mp
        (h.precomp (SSet.const F : Δ[0] ⟶ _))
    exact hoCentre_app_eq_id_of_hasProductArrow (hasProductArrow_of_isAction hG hv₀
      (leftFibrations_chains (X := X) hH).1
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) hc₀ h')
      (Prestack.pullbackClass_sheafClass _ _)

/-- **Direct images from the chains by which a colour acts** at a bundle with a tuple of points are
direct images from the modifications of the bundle at the point of the colour. -/
theorem exists_isPushed_actionSlice {V : ClassicalPrestack k}
    {r : (actionFibre L ψ).toBasedCategory ⥤ᵇ V.toBasedCategory} {K : Crystals (actionFibre L ψ)}
    {U : Crystals V} {α : A →ₐ[k] End U}
    (h : IsPushed (lastTuple L ψ) (tensorAction K (mapAction (pull r) α)) β)
    (hK : ((actionFibre L ψ).hoCentre (startCentre L _)).app
      ((toStable _).obj (K ⊗ (pull r).obj U)) = 𝟙 _)
    {e : (squareRootGerbe L).obj} (he : Algebra.FiniteType k (bundleAt e).algebra)
    (he' : IsReduced (bundleAt e).algebra)
    (x : ULift.{u} (Fin t) → (specOver (bundleAt e).algebra ⟶ X)) :
    ∃ (P : Crystals (Hecke.targetSlice (bundleAt e) (oneTuple (x ⟨ψ 0⟩)))) (π : A →ₐ[k] End P),
      IsPushed (Y := schemePoints (pointSpec (actionTuple ψ e x)))
        (sliceBase (bundleAt e) (x ⟨ψ 0⟩)) π
          (mapAction (pull (pointFunctor _ (𝟙 (pointSpec (actionTuple ψ e x))))) β) ∧
      ∃ i : (pull (actionSlice ψ e x)).obj P ≅
          (pull (actionChainsι ψ e x)).obj K ⊗ (pull ((actionChainsι ψ e x).comp r)).obj U,
        ∀ a, mapAction (pull (actionSlice ψ e x)) π a ≫ i.hom =
          i.hom ≫ tensorAction _ (mapAction (pull ((actionChainsι ψ e x).comp r)) α) a := by
  have (W : ClassicalPrestack k) := Prestack.quasicategory_qcoh W.deRham
  have hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap (lastTuple L ψ)) :=
    isUniversallyLeftAdjointable_endTuple hH
  have h₁ := h.slice hT (actionTuple ψ e x)
  rw [slicePoint_lastTuple] at h₁
  obtain ⟨M, μ, h₂, i, hi⟩ := IsPushed.exists_of_isPointEquivalence (q := actionRoots ψ e x)
    (g := (squareRootGerbeProj _).comp (sliceBase (bundleAt e) (x ⟨ψ 0⟩)))
    (isPointEquivalence_chainGerbe e (isStep_label ψ) x) h₁
  obtain ⟨P, π, h₃, j, hj⟩ := IsPushed.exists_of_squareRootGerbe
    (L.pullback (sliceSource (bundleAt e) (x ⟨ψ 0⟩)))
    (Hecke.isUniversallyLeftAdjointable_targetSlicePoints_and_descended (b := bundleAt e)
      (x := oneTuple (x ⟨ψ 0⟩)) hH he he').2 (gerbeCentre_app_eq_id e x hK i) h₂
  exact ⟨P, π, h₃, exists_iso_pull_comp (q := actionRoots ψ e x) (p := squareRootGerbeProj _)
    (t := actionChainsι ψ e x) (r := r) (K := K) (ν := α) j hj i hi⟩

/-- **The value of a colour at a bundle with a tuple of points** is a direct image from the
modifications of the bundle at the point of the colour. -/
theorem IsColourImage.exists_isPushed (h : IsColourImage ψ hG hv₀ α β)
    {e : (squareRootGerbe L).obj} (he : Algebra.FiniteType k (bundleAt e).algebra)
    (he' : IsReduced (bundleAt e).algebra)
    (x : ULift.{u} (Fin t) → (specOver (bundleAt e).algebra ⟶ X)) :
    ∃ (P : Crystals (Hecke.targetSlice (bundleAt e) (oneTuple (x ⟨ψ 0⟩)))) (π : A →ₐ[k] End P),
      IsPushed (Y := schemePoints (pointSpec (actionTuple ψ e x)))
        (sliceBase (bundleAt e) (x ⟨ψ 0⟩)) π
          (mapAction (pull (pointFunctor _ (𝟙 (pointSpec (actionTuple ψ e x))))) β) ∧
      ∃ i : (pull (actionSlice ψ e x)).obj P ≅
          (pull (actionChainsι ψ e x)).obj (actionCrystal ψ hG hv₀) ⊗
            (pull ((actionChainsι ψ e x).comp (firstTuple L ψ))).obj W,
        ∀ r, mapAction (pull (actionSlice ψ e x)) π r ≫ i.hom =
          i.hom ≫ tensorAction _ (mapAction (pull ((actionChainsι ψ e x).comp (firstTuple L ψ)))
            α) r :=
  exists_isPushed_actionSlice hH h.isPushed h.startCentre_app he he' x

end SatakeTheory.HeckeSlices

end
