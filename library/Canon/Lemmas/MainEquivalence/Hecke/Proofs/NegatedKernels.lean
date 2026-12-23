import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Signs on the kernels of colours

The D-module of a half-twisted colour on the chains over its action is inverse image from the discs
of the chains, where the sign of the root negates it. The disc of a chain takes the sign of the
first root to the sign of its root, so the sign of the first root negates the kernel.

## Main results

* `SatakeTheory.MainEquivalence.negatedCrystals_labelsDiscSheaf`: the sheaf of a colour on discs.
* `SatakeTheory.MainEquivalence.labelsDiscChain_map_colourSign`,
  `SatakeTheory.MainEquivalence.labelsChainColour_map_startCentre`: signs of roots and discs.
* `SatakeTheory.MainEquivalence.negatedCrystals_chainSheaves`: the kernels of colours are negated.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open SatakeTheory.LocalHecke (colourCentre colourCentre_mul_self localSpaceIso
  mem_automorphismLoops_colourCentre_iff)
open SatakeTheory.ModuleFibre SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveCrystals

/-- Crystals with the class of the pullback of a negated crystal are negated. -/
theorem negatedCrystals_of_sheafClass_eq {k : Type u} [Field k] [CharZero k]
    {A B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter}
    {γ : B.baseCenter} (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    {M : (Prestack.QCoh A.deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (deRhamMap F) (sheafClass N))
    (hN : negatedCrystals (B.hoCentre γ) (hoObj N)) :
    negatedCrystals (A.hoCentre β) (hoObj M) := by
  have := Prestack.quasicategory_qcoh A.deRham
  have := Prestack.quasicategory_qcoh B.deRham
  have h₁ : negatedCrystals (A.hoCentre β) ((hoPullback F).obj (hoObj N)) :=
    negatedCrystals_hoPullback F h hN
  have h₂ : sheafClass ((Prestack.underlyingPullback (deRhamMap F)).app _ N) = sheafClass M :=
    (hM.trans (Prestack.pullbackClass_sheafClass _ _)).symm
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 h₂
  have key {c : CatCenter (HoCrystals A)} {K K' : HoCrystals A} (e : K ≅ K')
      (h : negatedCrystals c K) : negatedCrystals c K' := (negatedCrystals c).prop_of_iso e h
  exact key i h₁

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The sheaf of a half-twisted colour on discs** is negated by the sign of the root. -/
theorem negatedCrystals_labelsDiscSheaf
    (h : IsHalfTwisted (⟨_, v₀, hv₀⟩ : (localHeckeSheaves k H X) _⦋0⦌)) :
    negatedCrystals ((labelsDisc hL n).hoCentre (colourCentre hL
      (Y := FactorisationOperad.single.{u + 1} (heckeColour n)) (r := (0 : Fin 1)) rfl))
        (hoObj (labelsDiscSheaf hL hv₀)) := by
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff _ _ (colourCentre_mul_self hL rfl)
    (labelsDiscSheaf hL hv₀)).2 fun e he => ?_
  have h₁ := (mem_automorphismLoops_colourCentre_iff hL rfl e).1 he
  let ψ := (localSpaceIso hL _).hom ≫ labelsSpacePart k H X n
  have hψ₁ : ψ ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (colourPart.{u} n)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (SSet.comp_const _ _))
  have hψ₂ : ψ ≫ pullback.snd _ _ = (localSpaceIso hL _).hom ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  have key := h (ψ.app _ e) (eq_σ_δ_of_eq_σ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app hψ₁ (op ⦋1⦌)) e).trans (const_app_one_eq_σ _ _)))
      ((congrArg IsNegationLoop (ConcreteCategory.congr_hom
        (NatTrans.congr_app hψ₂ (op ⦋1⦌)) e)).mpr h₁)
  have hψ₃ : ψ ≫ pullback.snd _ _ ≫
      pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k) =
        Prestack.dgPoints.algebra (labelsDisc hL n).deRham :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hψ₂).trans (Category.assoc _ _ _))).trans
      (fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
        (leftFibrations_localPoints hL) _)
  have hs : Prestack.sectionMap _ (labelsDiscSheaf hL hv₀) = ψ ≫ v₀ :=
    (sectionMap_labelsDiscSheaf hL hv₀).trans (Category.assoc _ _ _).symm
  dsimp only [Prestack.IsNegatedBy]
  rw [hs, ← hψ₃]
  exact (congrArg (fun z => Prestack.IsNegationEdge ((pullback.snd _ _ ≫
    pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ z) (v₀.app _ z)
      (v₀.app _ (ψ.app _ e))) (δ_naturality_apply ψ 1 e)).mpr key

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}

omit [CharZero k] in
/-- The sign of a chain over the identity of a colour is the sign of the root of its disc. -/
theorem labelsDiscChain_map_colourSign {c : (labelsFibre hG n s).obj} {φ : c ⟶ c}
    (hφ : φ.1 = colourSign χ hχ 0 c.1) : (labelsDiscChain hL hG n s).map φ =
      (colourCentre hL (Y := FactorisationOperad.single.{u + 1} (heckeColour n)) (r := (0 : Fin 1))
        rfl).1.app ((labelsDiscChain hL hG n s).obj c) := by
  have h : (labelsDiscPoint hG n s).map φ = colourNeg ((labelsDiscPoint hG n s).obj c) 0 := by
    refine (colourChainInclusion χ hχ).map_injective
      ((colourChainInclusion_map_labelsDiscPoint hG φ).trans ?_)
    have key : ∀ {d d' : HeckeChain χ hχ} (h : d' = d),
        eqToHom h ≫ colourSign χ hχ 0 d ≫ eqToHom h.symm = colourSign χ hχ 0 d' := by
      rintro _ d rfl
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [hφ]
    exact key (colourChainInclusion_obj_labelsDiscPoint hG c)
  exact Subtype.ext (congrArg RootedColourChain.Hom.point h)

omit [CharZero k] in
/-- The sign of the first root of a chain becomes the sign of its colour. -/
theorem labelsChainColour_map_startCentre (e : Fin (n + 1) → Fin s)
    (a : (labelsActionFibre L e).obj) :
    ((labelsChainColour hG e).map ((startCentre L _).1.app a)).1 =
      colourSign χ hχ 0 ((labelsChainColour hG e).obj a).1 := by
  let p := HeckeChain.toBase χ hχ
  let b := (chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).obj a
  have h₁ : (chainInclusion hG _).map ((startCentre L _).1.app a) =
      fibreEnd p b (startSign χ hχ b.1) (toBase_map_startSign χ hχ b.1) := rfl
  refine (congrArg (fun m => ((labelsTransport hG e).map m).1) h₁).trans
    (transport_map_fibreEnd (hfac := existsUnique_factor_of_leftFibrations hG)
      (toColourPart.{u} e) b _ _ _ (toBase_map_colourSign χ hχ 0 _) ?_)
  exact (startSign_comp_of_colour χ hχ (toColourPart.{u} e) rfl ⟨_, rfl⟩
    (inferInstanceAs (Subsingleton (Fin 1)))
    (fun a => congrArg Fin.val (Subsingleton.elim (α := Fin 1) a 0)) _ b.2
      (transportObj p (exists_isHomLift_of_leftFibrations hG) _ b).2.symm).symm

include hL in
/-- **The kernel of a colour is negated** by the sign of the first root. -/
theorem negatedCrystals_chainSheaves (e : Fin (n + 1) → Fin s)
    (c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌) :
    negatedCrystals ((labelsActionFibre L e).hoCentre (startCentre L _))
      (hoObj ((chainSheaves hG e).app _ c)) := by
  obtain ⟨v₀, hv₀, h⟩ := exists_labelsSection ((toFullFibre _ _).app _ c)
  have h₁ : IsHalfTwisted (⟨_, v₀, hv₀⟩ : (localHeckeSheaves k H X) _⦋0⦌) := h ▸
    (vertex_mem_fullSubcomplex_iff _).1 ((toFullFibre (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points)).app _ c).1.2
  have h₂ : sheafClass (labelsSheaf hG hv₀ s) =
      pullbackClass (deRhamMap (labelsDiscChain hL hG n s)) (sheafClass (labelsDiscSheaf hL hv₀)) :=
    (congrArg sheafClass (labelsSheaf_eq_pullback hL hG hv₀)).trans
      (Prestack.pullbackClass_sheafClass _ _).symm
  have h₃ : (chainSheaves hG e).app _ c = labelsChainSheaf hG e hv₀ :=
    congrArg ((Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e))).app _)
      (colourSheaves_app_eq hG s hv₀ h)
  rw [h₃]
  exact negatedCrystals_of_sheafClass_eq
    ((labelsChainColour hG e).comp (labelsDiscChain hL hG n s))
    (fun a => labelsDiscChain_map_colourSign hL hG (labelsChainColour_map_startCentre hG e a))
    ((sheafClass_labelsChainSheaf hG e hv₀).trans ((congrArg _ h₂).trans
      (pullbackClass_deRhamMap_comp _ _ _).symm)) (negatedCrystals_labelsDiscSheaf hL hv₀ h₁)

end SatakeTheory.MainEquivalence

end
