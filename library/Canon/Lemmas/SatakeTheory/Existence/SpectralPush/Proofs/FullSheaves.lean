import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.RepresentationSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColourPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FullPullback

/-!
# Maps between sheaves pulled back to the middle spaces

Over one colour in which all labels stay apart, maps between sheaves pulled back from the local
Hecke space to the middle space are those between the sheaves.

## Main results

* `SatakeTheory.isFullyFaithfulPullback_prodSnd`: the classifying stack of a reductive group.
* `SatakeTheory.fullyFaithful_fromChains`: pullback to the middle spaces.
* `SatakeTheory.isFinalFrom_id_fromChains`: identities of values are final.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat CartesianMonoidalCategory
  AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsStatement LanglandsTheory ClassicalLanglands
open LanglandsTheory.Sections (positionOperation pullbackSections)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Values of fully faithful functors of homotopy categories are universal. -/
theorem isHomUniversal_id {C D : SSet.{u}} (f : C ⟶ D)
    (h : (hoFunctor.map f).toFunctor.Full ∧ (hoFunctor.map f).toFunctor.Faithful) (a : C _⦋0⦌) :
    IsHomUniversal f (Edge.id (f.app _ a)) := fun x => by
  obtain ⟨_, _⟩ := h
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_))
    ((Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map f).toFunctor).map_bijective
      (HomotopyCategory.mk x) (HomotopyCategory.mk a))
  exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- Full faithfulness passes along a commuting square of equivalences. -/
theorem fullyFaithful_of_square {C D C' D' : SSet.{u}} {f : C ⟶ D} {f' : C' ⟶ D'} {a : C ⟶ C'}
    {b : D ⟶ D'} (ha : InfinityCat.IsEquivalence a) (hb : InfinityCat.IsEquivalence b)
    (w : f ≫ b = a ≫ f')
    (h : (hoFunctor.map f).toFunctor.Full ∧ (hoFunctor.map f).toFunctor.Faithful) :
    (hoFunctor.map f').toFunctor.Full ∧ (hoFunctor.map f').toFunctor.Faithful := by
  obtain ⟨_, _⟩ := h
  have := isEquivalence_hoFunctor_map ha
  have := isEquivalence_hoFunctor_map hb
  have e : (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map b).toFunctor =
      (hoFunctor.map a).toFunctor ⋙ (hoFunctor.map f').toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f b)).symm.trans
      ((congrArg (fun g => (hoFunctor.map g).toFunctor) w).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a f')))
  let A := (hoFunctor.map a).toFunctor
  let i : A.inv ⋙ (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map b).toFunctor ≅
      (hoFunctor.map f').toFunctor :=
    Functor.isoWhiskerLeft A.inv (eqToIso e) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight A.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨Functor.Full.of_iso i, Functor.Faithful.of_iso i⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback is fully faithful on homotopy categories of sheaves if it is so on monoidal ones. -/
theorem fullyFaithful_underlyingPullback [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {U V : Prestack k} {φ : U ⟶ V}
    (h : (Prestack.pullbackColourMap hq φ).Full ∧ (Prestack.pullbackColourMap hq φ).Faithful) :
    (hoFunctor.map (Prestack.underlyingPullback φ)).toFunctor.Full ∧
      (hoFunctor.map (Prestack.underlyingPullback φ)).toFunctor.Faithful := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1.1
  have : Quasicategory (moduleFamily k) := SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have := (isStableCategory_qcoh U).quasicategory
  have := (isStableCategory_qcoh V).quasicategory
  let F : hoFunctor.obj (underlyingSSet (qcohMonoidal hq V)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq U)) :=
    (hoFunctor.map (underlyingPullback φ)).toFunctor
  let L₀ := underlyingToColours (qcohMonoidal hq V)
  let L₁ := underlyingToColours (qcohMonoidal hq U)
  have h₀ : L₀.IsEquivalence := isEquivalence_underlyingToColours _
  have h₁ : L₁.IsEquivalence := isEquivalence_underlyingToColours _
  let i : L₀ ⋙ pullbackColourMap hq φ ≅ F ⋙ L₁ :=
    underlyingToColoursIso (C := qcohMonoidal hq V) (D := qcohMonoidal hq U)
      (isSymMonFunctor_pullback hq φ)
  have hF := @Functor.Full.of_iso _ _ _ _ _ _ (@Functor.Full.comp _ _ _ _ _ _ _ _ h₀.full h.1) i
  have hF' := @Functor.Faithful.of_iso _ _ _ _ _ _
    (@Functor.Faithful.comp _ _ _ _ _ _ _ _ h₀.faithful h.2) i
  exact ⟨@Functor.Full.of_comp_faithful _ _ _ _ _ _ F L₁ hF h₁.faithful,
    @Functor.Faithful.of_comp _ _ _ _ _ _ F L₁ hF'⟩

section

variable {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) (σ₀ : ComposableArrows O 0)
  {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, s = r)

include hr in
/-- **Full faithfulness at one colour** gives it on the fibre over it. -/
theorem fullyFaithful_fibreMap
    [hP : Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)]
    [hQ : Quasicategory (tupleFibre (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k) σ₀)]
    (h : (hoFunctor.map (Prestack.underlyingPullback
        (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)))).toFunctor.Full ∧
      (hoFunctor.map (Prestack.underlyingPullback
        (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)))).toFunctor.Faithful) :
    (hoFunctor.map (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k)
        (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌))).toFunctor.Full ∧
      (hoFunctor.map (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k)
        (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌))).toFunctor.Faithful :=
  fullyFaithful_of_square (isEquivalence_colourObject hW σ₀ hr)
    (isEquivalence_colourObject hM σ₀ hr) (underlyingPullback_colourObject hω ha hW hM σ₀ hr) h
end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Pullback to products with the classifying stack of a reductive group is fully faithful.** -/
theorem isFullyFaithfulPullback_prodSnd [IsAlgClosed k] {G : Type u} [CommRing G] [HopfAlgebra k G]
    [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)] (hG : HopfAlgebra.IsReductive k G)
    {W : Prestack k} {η : classifyingPoints k G ⟶ W.obj} (hη : IsClassifyingStack k G η)
    (D : Prestack k) : IsFullyFaithfulPullback hq (prod.snd W D) := by
  have : Algebra.Smooth k G := hG.1
  have hW := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨_, adj, -⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq W)
    (isSymMonFunctor_pullback hq (toPoint W)) adj
  exact fullyFaithful_pullback_prodSnd (CategoryTheory.Adjunction.ofIsLeftAdjoint _) hW
    (isIso_unit_sections hη (injective_comod hG) _) D

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {W : Prestack k}
  (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (prod.snd W D))
  {Y : FactorisationOperad.{u + 1}} (hY : Subsingleton (Fin Y.index.card)) (r : Fin Y.index.card)
  (hr : (Y.colour r).isHecke = true → (Y.colour r).cluster = ⊥)

include hL h hY hr in
/-- **Pullback to the middle spaces over separate labels is fully faithful.** -/
theorem fullyFaithful_fromChains :
    (hoFunctor.map (fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
      (middleSheaves.fromChains_proj k H _) (ComposableArrows.mk₀ Y))).toFunctor.Full ∧
    (hoFunctor.map (fibreMap (middleSheaves.fromChains k H (spectralSpace X W))
      (middleSheaves.fromChains_proj k H _) (ComposableArrows.mk₀ Y))).toFunctor.Faithful := by
  have hH := leftFibrations_localPoints hL
  have hM := leftFibrations_middleSpace W hL
  have := innerFibration_sheafFamily_proj hH
  have := innerFibration_sheafFamily_proj hM
  have h₁ := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (ComposableArrows.mk₀ Y)
  have h₂ := quasicategory_fibre (middleSheaves.proj k H (spectralSpace X W))
    (ComposableArrows.mk₀ Y)
  exact fullyFaithful_fibreMap rfl rfl hH hM (ComposableArrows.mk₀ Y) (fun s => hY.elim s r)
    (hP := h₁) (hQ := h₂) (fullyFaithful_underlyingPullback hq
      (isFullyFaithfulPullback_middle hH hM h hr))

include hL h hY hr in
/-- **Identities of pulled back sheaves are final** over separate labels. -/
theorem isFinalFrom_id_fromChains
    {a : ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory}
    (ha : (indexFunctor (sheafFamily.proj _ _)).obj a = Y) :
    IsFinalFrom (indexFunctor (sheafFamily.proj _ _))
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W))))
      Y (𝟙 ((mapHomotopyCategory ((truncation 2).map
        (middleSheaves.fromChains k H (spectralSpace X W)))).obj a)) := by
  have := innerFibration_sheafFamily_proj (leftFibrations_localPoints hL)
  have := innerFibration_sheafFamily_proj (leftFibrations_middleSpace W hL)
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  let a' : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨a, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective ha)⟩
  have key := (isFinalFrom_iff_isHomUniversal (middleSheaves.fromChains_proj k H _) _).2
    (isHomUniversal_id _ (fullyFaithful_fromChains hL h hY r hr) a')
  exact (congrArg (IsFinalFrom (indexFunctor (sheafFamily.proj _ _))
    (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (mapHomotopyCategory
      ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W)))) Y
        (a := HomotopyCategory.mk a)) (HomotopyCategory.homMk_id _)).mp key

end SatakeTheory

end
