import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignSlices
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointElements
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Universal arrows on points with elements

A universal arrow between crystals stays universal on the points with elements, also when these are
written as the points of another prestack.

## Main results

* `SatakeTheory.IsPointEquivalence.isPointwiseEquivalence`: equivalences of prestacks in groupoids.
* `SatakeTheory.exists_isUniversalArrowTo_elements`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat SSet LanglandsSpectral LanglandsTheory Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback elementsPrestack elementsProj
  fiberInclusion_comp_eq)
open DerivedGeometry.Prestack (QCoh IsPointwiseEquivalence IsUniversallyLeftAdjointable sheafClass
  pullbackClass sheafPullback)
open LanglandsTheory.Hecke (deRhamMap_comp)
open SatakeTheory.Hecke (elementsPullback)

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
  {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- An equivalence is one over every algebra. -/
theorem IsPointEquivalence.isEquivalence_fibre (hF : IsPointEquivalence F) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence := by
  have : F.toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  exact BunPicard.isEquivalence_fibre_of_fullyFaithful F hF.2 R

end

/-- Equivalent prestacks in groupoids have equivalent de Rham prestacks. -/
theorem IsPointEquivalence.isPointwiseEquivalence {k : Type u} [Field k] {P Q : ClassicalPrestack k}
    {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} (hF : IsPointEquivalence F) :
    IsPointwiseEquivalence (deRhamMap F) :=
  ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ => hF.isEquivalence_fibre R

variable {k : Type u} [Field k] [CharZero k] {Q D V : ClassicalPrestack k}

/-- Universal isomorphisms between equivalences. -/
theorem exists_isUniversalArrowTo_between {A B C C' : Type*} [Category* A] [Category* B]
    [Category* C] [Category* C'] {F : C' ⥤ A} {I : B ⥤ A} {T : C ⥤ B} {J : C' ⥤ C}
    (h : (J ⋙ T) ⋙ I = F) [I.IsEquivalence] [J.IsEquivalence] {M : B} {N : C'}
    {η : M ⟶ T.obj (J.obj N)} (hη : T.IsUniversalArrowTo η) (hi : IsIso η) :
    ∃ η' : I.obj M ≅ F.obj N, F.IsUniversalArrowTo η'.hom := by
  subst h
  refine ⟨I.mapIso (asIso η), fun W => ?_⟩
  have e : (fun φ : N ⟶ W => (I.mapIso (asIso η)).hom ≫ ((J ⋙ T) ⋙ I).map φ) =
      I.map ∘ (fun φ => η ≫ T.map φ) ∘ J.map := funext fun φ => (I.map_comp _ _).symm
  exact e ▸ ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _).comp
    ((hη _).comp ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _))

/-- **Universal isomorphisms on points with elements**, seen on an equivalent prestack. -/
theorem exists_isUniversalArrowTo_elements {F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
    (hF : IsUniversallyLeftAdjointable (deRhamMap F)) {K₀ : (QCoh Q.deRham : SSet.{u + 1}) _⦋0⦌}
    {J₀ : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌} {η : hoObj K₀ ≅ (hoPullback F).obj (hoObj J₀)}
    (hη : (hoPullback F).IsUniversalArrowTo η.hom) {G : Q.obj ⥤ Type u} {G' : D.obj ⥤ Type u}
    (θ : G ⟶ F.toFunctor ⋙ G') (hθ : ∀ a, Function.Bijective (θ.app a))
    {E : (elementsPrestack D G').toBasedCategory ⥤ᵇ V.toBasedCategory} (hE : IsPointEquivalence E)
    {J : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌} (hJ : pullbackClass (deRhamMap E) (sheafClass J) =
      pullbackClass (deRhamMap (elementsProj D G')) (sheafClass J₀)) :
    ∃ η' : hoObj ((dmodPullback (elementsProj Q G)).app _ K₀) ≅
      (hoPullback ((elementsTransport F θ).comp E)).obj (hoObj J),
        (hoPullback ((elementsTransport F θ).comp E)).IsUniversalArrowTo η'.hom := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
    (hJ.trans (Prestack.pullbackClass_sheafClass _ _)))
  let I : (elementsPrestack Q G).toBasedCategory ⥤ᵇ
      (elementsPrestack Q (F.toFunctor ⋙ G')).toBasedCategory :=
    elementsTransport (BasedFunctor.id _) (K := F.toFunctor ⋙ G') θ
  have hI : IsPointEquivalence I :=
    ⟨bijective_map_elementsTransport _ (fun _ _ => Function.bijective_id) fun a => (hθ a).1,
      fun y => by
        obtain ⟨s, φ, hφ⟩ := exists_hom_elementsTransport (T := BasedFunctor.id Q.toBasedCategory)
          (K := F.toFunctor ⋙ G') θ (fun a => (hθ a).2) (y := y) (φ := 𝟙 y.1) (IsHomLift.id rfl)
        exact ⟨_, φ, hφ⟩⟩
  have : (sheafPullback (deRhamMap I)).IsEquivalence :=
    hI.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have : (sheafPullback (deRhamMap E)).IsEquivalence :=
    hE.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have e : (sheafPullback (deRhamMap E) ⋙ sheafPullback (deRhamMap (elementsPullback F G'))) ⋙
      sheafPullback (deRhamMap I) =
        sheafPullback (deRhamMap (I.comp ((elementsPullback F G').comp E))) := by
    rw [deRhamMap_comp, deRhamMap_comp, Prestack.sheafPullback_comp, Prestack.sheafPullback_comp]
  have h := (Functor.IsUniversalArrowTo.postcomp_iff i.inv _).2 (isKeptUniversal_elements hF hη G')
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_between e (N := hoObj J) h
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ _ _ η.isIso_hom) (instIsIsoEqToHom _))
        (Functor.map_isIso _ _))
  exact ⟨η', hη'⟩

end SatakeTheory

end
