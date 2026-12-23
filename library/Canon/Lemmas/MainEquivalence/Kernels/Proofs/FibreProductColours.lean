import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Universal arrows of colours on fibre products

An arrow of crystals that is universal along a functor of prestacks in groupoids stays universal on
fibre products.  Here this is said for the monoidal homotopy categories of crystals, and for
prestacks that are equivalent to the fibre product.

## Main results

* `SatakeTheory.MainEquivalence.exists_fibreProductColours`
* `SatakeTheory.MainEquivalence.exists_coloursOfPairs`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsPointwiseEquivalence IsUniversallyLeftAdjointable)

noncomputable section

/-- Universal arrows after a change of categories in two steps. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.of_square {C D I P U : Type*} [Category* C]
    [Category* D] [Category* I] [Category* P] [Category* U] {G : D ⥤ C} {t : C ⥤ I} {s : D ⥤ I}
    {m : I ⥤ P} {f : C ⥤ P} {g : D ⥤ U} {p : U ⥤ P} (i : G ⋙ t ≅ s) (K : t ⋙ m ≅ f)
    (j : s ⋙ m ≅ g ⋙ p) {M : C} {N : D} {η : M ⟶ G.obj N}
    (h : p.IsUniversalArrowTo (N := g.obj N) (m.map (t.map η ≫ i.hom.app N) ≫ j.hom.app N)) :
    p.IsUniversalArrowTo (N := g.obj N) (f.map η ≫ (Functor.isoWhiskerLeft G K.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i m ≪≫ j).hom.app N) := by
  have e : f.map η ≫ (Functor.isoWhiskerLeft G K.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i m ≪≫ j).hom.app N =
        K.inv.app M ≫ m.map (t.map η ≫ i.hom.app N) ≫ j.hom.app N := by
    have := K.inv.naturality η
    dsimp at this ⊢
    simp [reassoc_of% this]
  rw [e]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 h

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W V U : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- Universal arrows of colours are those on the points with an isomorphism from their image. -/
theorem exists_imagePointColours :
    ∃ i : colourPullback (deRhamMap F) ⋙ colourPullback (deRhamMap (imageFst F)) ≅
        colourPullback (deRhamMap (imageSnd F)),
      ∀ {M : sheafColours (deRham W)} {N : sheafColours (deRham V)}
        {η : M ⟶ (colourPullback (deRhamMap F)).obj N},
        (colourPullback (deRhamMap F)).IsUniversalArrowTo η →
          (colourPullback (deRhamMap (imageSnd F))).IsUniversalArrowTo
            ((colourPullback (deRhamMap (imageFst F))).map η ≫ i.hom.app N) := by
  have h₁ : IsPointwiseEquivalence (deRhamMap (toImagePoints F)) :=
    isWeakEquivalence_fibre_deRhamMap _ fun R _ => isEquivalence_fiber_toImagePoints F R
  have := Tori.isEquivalence_colourPullback h₁
  obtain ⟨e, -⟩ := exists_colourPullback_id (φ := deRhamMap (toImagePoints F))
    (ψ := deRhamMap (imageFst F)) ((deRhamMap_comp' _ _).symm.trans (ObjectProperty.hom_ext _
        (Over.OverMorphism.ext rfl)))
  exact Functor.exists_iso_isUniversalArrowTo (colourPullback (deRhamMap (toImagePoints F)))
    (eqToIso (colourPullback_deRhamMap_comp _ _)).symm e

variable {F} (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- **Universal arrows of colours on 2-fibre products.** -/
theorem exists_fibreProductColours (hF : IsUniversallyLeftAdjointable (deRhamMap F)) :
    ∃ i : colourPullback (deRhamMap F) ⋙ colourPullback (deRhamMap (fiberProductFst F G)) ≅
        colourPullback (deRhamMap G) ⋙ colourPullback (deRhamMap (fiberProductSnd F G)),
      ∀ {M : sheafColours (deRham W)} {N : sheafColours (deRham V)}
        {η : M ⟶ (colourPullback (deRhamMap F)).obj N},
        (colourPullback (deRhamMap F)).IsUniversalArrowTo η →
          (colourPullback (deRhamMap (fiberProductSnd F G))).IsUniversalArrowTo
            ((colourPullback (deRhamMap (fiberProductFst F G))).map η ≫ i.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨i, hi⟩ := exists_imagePointColours F
  let m := fiberProductMap F (BasedFunctor.id V.toBasedCategory) G
  have w : deRhamMap m ≫ deRhamMap (imageSnd F) =
      deRhamMap (fiberProductSnd F G) ≫ deRhamMap G :=
    (deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap (fiberProductMap_snd F G)).trans
      (deRhamMap_comp' _ _))
  have hI : IsUniversallyLeftAdjointable (deRhamMap (imageSnd F)) :=
    LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hF
      (BasedFunctor.id V.toBasedCategory)
  obtain ⟨j, -, hj⟩ := exists_colourPullback_square w
  exact ⟨_, fun hη => .of_square i (eqToIso (colourPullback_deRhamMap_comp _ _)).symm j
      (isUniversalArrowTo_colourPullback_push w (fun η hη =>
        (hI.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
          (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
          (isPullback_points_deRhamMap (isPullback_pointsMap_fiberProduct F G) w) w hη)
        (hi hη) hj)⟩

section Pairs

variable (hF : IsUniversallyLeftAdjointable (deRhamMap F)) {E : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory} (hΦ : IsPointEquivalence Φ)
  {s : E.toBasedCategory ⥤ᵇ U.toBasedCategory} (ν : Φ.comp (fiberProductSnd F G) ⟶ s)

include hF hΦ ν

/-- **Universal arrows of colours on prestacks that are 2-fibre products.** -/
theorem exists_coloursOfPairs :
    ∃ i : colourPullback (deRhamMap F) ⋙
          colourPullback (deRhamMap (Φ.comp (fiberProductFst F G))) ≅
        colourPullback (deRhamMap G) ⋙ colourPullback (deRhamMap s),
      ∀ {M : sheafColours (deRham W)} {N : sheafColours (deRham V)}
        {η : M ⟶ (colourPullback (deRhamMap F)).obj N},
        (colourPullback (deRhamMap F)).IsUniversalArrowTo η →
          (colourPullback (deRhamMap s)).IsUniversalArrowTo
            ((colourPullback (deRhamMap (Φ.comp (fiberProductFst F G)))).map η ≫ i.hom.app N) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨i, hi⟩ := exists_fibreProductColours G hF
  obtain ⟨j⟩ := nonempty_colourPullback_iso ν
  have := Tori.isEquivalence_colourPullback hΦ.isPointwiseEquivalence
  let j₀ : colourPullback (deRhamMap (fiberProductSnd F G)) ⋙ colourPullback (deRhamMap Φ) ≅
      colourPullback (deRhamMap s) :=
    (eqToIso (colourPullback_deRhamMap_comp _ _)).symm ≪≫ j
  refine ⟨_, fun {M N η} hη => .of_square i (eqToIso (colourPullback_deRhamMap_comp _ _)).symm
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j₀) ?_⟩
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff (U := 𝟭 _)
    (j₀ ≪≫ (Functor.leftUnitor _).symm) _).2 (hi hη)
  simpa using h

/-- Natural arrows. -/
theorem exists_naturalColoursOfPairs {D : Type*} [Category* D] {P : D ⥤ sheafColours (deRham W)}
    {Q : D ⥤ sheafColours (deRham V)} {η : P ⟶ Q ⋙ colourPullback (deRhamMap F)}
    (hη : ∀ x, (colourPullback (deRhamMap F)).IsUniversalArrowTo (η.app x)) :
    ∃ θ : P ⋙ colourPullback (deRhamMap (Φ.comp (fiberProductFst F G))) ⟶
        (Q ⋙ colourPullback (deRhamMap G)) ⋙ colourPullback (deRhamMap s),
      ∀ x, (colourPullback (deRhamMap s)).IsUniversalArrowTo (θ.app x) := by
  obtain ⟨i, hi⟩ := exists_coloursOfPairs G hF hΦ ν
  exact ⟨Functor.whiskerRight η _ ≫ Functor.whiskerLeft Q i.hom, fun x => hi (hη x)⟩

end Pairs

end SatakeTheory.MainEquivalence
