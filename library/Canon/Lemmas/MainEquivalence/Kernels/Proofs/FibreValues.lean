import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IsomorphicPullbacks
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# Functors with kernels over a 2-fibre product

Let `b : W → V` be a morphism of prestacks in groupoids along which sheaves have direct images.
These commute with base change along any `y : U → V`, to any prestack equivalent to the 2-fibre
product `W ×_V U`.  So a family of sheaves on `V` with values in direct images of products with a
kernel on `W` becomes, over `U`, the value of a functor with the pulled back kernel.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_isUniversalArrowTo_of_isPointEquivalence`: base change.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_family_iso`: the values over `U`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd fiberProductMap
  isWeakEquivalence_fibre_deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

/-- Squares of functors that keep universal arrows compose. -/
theorem CategoryTheory.Functor.exists_iso_isUniversalArrowTo_comp {C D C' D' C'' D'' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D'] [Category* C''] [Category* D'']
    {G : D ⥤ C} {G' : D' ⥤ C'} {G'' : D'' ⥤ C''} {v : C ⥤ C'} {u : D ⥤ D'} {v' : C' ⥤ C''}
    {u' : D' ⥤ D''}
    (h : ∃ e : G ⋙ v ≅ u ⋙ G', ∀ {M N} (η : M ⟶ G.obj N), G.IsUniversalArrowTo η →
      G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N))
    (h' : ∃ e : G' ⋙ v' ≅ u' ⋙ G'', ∀ {M N} (η : M ⟶ G'.obj N), G'.IsUniversalArrowTo η →
      G''.IsUniversalArrowTo (v'.map η ≫ e.hom.app N)) :
    ∃ e : G ⋙ v ⋙ v' ≅ (u ⋙ u') ⋙ G'', ∀ {M N} (η : M ⟶ G.obj N), G.IsUniversalArrowTo η →
      G''.IsUniversalArrowTo ((v ⋙ v').map η ≫ e.hom.app N) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨(Functor.isoWhiskerRight e v' : _) ≪≫ Functor.isoWhiskerLeft u e', fun η hη => by
    simpa using he' _ (he η hη)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W V V' U U' P : ClassicalPrestack k}
  {a : W.toBasedCategory ⥤ᵇ V'.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {x : U'.toBasedCategory ⥤ᵇ V'.toBasedCategory} {y : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {f : P.toBasedCategory ⥤ᵇ U'.toBasedCategory}
  {g : P.toBasedCategory ⥤ᵇ U.toBasedCategory}

/-- **Direct images commute with base change**, up to equivalence. -/
theorem exists_iso_isUniversalArrowTo_of_isPointEquivalence {β : c.comp b ⟶ g.comp y}
    (hβ : IsPointEquivalence (pairLift c g β)) (hb : IsUniversallyLeftAdjointable (deRhamMap b)) :
    ∃ e : colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap c) ≅
        colourPullback (deRhamMap y) ⋙ colourPullback (deRhamMap g),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
          (colourPullback (deRhamMap g)).IsUniversalArrowTo
            ((colourPullback (deRhamMap c)).map u ≫ e.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let E : P.toBasedCategory ⥤ᵇ (ClassicalPrestack.fiberProduct b
    (y.comp (BasedFunctor.id V.toBasedCategory))).toBasedCategory := pairLift c g β
  have hE : (colourPullback (deRhamMap E)).IsEquivalence :=
    Tori.isEquivalence_colourPullback hβ.isPointwiseEquivalence
  have := Tori.isEquivalence_colourPullback (isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
    isEquivalence_fiber_toImagePoints b R)
  obtain ⟨l, -⟩ := exists_colourPullback_id ((deRhamMap_comp' (toImagePoints b)
    (imageFst b)).symm.trans (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)))
  obtain ⟨i, hi⟩ := Functor.exists_iso_isUniversalArrowTo (G := colourPullback (deRhamMap b))
    (t := colourPullback (deRhamMap (imageFst b))) (s := colourPullback (deRhamMap (imageSnd b)))
    (colourPullback (deRhamMap (toImagePoints b)))
    (eqToIso (colourPullback_deRhamMap_comp (toImagePoints b) (imageSnd b)).symm) l
  have h₂ := exists_iso_isUniversalArrowTo (fiberProductMap_snd b y)
    (LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hb
      (BasedFunctor.id V.toBasedCategory)) (leftFibrations_pointsMap_imagePoints b)
    (isPullback_pointsMap_fiberProduct b y)
  have h := Functor.exists_iso_isUniversalArrowTo_comp (Functor.exists_iso_isUniversalArrowTo_comp
    (u := 𝟭 _) ⟨i ≪≫ (Functor.leftUnitor _).symm, fun η hη => by simpa using hi hη⟩ h₂)
    (v' := colourPullback (deRhamMap E)) (G'' := colourPullback (deRhamMap g)) (u' := 𝟭 _)
    ⟨eqToIso (colourPullback_deRhamMap_comp E (fiberProductSnd b _)).symm,
      fun η hη => (Functor.IsUniversalArrowTo.map_equivalence_iff (U := 𝟭 _) _ η).2 hη⟩
  have hc : colourPullback (deRhamMap c) = (colourPullback (deRhamMap (imageFst b)) ⋙
      colourPullback (deRhamMap (fiberProductMap b _ y))) ⋙ colourPullback (deRhamMap E) := by
    rw [← colourPullback_deRhamMap_comp, ← colourPullback_deRhamMap_comp]
    rfl
  rw [hc]
  exact h

/-- **Families of values of kernels over a 2-fibre product.** -/
theorem HasKernel.nonempty_family_iso {D : Type*} [Category* D] (α : c.comp a ⟶ f.comp x)
    {β : c.comp b ⟶ g.comp y} (hβ : IsPointEquivalence (pairLift c g β))
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) {K : sheafColours W.deRham}
    {Φ : sheafColours U'.deRham ⥤ sheafColours U.deRham}
    (hΦ : HasKernel (deRhamMap f) (deRhamMap g) ((colourPullback (deRhamMap c)).obj K) Φ)
    {M : D ⥤ sheafColours V'.deRham} {N : D ⥤ sheafColours V.deRham}
    {η : M ⋙ colourPullback (deRhamMap a) ⋙ tensorRight K ⟶ N ⋙ colourPullback (deRhamMap b)}
    (hη : ∀ d, (colourPullback (deRhamMap b)).IsUniversalArrowTo (η.app d)) :
    Nonempty (N ⋙ colourPullback (deRhamMap y) ≅ (M ⋙ colourPullback (deRhamMap x)) ⋙ Φ) := by
  obtain ⟨j, hj⟩ := exists_iso_isUniversalArrowTo_of_isPointEquivalence hβ hb
  obtain ⟨i, -⟩ := exists_colourPullback_iso α
  obtain ⟨ζ, hζ⟩ := hΦ
  rw [colourPullback_deRhamMap_comp, colourPullback_deRhamMap_comp] at i
  exact KernelFunctor.nonempty_iso_pullback (a := M ⋙ colourPullback (deRhamMap a))
    (x := M ⋙ colourPullback (deRhamMap x)) (a' := colourPullback (deRhamMap f))
    (h := colourPullback (deRhamMap c)) (Functor.isoWhiskerLeft M i :) j (Iso.refl _) (η := η)
    (fun d => hj _ (hη d)) hζ

end SatakeTheory.MainEquivalence

end
