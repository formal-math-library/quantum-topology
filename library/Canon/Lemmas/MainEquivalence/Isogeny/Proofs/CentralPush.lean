import Canon.Lemmas.MainEquivalence.Isogeny.InvariantSums
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SplitChart
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorSlices
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TransformationCalculus
import Canon.Lemmas.MainEquivalence.Isogeny.SliceFamilies
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ClopenSection
import Canon.MainEquivalence.CentralCovering

/-!
# Direct images along central coverings

Let `T` be a central covering of prestacks in groupoids, with central group `Γ` and translations
`t ξ`.  The inverse image of the direct image of a crystal `M` is the sum of the translates of `M`,
made invariant under `Γ`.

## Main definitions

* `SatakeTheory.MainEquivalence.translatedMaps`: maps out of a point are maps out of its translates.
* `SatakeTheory.MainEquivalence.translatedPull`: translations fix the inverse images from the target.

## Main results

* `SatakeTheory.MainEquivalence.IsSplitChart.existsUnique_hom`: the value of the direct image at a
  split chart.
* `SatakeTheory.MainEquivalence.IsCentralCovering.exists_iso_bijective_sum`: maps into the inverse
  image of the direct image.
-/

noncomputable section

universe u

open CategoryTheory Category DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
  Opposite SatakeTheory.CoarseFunctor SatakeTheory.Tori
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral (sliceBase sliceTotal sliceMap)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {Ξ : Type*}
  {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} (θ : ∀ ξ, T ⟶ (t ξ).comp T) (c : W.obj) (ξ : Ξ)

/-- The maps out of a point give maps out of its translate in the slice. -/
def translatedMaps : (sliceBase c).toBasedCategory ⥤ᵇ (elementsPrestack (sliceTotal T (T.obj c))
    (coyoneda.obj (op (translatedPoint θ c ξ)))).toBasedCategory where
  toFunctor :=
    { obj x := ⟨⟨(t ξ).obj x.1, T.map x.2 ≫ (θ ξ).toNatTrans.app x.1⟩,
        CategoryOfElements.homMk _ _ ((t ξ).map x.2) ((θ ξ).toNatTrans.naturality x.2).symm⟩
      map {x _} φ := CategoryOfElements.homMk _ _ (CategoryOfElements.homMk _ _ ((t ξ).map φ.1)
        ((assoc _ _ _).trans ((congrArg (T.map x.2 ≫ ·)
          ((θ ξ).toNatTrans.naturality φ.1).symm).trans ((assoc _ _ _).symm.trans
            (congrArg (· ≫ _) ((T.map_comp x.2 φ.1).symm.trans (congrArg T.map φ.2)))))))
        (CategoryOfElements.ext _ _ _ (((t ξ).map_comp x.2 φ.1).symm.trans
          (congrArg (t ξ).map φ.2)))
      map_id x := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ ((t ξ).map_id x.1))
      map_comp φ χ := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
        ((t ξ).map_comp φ.1 χ.1)) }
  w := congrArg (CategoryOfElements.π (coyoneda.obj (op c)) ⋙ ·) (t ξ).w

/-- The value of a map out of a point is compared with that of its translate. -/
def translatedTransformation : (sliceSection T c).comp (sliceMap T (T.obj c)) ⟶
    (translatedMaps θ c ξ).comp ((elementsProj _ _).comp (sliceMap T (T.obj c))) where
  toNatTrans :=
    { app x := CategoryOfElements.homMk _ _ ((θ ξ).toNatTrans.app x.1) rfl
      naturality _ _ φ := CategoryOfElements.ext _ _ _ ((θ ξ).toNatTrans.naturality φ.1) }
  isHomLift' x :=
    let h := (θ ξ).isHomLift' x.1
    IsHomLift.of_fac' (CategoryOfElements.π _ ⋙ V.p) _ _
      (@IsHomLift.domain_eq _ _ _ _ V.p _ _ _ _ _ _ h)
      (@IsHomLift.codomain_eq _ _ _ _ V.p _ _ _ _ _ _ h)
      (@IsHomLift.fac' _ _ _ _ V.p _ _ _ _ _ _ h)

/-- **Crystals at a point are those at its translate.** -/
theorem isEquivalence_translatedMaps [CharZero k] :
    (hoPull (deRhamMap (translatedMaps θ c ξ))).IsEquivalence := by
  refine InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_clopen _
    (fun z z' _ _ => ?_) fun a _ => ?_)
  · have h := bijective_map_under (T := t ξ) z.2 z'.2
    refine ⟨fun f g e => ?_, fun f => ?_⟩
    · have := congrArg Subtype.val (h.1 (a₁ := ⟨f.1, f.2⟩) (a₂ := ⟨g.1, g.2⟩) (Subtype.ext
        (congrArg (fun e => e.1.1) e)))
      exact CategoryOfElements.ext _ _ _ this
    · obtain ⟨χ, hχ⟩ := h.2 ⟨f.1.1, congrArg Subtype.val f.2⟩
      exact ⟨CategoryOfElements.homMk _ _ χ.1 χ.2, CategoryOfElements.ext _ _ _
        (CategoryOfElements.ext _ _ _ (congrArg Subtype.val hχ :))⟩
  · obtain ⟨b, g, φ, h⟩ := exists_lift_under (T := t ξ) a.2.1
    refine ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b' χ _ _ =>
      ⟨⟨b, g⟩, ⟨CategoryOfElements.homMk _ _ (CategoryOfElements.homMk _ _ φ ?_)
        (CategoryOfElements.ext _ _ _ h) ≫ χ⟩⟩⟩
    refine (congrArg (· ≫ T.map φ) ((θ ξ).toNatTrans.naturality g)).trans ((assoc _ _ _).trans ?_)
    exact (congrArg ((θ ξ).toNatTrans.app c ≫ ·) ((T.map_comp _ _).symm.trans
      (congrArg T.map h))).trans a.2.2

end Points

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {Ξ : Type*}
  {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} (θ : ∀ ξ, T ⟶ (t ξ).comp T)

/-- Equal transformations act equally. -/
theorem crystalTransformation_app_heq {F G F' G' : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {N : F ⟶ G} {N' : F' ⟶ G'} (hF : F = F') (hG : G = G') (h : N ≍ N')
    (M : StableHomotopy (isStableCategory_qcoh V.deRham)) :
    (crystalTransformation N).app M ≍ (crystalTransformation N').app M := by
  subst hF hG h
  rfl

/-- **Translations fix the inverse images from the target.** -/
def translatedPull (ξ : Ξ) :
    hoPull (deRhamMap T) ⋙ hoPull (deRhamMap (t ξ)) ≅ hoPull (deRhamMap T) :=
  haveI := isIso_crystalTransformation (θ ξ)
  eqToIso (hoPull_deRham (t ξ) T) ≪≫ (asIso (crystalTransformation (θ ξ))).symm

/-- The comparison is inverse to that of the values along the transformation. -/
theorem comp_translatedPull (ξ : Ξ) (N : StableHomotopy (isStableCategory_qcoh V.deRham)) :
    (crystalTransformation (θ ξ)).app N ≫
      eqToHom (Functor.congr_obj (hoPull_deRham (t ξ) T) N).symm ≫
        (translatedPull θ ξ).hom.app N = 𝟙 _ := by
  have := isIso_crystalTransformation (θ ξ)
  simp only [translatedPull, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (asIso (crystalTransformation (θ ξ))).hom_inv_id_app N

/-- On the values of crystals on the target the two comparisons agree. -/
theorem translatedTransformation_app_heq (c : W.obj) (ξ : Ξ)
    (N : StableHomotopy (isStableCategory_qcoh V.deRham)) :
    (crystalTransformation (translatedTransformation θ c ξ)).app ((valuesAt (T.obj c)).obj N) ≍
      (valuesAt c).map ((crystalTransformation (θ ξ)).app N) := by
  rw [map_crystalTransformation_app (elementsProj W (coyoneda.obj (op c))) (θ ξ) N,
    crystalTransformation_app_hoPull (translatedTransformation θ c ξ) (elementsProj V _) N]
  exact (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (crystalTransformation_app_heq rfl rfl HEq.rfl N)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

variable {θ} {c : W.obj} {Γ : Type*} [Group Γ] {ρ : Γ →* W.baseCenter}

/-- **The value of a direct image at a split chart**: maps out of it are the invariant families of
maps out of the values of the translates. -/
theorem IsSplitChart.existsUnique_hom [Finite Γ] [Finite Ξ]
    {hρ : ∀ z b, T.map ((ρ z).1.app b) = 𝟙 (T.obj b)} (hc : IsSplitChart hρ θ c)
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)}
    {N : StableHomotopy (isStableCategory_qcoh V.deRham)} {v : M ⟶ (hoPull (deRhamMap T)).obj N}
    (hv : (hoPull (deRhamMap T)).IsUniversalArrowTo v) (L : crystalsAt c)
    (h : ∀ ξ, (valuesAt c).obj ((hoPull (deRhamMap (t ξ))).obj M) ⟶ L)
    (hh : ∀ ξ z, (valuesAt c).map ((hoPull (deRhamMap (t ξ))).map
      ((crystalAction W (ρ z)).app M)) ≫ h ξ = h ξ) :
    ∃! α : (valuesAt c).obj ((hoPull (deRhamMap T)).obj N) ⟶ L, ∀ ξ,
      (valuesAt c).map ((hoPull (deRhamMap (t ξ))).map v ≫ (translatedPull θ ξ).hom.app N) ≫ α =
        h ξ := by
  have := isEquivalence_translatedMaps θ c
  have : (hoPull (deRhamMap (sliceMap T (T.obj c))) ⋙
      hoPull (deRhamMap (sliceSection T c))).IsEquivalence :=
    isEquivalence_sliceMap_comp_sliceSection T c
  have := fun ξ => isIso_crystalTransformation (θ ξ)
  have := fun ξ => isIso_crystalTransformation (translatedTransformation θ c ξ)
  exact existsUnique_map_of_slice (t := fun ξ => hoPull (deRhamMap (t ξ)))
    (q := fun ξ => valuesAt (translatedPoint θ c ξ))
    (r := fun ξ => hoPull (deRhamMap (translatedMaps θ c ξ))) (hoPull_slice T (T.obj c))
    (hoPull_deRham (sliceSection T c) (elementsProj W _))
    (fun ξ => ((congrArg (· ⋙ _) (hoPull_deRham _ _)).trans (hoPull_deRham _ _)).trans
      (hoPull_deRham (elementsProj W (coyoneda.obj (op c))) (t ξ)).symm)
    (hoPull_deRham (sliceSection T c) (sliceMap T (T.obj c)))
    (fun ξ => (congrArg (· ⋙ _) (hoPull_deRham _ _)).trans (hoPull_deRham _ _))
    (fun ξ => crystalTransformation (translatedTransformation θ c ξ))
    (fun ξ => hoPull_deRham (t ξ) T) (fun ξ => crystalTransformation (θ ξ))
    (fun ξ => translatedTransformation_app_heq θ c ξ N)
    (ρ := fun z => (crystalAction W (ρ z)).app M)
    (existsUnique_hom_of_isPseudoTorsorPoint T ρ hρ hc.hasSmoothElements hc.isPseudoTorsorPoint
      (fun _ _ => hc.subsingleton) hc.exists_smooth hv) L h hh

/-- **Inverse images of direct images along central coverings** are the sums of the invariant parts
of the translates. -/
theorem IsCentralCovering.exists_iso_bijective_sum [Finite Γ] [Fintype Ξ]
    (hT : IsCentralCovering ρ θ) {J : Type (u + 1)} {c : J → W.obj}
    (hc : ∀ i, IsSplitChart hT.map_centre θ (c i))
    (hcov : ∀ x : W.obj, IsReduced (W.p.obj x) → ∀ p : PrimeSpectrum (W.p.obj x),
      ∃ (i : J) (y : W.obj) (m : x ⟶ y), Nonempty (c i ⟶ y) ∧ (W.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom)) :
    ∃ ν : ∀ ξ, hoPull (deRhamMap T) ⋙ hoPull (deRhamMap (t ξ)) ≅ hoPull (deRhamMap T),
      (∀ ξ N, (crystalTransformation (θ ξ)).app N ≫
        eqToHom (Functor.congr_obj (hoPull_deRham (t ξ) T) N).symm ≫ (ν ξ).hom.app N = 𝟙 _) ∧
      ∀ {M : StableHomotopy (isStableCategory_qcoh W.deRham)}
        {N : StableHomotopy (isStableCategory_qcoh V.deRham)}
        (v : M ⟶ (hoPull (deRhamMap T)).obj N), (hoPull (deRhamMap T)).IsUniversalArrowTo v → ∀ A,
        Function.Bijective fun g : ∀ ξ, {g : A ⟶ (hoPull (deRhamMap (t ξ))).obj M //
            ∀ z, g ≫ (crystalAction W (ρ z)).app _ = g} =>
          ∑ ξ, (g ξ).1 ≫ (hoPull (deRhamMap (t ξ))).map v ≫ (ν ξ).hom.app N := by
  refine ⟨translatedPull θ, fun ξ N => comp_translatedPull θ ξ N, fun {M N} v hv A => ?_⟩
  have := (isStableCategory_qcoh W.deRham).quasicategory
  have := (isStableCategory_qcoh V.deRham).quasicategory
  refine bijective_sum_of_restrictions (k := k) ((crystalAction W).comp ρ)
    (fun j => valuesAt (c j)) (fun f => isIso_of_forall_valuesAt hcov f)
    (fun ξ => (hoPull (deRhamMap (t ξ))).map v ≫ (translatedPull θ ξ).hom.app N) (fun z => ?_)
    (fun j L h hh => (hc j).existsUnique_hom hv L h fun ξ z => ?_) A
  · refine (sheafPullback_map_hoCentre_app T (ρ z) 1 (hT.map_centre z) N).symm.trans ?_
    rw [map_one]
    exact CategoryTheory.Functor.map_id _ _
  · exact (congrArg (fun e => (valuesAt (c j)).map e ≫ h ξ)
      (sheafPullback_map_hoCentre_app (t ξ) (ρ z) (ρ z) (hT.map_translation ξ z) M)).trans (hh ξ z)

end SatakeTheory.MainEquivalence

end
