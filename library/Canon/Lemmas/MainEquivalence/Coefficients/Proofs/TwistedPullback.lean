import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.Coefficients.TwistedInverseImage
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.ExtendFunctor

/-!
# Twists and inverse images

The twist of complexes of modules over operators by the exponential of a function commutes with
inverse images. The reason is general: a left derived functor commutes with an exact equivalence of
its source as soon as the functor does.

## Main results

* `DerivedCategory.nonempty_mapDerivedCategory_comp_iso`: left derived functors and equivalences.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_exponentialTwist_comp_derivedPullback`.
-/

noncomputable section

universe w w' v v' u' u'' u

open CategoryTheory DerivedGeometry Limits CochainComplex
open DerivedGeometry.SmoothCrystals (twistInverseImage)
open DerivedCategory (Q)

/-- **Left derived functors commute with exact equivalences** of their source, if the functors
do. -/
theorem DerivedCategory.nonempty_mapDerivedCategory_comp_iso {C : Type u'} [Category.{v} C]
    [Abelian C] {D : Type u''} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w} C]
    [HasDerivedCategory.{w'} D] {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (π : F ⟶ 𝟭 _)
    (hF : ∀ K, (F.obj K).IsKProjective) (hπ : ∀ K, QuasiIso (π.app K)) {Ψ : C ⥤ D} [Ψ.Additive]
    {G : DerivedCategory C ⥤ DerivedCategory D}
    (e : Q ⋙ G ≅ (F ⋙ Ψ.mapHomologicalComplex (.up ℤ)) ⋙ Q) {T : C ⥤ C} [T.IsEquivalence]
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {S : D ⥤ D} [S.Additive]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S] (t : T ⋙ Ψ ≅ Ψ ⋙ S) :
    Nonempty (T.mapDerivedCategory ⋙ G ≅ G ⋙ S.mapDerivedCategory) := by
  let T' : CochainComplex C ℤ ⥤ CochainComplex C ℤ := T.mapHomologicalComplex (.up ℤ)
  let Ψ' : CochainComplex C ℤ ⥤ CochainComplex D ℤ := Ψ.mapHomologicalComplex (.up ℤ)
  have hT (K : CochainComplex C ℤ) (_ : K.IsKProjective) : (T'.obj K).IsKProjective :=
    have : T.asEquivalence.functor.Additive := inferInstanceAs T.Additive
    have : T.asEquivalence.inverse.Additive := inferInstance
    T.asEquivalence.toAdjunction.isKProjective_map K
  have hΨ {K L : CochainComplex C ℤ} (_ : K.IsKProjective) (_ : L.IsKProjective) (f : K ⟶ L)
      (_ : QuasiIso f) : IsIso (Q.map (Ψ'.map f)) :=
    have := SatakeTheory.CoarseFunctor.Spencer.quasiIso_map_of_isKProjective Ψ f
    inferInstanceAs (IsIso (Q.map ((Ψ.mapHomologicalComplex (.up ℤ)).map f)))
  let α : F ⋙ T' ⋙ F ⋙ Ψ' ⋙ Q ⟶ F ⋙ T' ⋙ Ψ' ⋙ Q :=
    Functor.whiskerLeft (F ⋙ T') (Functor.whiskerRight π (Ψ' ⋙ Q))
  let β : F ⋙ T' ⋙ F ⋙ Ψ' ⋙ Q ⟶ T' ⋙ F ⋙ Ψ' ⋙ Q :=
    Functor.whiskerRight π (T' ⋙ F ⋙ Ψ' ⋙ Q)
  have hα (K) : IsIso (α.app K) := hΨ (hF _) (hT _ (hF K)) (π.app (T'.obj (F.obj K))) (hπ _)
  have hβ (K) : IsIso (β.app K) := hΨ (hF _) (hF _) (F.map (T'.map (π.app K))) <| by
    have : QuasiIso (T'.map (π.app K)) :=
      inferInstanceAs (QuasiIso ((T.mapHomologicalComplex (.up ℤ)).map (π.app K)))
    have h₁ := hπ (T'.obj (F.obj K))
    have h₂ := hπ (T'.obj K)
    have h : F.map (T'.map (π.app K)) ≫ π.app (T'.obj K) =
        π.app (T'.obj (F.obj K)) ≫ T'.map (π.app K) := π.naturality (T'.map (π.app K))
    exact quasiIso_of_comp_right (φ' := π.app (T'.obj K)) (hφφ' := h ▸ quasiIso_comp _ _)
  have := NatIso.isIso_of_isIso_app α
  have := NatIso.isIso_of_isIso_app β
  let i : Q ⋙ T.mapDerivedCategory ⋙ G ≅ Q ⋙ G ⋙ S.mapDerivedCategory :=
    Functor.isoWhiskerRight T.mapDerivedCategoryFactors G ≪≫ Functor.isoWhiskerLeft T' e ≪≫
      (asIso β).symm ≪≫ asIso α ≪≫ Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex t (.up ℤ)) Q ≪≫
          Functor.isoWhiskerLeft Ψ' S.mapDerivedCategoryFactors.symm) ≪≫
      Functor.isoWhiskerRight e.symm S.mapDerivedCategory
  exact ⟨Localization.liftNatIso Q (HomologicalComplex.quasiIso _ _) _ _ _ _ i⟩

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]

/-- **Twists commute with inverse images.** -/
theorem nonempty_exponentialTwist_comp_derivedPullback (g : A →ₐ[k] B) (ψ : A) :
    Nonempty (exponentialTwist ψ ⋙ derivedPullback g ≅
      derivedPullback g ⋙ exponentialTwist (g ψ)) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  exact DerivedCategory.nonempty_mapDerivedCategory_comp_iso
    (SemifreeResolution.augmentation (differentialOperators k A))
    SemifreeResolution.isKProjective_complex (SemifreeResolution.quasiIso_augmentation_app _)
    (isInverseImageAlong_derivedPullback g).some (twistInverseImage (S := B) ψ)

end SatakeTheory.CoarseFunctor.Joint

end
