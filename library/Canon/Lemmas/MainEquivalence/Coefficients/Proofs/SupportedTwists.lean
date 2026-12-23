import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedAffineSpace
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineSupports
import Canon.Lemmas.SatakeTheory.Existence.Gluing.LocalObjects

/-!
# Twists by functions that vanish on the support

Let a complex of modules over the operators of a smooth affine scheme live on a smooth closed
subscheme.  By Kashiwara's theorem it is seen there, so the twist by the exponential of a function
that vanishes on the subscheme does not change it.

## Main definitions and results

* `SatakeTheory.MainEquivalence.supportedComplexes`: complexes on the zeros of an ideal.
* `SatakeTheory.MainEquivalence.supportedOn_complexCrystal_iff`: their crystals.
* `SatakeTheory.MainEquivalence.bijective_derivedPullback_map`: maps out of them.
* `SatakeTheory.MainEquivalence.nonempty_exponentialTwist_iso_of_support`: their twists.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Crystals on the zeros of the unit ideal are zero. -/
theorem isZero_of_supportedOn_top [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
    {M : AffineCrystals k A} (hM : supportedOn ⊤ M) : IsZero M :=
  isZero_iff_zeroOver_univ.2 fun y _ => hM y fun p _ h =>
    p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h trivial))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

/-- Complexes of modules over the operators that are supported on the zeros of an ideal. -/
def supportedComplexes (I : Ideal A) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :=
  fun K => ∀ a ∈ I, IsZero ((derivedPullback
    (IsScalarTower.toAlgHom k A (Localization.Away a))).obj K)

attribute [local instance] smooth_away

/-- Inverse images of complexes on the zeros of an ideal are zero off these zeros. -/
theorem isZero_derivedPullback_of_map_eq_top {I : Ideal A}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : supportedComplexes I K) {φ : A →ₐ[k] B} (hφ : I.map φ = ⊤) :
    IsZero ((derivedPullback φ).obj K) := by
  refine isZero_of_forall_derivedPullback (A := .of k B) fun p => ?_
  obtain ⟨a, ha, hp⟩ : ∃ a ∈ I, φ a ∉ p.asIdeal := by
    by_contra! h
    exact p.2.ne_top (top_le_iff.1 (hφ.symm.trans_le (Ideal.map_le_iff_le_comap.2 h)))
  let g := IsScalarTower.toAlgHom k B (Localization.Away (φ a))
  obtain ⟨e⟩ := nonempty_derivedPullback_square (f := φ) (g := g)
    (f' := IsScalarTower.toAlgHom k A (Localization.Away a)) (g' := Localization.awayMapₐ φ a)
    (by ext x; simp [g, IsLocalization.Away.map])
  exact ⟨.of k (Localization.Away (φ a)), smooth_away _, CommAlgCat.ofHom g,
    RingHom.smooth_algebraMap.2 (.of_isLocalization_Away (φ a)),
    (PrimeSpectrum.localization_away_comap_range (Localization.Away (φ a)) (φ a)).symm ▸ hp,
    ((derivedPullback _).map_isZero (hK a ha)).of_iso (e.app K)⟩

variable [CharZero k]

/-- **The crystals of complexes on the zeros of an ideal** are those on these zeros. -/
theorem supportedOn_complexCrystal_iff {I : Ideal A}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} :
    supportedOn I ((complexCrystal k A).obj K) ↔ supportedComplexes I K := by
  refine ⟨fun h a ha => ?_, fun hK => supportedOn_of_smooth fun C φ hφ hI => ?_⟩
  · let φ := IsScalarTower.toAlgHom k A (Localization.Away a)
    have h₁ : I.map φ = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ ha)
      (IsLocalization.Away.algebraMap_isUnit a)
    exact ((complexCrystal k _).inv.map_isZero ((isZero_of_supportedOn_top
      (h₁ ▸ supportedOn_algHomPullback h φ)).of_iso ((derivedPullbackCompModuleCrystal φ).app
        K))).of_iso ((complexCrystal k _).asEquivalence.unitIso.app _)
  · have : Algebra.Smooth k C := by
      rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap φ]
      exact (RingHom.smooth_algebraMap.2 inferInstance).comp hφ
    exact ((complexCrystal k C).map_isZero (isZero_derivedPullback_of_map_eq_top hK hI)).of_iso
      ((derivedPullbackCompModuleCrystal φ).symm.app K)

variable {i : A →ₐ[k] B} (hi : Function.Surjective i)

include hi

/-- **Maps out of a complex on a closed subscheme** are seen there. -/
theorem bijective_derivedPullback_map
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : supportedComplexes (RingHom.ker i) K)
    (N : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :
    Function.Bijective ((derivedPullback i).map : (K ⟶ N) → _) :=
  bijective_map_of_functors (derivedPullbackCompModuleCrystal i)
    (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (complexCrystal k A)) _ _)
    (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (complexCrystal k B)) _ _)
    (bijective_algHomPullback_map_of_supportedOn hi rfl (supportedOn_complexCrystal_iff.2 hK) _)

/-- **Twists by functions that vanish on the support** do not change complexes. -/
theorem nonempty_exponentialTwist_iso_of_support {ψ : A} (hψ : i ψ = 0) :
    Nonempty ((supportedComplexes (k := k) (RingHom.ker i)).ι ⋙ exponentialTwist ψ ≅
      (supportedComplexes (RingHom.ker i)).ι) := by
  let S := supportedComplexes (k := k) (RingHom.ker i)
  have hS (K : S.FullSubcategory) : S ((S.ι ⋙ exponentialTwist ψ).obj K) := fun a ha => by
    obtain ⟨e⟩ := nonempty_exponentialTwist_comp_derivedPullback
      (IsScalarTower.toAlgHom k A (Localization.Away a)) ψ
    exact ((exponentialTwist _).map_isZero (K.2 a ha)).of_iso (e.app K.1)
  let H := S.ι ⋙ derivedPullback i
  have h (K N : S.FullSubcategory) : Function.Bijective (H.map : (K ⟶ N) → _) :=
    (bijective_derivedPullback_map hi K.2 N.1).comp S.fullyFaithfulι.homEquiv.bijective
  have : H.Full := ⟨fun f => (h _ _).2 f⟩
  have : H.Faithful := ⟨fun hf => (h _ _).1 hf⟩
  obtain ⟨e⟩ := nonempty_exponentialTwist_comp_derivedPullback i ψ
  obtain ⟨e'⟩ := nonempty_exponentialTwist_const_iso (k := k) B 0
  rw [map_zero, ← hψ] at e'
  exact ⟨Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight (F := S.lift _ hS) (G := 𝟭 _) H
    (Functor.isoWhiskerLeft S.ι (e ≪≫ Functor.isoWhiskerLeft _ e'))) S.ι⟩

end SatakeTheory.MainEquivalence
