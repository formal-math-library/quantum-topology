/-
The cointegral of the coend of a unimodular finite tensor category.
-/
import Canon.Lemmas.TensorCat.CoendCointegral
import Canon.Lemmas.TensorCat.RadfordFourth.SerreExistence
import Canon.Lemmas.TensorCat.SocleTopEndo
import Canon.TensorCat.DistinguishedInvertible
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Unimodular categories have cointegrals on the coend

In a finite tensor category over an algebraically closed field with simple unit, let the unit be
the socle of its own projective cover.  Then the cover carries the endomorphism through top and
socle, it extends to the identity functor, and this gives a nonzero morphism from the coend to
the unit that is a cointegral on both sides.

* `TensorCat.hom_cover_eq_smul`: morphisms from a projective cover to its simple object are
  multiples of the covering morphism.
* `TensorCat.mono_of_socle_comp_ne_zero`: the socle is essential.
* `TensorCat.exists_natEndo_of_isDistinguishedInvertible_unit`: the endomorphism of the identity.
* `TensorCat.exists_cointegral_of_isDistinguishedInvertible_unit`: the cointegral.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]

include k in
/-- Every morphism from a projective cover of a simple object to that object is a multiple of the
covering morphism, over an algebraically closed field. -/
theorem hom_cover_eq_smul [IsAlgClosed k] {P S : C} [Simple S] {p : P ⟶ S}
    (hp : IsUniversalProjectiveCover p) (a : P ⟶ S) : ∃ c : k, a = c • p := by
  have := hp.projective
  have := hp.epi
  have : FiniteDimensional k (End P) := IsFiniteAbelian.finiteDimensional_hom (k := k) P P
  have : Nontrivial (End P) := ⟨⟨𝟙 P, 0, fun h => by
    have hP : IsZero P := (IsZero.iff_id_eq_zero P).2 h
    exact Simple.not_isZero S (IsZero.of_epi p hP)⟩⟩
  let h : End P := Projective.factorThru a p
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k h
  refine ⟨c, ?_⟩
  rw [spectrum.mem_iff] at hc
  have hnu : ¬ IsUnit (algebraMap k (End P) c - h) := hc
  have h0 : (algebraMap k (End P) c - h : P ⟶ P) ≫ p = 0 := by
    by_contra hne
    have := epi_of_comp_cover_ne_zero k hp _ hne
    have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom (k := k) P P
    exact hnu ((isUnit_iff_isIso _).2 (isIso_of_epi_of_finiteDimensional_end k _))
  have e : (algebraMap k (End P) c : P ⟶ P) = c • 𝟙 P := Algebra.algebraMap_eq_smul_one c
  rw [Preadditive.sub_comp, sub_eq_zero, e, Linear.smul_comp, Category.id_comp] at h0
  rw [h0]
  exact (Projective.factorThru_comp a p).symm

include k in
/-- A morphism out of an object whose simple subobjects all lie in `j` is a monomorphism when it
does not kill `j`. -/
theorem mono_of_socle_comp_ne_zero [Simple (𝟙_ C)] {P : C} {j : 𝟙_ C ⟶ P}
    (hsoc : ∀ (S : C) (s : S ⟶ P), Simple S → Mono s → ∃ f : S ⟶ 𝟙_ C, f ≫ j = s) {X : C}
    (g : P ⟶ X) (hg : j ≫ g ≠ 0) : Mono g := by
  refine Preadditive.mono_of_cancel_zero g fun {T} x hx => ?_
  by_contra hx0
  have hZ : Abelian.image.ι x ≫ g = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage x), ← Category.assoc, Abelian.image.fac, hx,
      comp_zero]
  have hZ0 : ¬ IsZero (Abelian.image x) := fun h => hx0 (by
    rw [← Abelian.image.fac x, h.eq_of_tgt (Abelian.factorThruImage x) 0, zero_comp])
  have : IsArtinianObject (Abelian.image x) :=
    (IsFiniteAbelian.isFiniteLengthObject (k := k) _).isArtinianObject
  obtain ⟨S, hS⟩ := exists_simple_subobject hZ0
  obtain ⟨v, hv⟩ := hsoc (S : C) (S.arrow ≫ Abelian.image.ι x) hS inferInstance
  have hv0 : v ≠ 0 := fun h => by
    have hm : Mono (v ≫ j) := by rw [hv]; infer_instance
    rw [h, zero_comp] at hm
    exact Simple.not_isZero (S : C) (IsZero.of_mono_zero _ P)
  have := hS
  have : IsIso v := isIso_of_hom_simple hv0
  apply hg
  rw [show j = inv v ≫ S.arrow ≫ Abelian.image.ι x by rw [← hv, IsIso.inv_hom_id_assoc]]
  simp [hZ]

include k in
/-- If the unit is simple and is the socle of its projective cover, then the identity functor has
an endomorphism that is nonzero and whose components are sums of morphisms through the unit. -/
theorem exists_natEndo_of_isDistinguishedInvertible_unit [IsAlgClosed k] [Simple (𝟙_ C)]
    (hD : IsDistinguishedInvertible (𝟙_ C)) :
    ∃ η : 𝟭 C ⟶ 𝟭 C, η ≠ 0 ∧ ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C))
      (b : Fin n → (𝟙_ C ⟶ X)), η.app X = ∑ s, a s ≫ b s := by
  obtain ⟨P, p, hp, j, hjm, hsoc, -⟩ := hD
  have := hp.projective
  have := hp.epi
  have : Injective P := IsFiniteTensorCategory.injective_of_projective k P
  have : ∀ X : C, Module.Finite k (X ⟶ 𝟙_ C) := fun X =>
    IsFiniteAbelian.finiteDimensional_hom (k := k) X _
  have hp0 : p ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    have he := hp.epi
    rw [h] at he
    exact IsZero.of_epi_zero P _)
  obtain ⟨η, hηP, hη⟩ := exists_natEndo_of_socle_top (k := k) hp0 (hom_cover_eq_smul k hp)
    (mono_of_socle_comp_ne_zero k hsoc)
  refine ⟨η, fun h => ?_, hη⟩
  rw [h] at hηP
  have h1 : j = 0 := by
    rw [← cancel_epi p, comp_zero]
    exact hηP.symm
  rw [h1] at hjm
  exact Simple.not_isZero (𝟙_ C) (IsZero.of_mono_zero _ P)

include k in
/-- If the unit is simple and is the socle of its projective cover, then the coend has a nonzero
morphism to the unit that is a cointegral on both sides. -/
theorem exists_cointegral_of_isDistinguishedInvertible_unit [IsAlgClosed k] [Simple (𝟙_ C)]
    [LeftRigidCategory C] (hD : IsDistinguishedInvertible (𝟙_ C)) {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    ∃ ν : F ⟶ 𝟙_ C, ν ≠ 0 ∧ Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ coendUnit (𝟭 C) i ∧
      Δ ≫ F ◁ ν ≫ (ρ_ F).hom = ν ≫ coendUnit (𝟭 C) i := by
  obtain ⟨η, hη0, hη⟩ := exists_natEndo_of_isDistinguishedInvertible_unit k hD
  obtain ⟨ν, hν, hl, hr⟩ := exists_cointegral_of_natEndo hF hΔ η hη
  refine ⟨ν, fun h0 => hη0 ?_, hl, hr⟩
  ext X
  have hX : η.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = 0 := by rw [← hν, h0, comp_zero]
  change η.app X = 0
  have hz : ∀ m : X ⟶ X, m ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = 0 → m = 0 := fun m hm => by
    have h1 : m = (ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫
        (m ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ X ≫ (λ_ X).hom := by
      rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
      simp
    rw [h1, hm]
    simp
  exact hz _ hX

end TensorCat
