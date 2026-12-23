import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Comparison
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.TwoOfThree
import Mathlib.RingTheory.Flat.Basic

/-!
# The comparison map in short exact sequences

Let a Lie–Rinehart ring `L` act on `S`, on a flat `S`-algebra `C` and on `S`-modules `N`.  The
comparison map of polynomials with coefficients in `N` and in `C ⊗ N` is natural in `N` and gives a
map of short exact sequences for each short exact sequence of modules `N`.  So on the cohomology of
forms it is an isomorphism for all three modules if it is so for two of them.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.formsComparison`: the map on forms.
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.quasiIso_formsComparison_left`
* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.quasiIso_formsComparison_middle`
-/

universe u v w

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension

section Exact

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] {ι : Type*} (c : ι → oneCocycles A L S) {N N' N'' : Type*} [AddCommGroup N]
  [AddCommGroup N'] [AddCommGroup N''] {f : N →+ N'} {g : N' →+ N''}

theorem injective_map (hf : Function.Injective f) : Function.Injective (map c f) :=
  Finsupp.mapRange_injective _ (map_zero f) hf

theorem surjective_map (hf : Function.Surjective f) : Function.Surjective (map c f) :=
  Finsupp.mapRange_surjective _ (map_zero f) hf

theorem exact_map (h : Function.Exact f g) : Function.Exact (map c f) (map c g) := by
  intro p
  refine ⟨fun hp => ?_, ?_⟩
  · choose n hn using fun m => (h (coeff m p)).1 (congrArg (coeff m) hp)
    refine ⟨∑ m ∈ Finsupp.support p, monomial c m (n m), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => (map_monomial f m (n m)).trans
      (congrArg (monomial c m) (hn m))).trans (Finsupp.sum_single p)
  · rintro ⟨p, rfl⟩
    exact ext fun m => h.apply_apply_eq_zero (coeff m p)

end Exact

section Linear

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Algebra A S]
  [LieRingModule L S] {ι : Type*} (c : ι → oneCocycles A L S) {N N' : Type*} [AddCommGroup N]
  [Module A N] [Module S N] [IsScalarTower A S N] [AddCommGroup N'] [Module A N'] [Module S N']
  [IsScalarTower A S N'] (f : N →ₗ[S] N')

/-- A linear map applied to the coefficients. -/
def linearMap : PolynomialExtension c N →ₗ[A] PolynomialExtension c N' where
  toFun := map c f.toAddMonoidHom
  map_add' := map_add _
  map_smul' a p := ext fun m => (f.restrictScalars A).map_smul a (coeff m p)

variable [Fintype ι] [LieRingModule L N] [IsEquivariantModule S L N] [LieRingModule L N']
  [IsEquivariantModule S L N']

theorem isHorizontal_linearMap {Λ : Type*} [Ring Λ] [Module Λ N] [Module Λ N']
    (hf : IsHorizontal Λ L f) : IsHorizontal Λ L (linearMap c f) where
  map_lie := map_lie hf.map_lie f.map_smul
  map_smul r p := ext fun m => hf.map_smul r (coeff m p)

end Linear

section Natural

open TensorProduct.AlgebraTensorModule (lTensor)

variable {A L S C : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Algebra A S]
  [LieRingModule L S] [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C]
  [LieRingModule L C] {ι κ : Type*} (c : ι → oneCocycles A L S) (y : ι → C)
  (l : κ → oneCocycles A L C) {N N' : Type*} [AddCommGroup N] [Module A N] [Module S N]
  [IsScalarTower A S N] [AddCommGroup N'] [Module A N'] [Module S N'] [IsScalarTower A S N']

/-- The comparison map is natural. -/
theorem comparison_linearMap (f : N →ₗ[S] N') (p : PolynomialExtension c N) :
    comparison c y l N' (linearMap c f p) = linearMap l (lTensor C C f) (comparison c y l N p) :=
  (congrArg (monomial l 0) (value_map c y f p)).trans
    (map_monomial (lTensor C C f).toAddMonoidHom 0 (value c y N p)).symm

end Natural

section Comparison

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {S C : Type w} [CommRing S] [Algebra A S] [LieRingModule L S]
  [CommRing C] [Algebra A C] [Algebra S C] [IsScalarTower A S C] [LieRingModule L C]
  [IsEquivariantModule S L C] {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → oneCocycles A L S)
  (y : ι → C) (l : κ → oneCocycles A L C) {N₁ N₂ N₃ : Type w}
  [AddCommGroup N₁] [Module A N₁] [Module S N₁] [IsScalarTower A S N₁] [LieRingModule L N₁]
  [IsEquivariantModule S L N₁] [IsFlatConnection A L N₁]
  [AddCommGroup N₂] [Module A N₂] [Module S N₂] [IsScalarTower A S N₂] [LieRingModule L N₂]
  [IsEquivariantModule S L N₂] [IsFlatConnection A L N₂]
  [AddCommGroup N₃] [Module A N₃] [Module S N₃] [IsScalarTower A S N₃] [LieRingModule L N₃]
  [IsEquivariantModule S L N₃] [IsFlatConnection A L N₃]
  {f : N₁ →ₗ[S] N₂} {g : N₂ →ₗ[S] N₃}

open TensorProduct.AlgebraTensorModule (lTensor)

variable (C) in
theorem isHorizontal_lTensor (hf : IsHorizontal ℤ L f) : IsHorizontal ℤ L (lTensor C C f) where
  map_lie x t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp [hf.map_lie]
    | add t t' h h' => simp only [lie_add, map_add, h, h']
  map_smul r t := map_zsmul _ r t

variable [IsEquivariantModule C L C] [IsFlatConnection A L C]
  (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x))

variable (N₁) in
/-- The comparison map on forms. -/
def formsComparison : formsComplex A ℤ L (PolynomialExtension c N₁) ⟶
    formsComplex A ℤ L (PolynomialExtension l (C ⊗[S] N₁)) :=
  formsMap (isHorizontal_comparison c y l hy fun r a n => (TensorProduct.tmul_smul r a n).symm)

theorem formsComparison_naturality (hf : IsHorizontal ℤ L f) :
    formsComparison c y l N₁ hy ≫ formsMap (A := A)
      (isHorizontal_linearMap l _ (isHorizontal_lTensor C hf)) =
        formsMap (A := A) (isHorizontal_linearMap c f hf) ≫ formsComparison c y l N₂ hy :=
  (formsMap_comp _ _).symm.trans ((formsMap_congr _ _ fun p =>
    (comparison_linearMap c y l f p).symm).trans (formsMap_comp _ _))

variable [Module.Finite A L] [Module.Free A L] [Module.Flat S C] (hf : IsHorizontal ℤ L f)
  (hg : IsHorizontal ℤ L g) (hinj : Function.Injective f) (h : Function.Exact f g)
  (hsurj : Function.Surjective g)

include hf hg hinj h hsurj

/-- The comparison map as a map of short exact sequences. -/
theorem exists_shortExact_comparison :
    ∃ (T T' : ShortComplex (CochainComplex (ModuleCat.{max v w} ℤ) ℕ)) (φ : T ⟶ T'),
      T.ShortExact ∧ T'.ShortExact ∧ (QuasiIso φ.τ₁ ↔ QuasiIso (formsComparison c y l N₁ hy)) ∧
        (QuasiIso φ.τ₂ ↔ QuasiIso (formsComparison c y l N₂ hy)) ∧
          (QuasiIso φ.τ₃ ↔ QuasiIso (formsComparison c y l N₃ hy)) :=
  ⟨formsShortComplex (A := A) (isHorizontal_linearMap c f hf) (isHorizontal_linearMap c g hg)
      (exact_map c h),
    formsShortComplex (A := A) (isHorizontal_linearMap l _ (isHorizontal_lTensor C hf))
      (isHorizontal_linearMap l _ (isHorizontal_lTensor C hg))
      (exact_map l (lTensor_exact C h hsurj)),
    ⟨formsComparison c y l N₁ hy, formsComparison c y l N₂ hy, formsComparison c y l N₃ hy,
      formsComparison_naturality c y l hy hf, formsComparison_naturality c y l hy hg⟩,
    shortExact_forms _ _ _ (injective_map c hinj) (surjective_map c hsurj),
    shortExact_forms _ _ _ (injective_map l
      (Module.Flat.lTensor_preserves_injective_linearMap f hinj))
      (surjective_map l (LinearMap.lTensor_surjective C hsurj)), Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- If the comparison map is a quasi-isomorphism for the last two modules of a short exact sequence,
it is one for the first. -/
theorem quasiIso_formsComparison_left (h₂ : QuasiIso (formsComparison c y l N₂ hy))
    (h₃ : QuasiIso (formsComparison c y l N₃ hy)) : QuasiIso (formsComparison c y l N₁ hy) := by
  obtain ⟨T, T', φ, hT, hT', e₁, e₂, e₃⟩ :=
    exists_shortExact_comparison c y l hy hf hg hinj h hsurj
  exact e₁.1 (quasiIso_τ₁ φ hT hT' (e₂.2 h₂) (e₃.2 h₃))

/-- If the comparison map is a quasi-isomorphism for the outer modules of a short exact sequence, it
is one for the middle module. -/
theorem quasiIso_formsComparison_middle (h₁ : QuasiIso (formsComparison c y l N₁ hy))
    (h₃ : QuasiIso (formsComparison c y l N₃ hy)) : QuasiIso (formsComparison c y l N₂ hy) := by
  obtain ⟨T, T', φ, hT, hT', e₁, e₂, e₃⟩ :=
    exists_shortExact_comparison c y l hy hf hg hinj h hsurj
  exact e₂.1 (quasiIso_τ₂ φ hT hT' (e₁.2 h₁) (e₃.2 h₃))

end Comparison

end SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension
