import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraIso
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraMonoidal
import Canon.Lemmas.ModularExtension.Mext.CanonicalFermion
import Canon.Lemmas.ModularExtension.Mext.Equivalence
import Canon.Lemmas.ModularExtension.Minimal.SVecPhase
import Canon.Lemmas.TensorCat.DeligneProductDagger
import Canon.Lemmas.TensorCat.SlightlyDegenerate

/-!
# Two minimal extensions of a slightly degenerate category

Let `ι : C ⥤ N` and `ι' : C ⥤ N'` be minimal extensions of a slightly degenerate braided fusion
category over `ℂ`.  In the Deligne product `P` of `N` with the reverse braiding and `N'` the
canonical algebra `L` of `C` is condensable, and the centralizer `K` of `P` in the Drinfeld
centre of the category of `L`-modules is a minimal extension of super vector spaces.  As the
phases of the Frobenius–Perron Gauss sums of `P` and of `K` are inverse to each other, the
quotient of the phases of `N'` and `N` is the braiding invariant of `K`.  So it is a sixteenth
root of unity, and if it is `1` the boson of `K` gives an equivalence of extensions.

* `TensorCat.IsMinimalExtension.exists_gaussPhase_eq_mul_and`: the quotient of the
  phases.
* `TensorCat.IsMinimalExtension.isEquivalentExtension_of_gaussPhase_eq`: two minimal extensions
  with the same phase are equivalent.
-/

universe u u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace IsMinimalExtension

attribute [local instance] matCompletionLinear

open DeligneProduct

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  {N : Type u₁} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {N' : Type u₂} [Category.{0} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N'] [IsFusion ℂ N']
  {ι : C ⥤ N} [ι.Braided] {ι' : C ⥤ N'} [ι'.Braided]

/-- The quotient of the phases of two minimal extensions is a sixteenth root of unity, and if it
is `1` the extensions are equivalent. -/
theorem exists_gaussPhase_eq_mul_and (hC : IsSlightlyDegenerate ℂ C)
    (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι') :
    ∃ ξ : ℂ, ξ ^ 16 = 1 ∧ gaussPhase N' = ξ * gaussPhase N ∧
      (ξ = 1 → IsEquivalentExtension ι ι') := by
  obtain ⟨ψ, hψm, -, hβψ, ⟨eψ⟩, -, hψ'⟩ := hC.exists_simple_fermion
  have hψ : ∀ c : C, Simple c → mugerCenter C c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ ψ) :=
    fun c hc hm => hψ' c hm hc
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι'.additive
  have := hι'.linear
  have := hι'.full
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := N)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := N)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := N')
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := N')
  let _ : RightRigidCategory N := (IsMultitensor.rigidCategory ℂ N).toRightRigidCategory
  let _ : RightRigidCategory N' := (IsMultitensor.rigidCategory ℂ N').toRightRigidCategory
  -- the product `P` of `N` with the reverse braiding and `N'`
  have hNr : IsFusion ℂ (RevBraided N) := inferInstanceAs (IsFusion ℂ N)
  let _ := DeligneProduct.isFusion (RevBraided N) N'
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := DeligneProduct ℂ (RevBraided N) N')
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ (RevBraided N) N')
  let _ : RigidCategory (DeligneProduct ℂ (RevBraided N) N') :=
    IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ (RevBraided N) N')
  have hT := isDeligneProduct_box ℂ (RevBraided N) N'
  have hb := isProdBraided_box ℂ (RevBraided N) N'
  have : Fact (IsDeligneProduct ℂ (box ℂ (RevBraided N) N')) := ⟨hT⟩
  have : Fact (IsProdBraided (box ℂ (RevBraided N) N')) := ⟨hb⟩
  have hM : HasTrivialMugerCenter (DeligneProduct ℂ (RevBraided N) N') :=
    DeligneProduct.hasTrivialMugerCenter
      (RevBraided.hasTrivialMugerCenter_iff.2 hι.hasTrivialMugerCenter)
      hι'.hasTrivialMugerCenter
  -- the canonical algebra of `C` in `P`
  have hL := canonicalAlgebra.isCondensable ι ι' (box ℂ (RevBraided N) N')
  have := canonicalAlgebra.full_fstFunctor_comp_free ι ι' (box ℂ (RevBraided N) N')
  have := canonicalAlgebra.faithful_fstFunctor_comp_free ι ι' (box ℂ (RevBraided N) N')
  have := canonicalAlgebra.full_sndFunctor_comp_free ι ι' (box ℂ (RevBraided N) N')
  have := canonicalAlgebra.faithful_sndFunctor_comp_free ι ι' (box ℂ (RevBraided N) N')
  have hfull : (RevBraided.toRev ι ⋙ fstFunctor (box ℂ (RevBraided N) N') ⋙
      ProjMod.free (canonicalAlgebra ι ι' (box ℂ (RevBraided N) N'))).Full :=
    inferInstance
  have hκ : NatTrans.IsMonoidal
      (canonicalAlgebra.freeIso ι ι' (box ℂ (RevBraided N) N')).hom := inferInstance
  -- the centralizer of `P`, its fermion and its invariant
  have hc : ∀ d : Discrete PUnit.{1}, Centralize
      ((Functor.fromPUnit ((fstFunctor (box ℂ (RevBraided N) N')).obj
        ((RevBraided.toRev ι).obj ψ))).obj d)
      (canonicalAlgebra ι ι' (box ℂ (RevBraided N) N')) :=
    fun _ => canonicalAlgebra.centralize_fstFunctor ι ι' _ hb hψm
  have hG := ProjMod.centralizer_essImage_centralRev _ hc ⟨PUnit.unit⟩
  obtain ⟨-, hK, -⟩ := ProjMod.factorization_central ℂ hM hL
  obtain ⟨j, hj, hmin, ⟨i⟩⟩ := canonicalAlgebra.exists_isMinimalExtension ι ι'
    (box ℂ (RevBraided N) N') hM hι hι' hL hfull
    (fun b => (canonicalAlgebra.freeIso ι ι' (box ℂ (RevBraided N) N')).app b)
    eψ hβψ hψ hG (Iso.refl _)
  obtain ⟨ξ, hξ⟩ := hmin.exists_isInvariant
  have hξ0 : ξ ≠ 0 := fun h0 => by
    have := hmin.pow_sixteen_of_isInvariant hξ
    rw [h0] at this
    norm_num at this
  refine ⟨ξ, hmin.pow_sixteen_of_isInvariant hξ, ?_, fun h1 => ?_⟩
  · have h := gaussPhase_mul_centralizer_central hM hL
    rw [hmin.gaussPhase_eq_inv hξ, hT.gaussPhase_eq_mul hb] at h
    have hrev := gaussPhase_revBraided_mul hι.hasTrivialMugerCenter
    linear_combination (ξ * gaussPhase N) * h +
      (-gaussPhase N' : ℂ) * hrev +
      (-(gaussPhase (RevBraided N) * gaussPhase N * gaussPhase N') : ℂ) * (inv_mul_cancel₀ hξ0)
  · subst h1
    obtain ⟨e, -, hodd, hβ, ⟨t⟩⟩ := hmin.exists_boson_of_isInvariant_one hξ
    exact isEquivalentExtension_of_boson_centralizer_central ι ι' hι hι'
      (box ℂ (RevBraided N) N') hT hb
      (canonicalAlgebra.freeIso ι ι' (box ℂ (RevBraided N) N')) hκ eψ hψ _ (Iso.refl _) hG
      e.obj e.property ((centralizer _).ι.mapIso t) (congrArg (·.hom) hβ)
      (DrinfeldCenter.doubleBraiding_eq_neg_of_isOdd _ i hodd)

/-- **Two minimal extensions of a slightly degenerate category with the same phase are
equivalent.** -/
theorem isEquivalentExtension_of_gaussPhase_eq (hC : IsSlightlyDegenerate ℂ C)
    (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (h : gaussPhase N = gaussPhase N') : IsEquivalentExtension ι ι' := by
  obtain ⟨ξ, -, hξ, he⟩ := exists_gaussPhase_eq_mul_and hC hι hι'
  refine he ((mul_eq_right₀ (gaussPhase_ne_zero hι.hasTrivialMugerCenter)).1 ?_)
  rw [← hξ, h]

end IsMinimalExtension

end TensorCat
