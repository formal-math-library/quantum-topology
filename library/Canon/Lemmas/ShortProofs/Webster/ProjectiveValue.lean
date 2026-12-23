/-
Left derived functors on C↑ are computed termwise on complexes of projectives.
-/
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.FloerLinks.Webster.DerivedExists

/-!
# Values of derived functors on complexes of projectives

A left derived functor on `C↑` is the termwise functor on complexes of projectives, when the block
has resolutions in `C↑`. In particular a derived tensor product with `P` takes the complex `R` of
projectives to `R ⊗ P`.

## Main results

* `ShortProofs.Webster.nonempty_iso_of_isLeftDerived`: left derived functors.
* `ShortProofs.Webster.nonempty_iso_of_isDerivedTensor`: derived tensor products.
-/

universe u v

open CategoryTheory

namespace ShortProofs.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- A left derived functor agrees with the termwise one on a complex of projectives. -/
theorem nonempty_iso_of_isLeftDerived (h : HasUpperResolutions C Q D ls ν)
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsLeftDerived F hF Φ) {R : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) :
    Nonempty (Φ.obj ((scaledQuasiIso C Q D ls ν).Q.obj R) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj ((termwise F hF).obj R)) := by
  obtain ⟨α, hα⟩ := hΦ
  have := isIso_counit_app h α R hR
  exact ⟨asIso (α.app R)⟩

/-- A derived tensor product with `P` takes a complex of projectives `R` to `R ⊗ P`. -/
theorem nonempty_iso_of_isDerivedTensor (h : HasUpperResolutions C Q D ls ν)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) {R : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) :
    Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj R) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj
        ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj R)) := by
  obtain ⟨_, hK⟩ := hK
  exact nonempty_iso_of_isLeftDerived h hK hR

end ShortProofs.Webster
