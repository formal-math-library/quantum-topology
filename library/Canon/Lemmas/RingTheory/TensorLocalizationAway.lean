import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of localisations

If `R'` and `S'` are localisations of the algebras `R` and `S` at one element each, then
`R' ⊗ S'` is the localisation of `R ⊗ S` at the tensor product of the two elements.

## Main results

* `Algebra.TensorProduct.isLocalizationAway_map`
-/

noncomputable section

open TensorProduct

namespace Algebra.TensorProduct

variable {k R R' S S' : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

/-- A tensor product of localisations at `g` and `h` is the localisation at `g ⊗ h`. -/
theorem isLocalizationAway_map (φ : R →ₐ[k] R') (ψ : S →ₐ[k] S') (g : R) (h : S)
    (hg : letI := φ.toRingHom.toAlgebra; IsLocalization.Away g R')
    (hh : letI := ψ.toRingHom.toAlgebra; IsLocalization.Away h S') :
    letI := (Algebra.TensorProduct.map φ ψ).toRingHom.toAlgebra
    IsLocalization.Away (g ⊗ₜ[k] h) (R' ⊗[k] S') := by
  let Φ := Algebra.TensorProduct.map φ ψ
  let L := Localization.Away (g ⊗ₜ[k] h)
  let ι : R ⊗[k] S →ₐ[k] L := IsScalarTower.toAlgHom k (R ⊗[k] S) L
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom φ
  have : IsScalarTower k S S' := IsScalarTower.of_algHom ψ
  have hsplit : (g ⊗ₜ[k] (1 : S)) * (1 ⊗ₜ[k] h) = g ⊗ₜ[k] h := by simp
  have hunit : IsUnit (ι (g ⊗ₜ[k] (1 : S)) * ι ((1 : R) ⊗ₜ[k] h)) :=
    ((congrArg ι hsplit.symm).trans (map_mul ι _ _)) ▸
      IsLocalization.Away.algebraMap_isUnit (g ⊗ₜ[k] h)
  let f₁ : R' →ₐ[k] L := IsLocalization.Away.liftAlgHom g
    (f := ι.comp includeLeft) (isUnit_of_mul_isUnit_left hunit)
  let f₂ : S' →ₐ[k] L := IsLocalization.Away.liftAlgHom h
    (f := ι.comp includeRight) (isUnit_of_mul_isUnit_right hunit)
  have hf₁ (r : R) : f₁ (φ r) = ι (r ⊗ₜ 1) :=
    IsLocalization.Away.lift_eq (g := (ι.comp includeLeft).toRingHom) g
      (isUnit_of_mul_isUnit_left hunit) r
  have hf₂ (s : S) : f₂ (ψ s) = ι (1 ⊗ₜ s) :=
    IsLocalization.Away.lift_eq (g := (ι.comp includeRight).toRingHom) h
      (isUnit_of_mul_isUnit_right hunit) s
  let F : R' ⊗[k] S' →ₐ[k] L := productMap f₁ f₂
  have hΦ : IsUnit (Φ (g ⊗ₜ[k] h)) := by
    rw [show Φ (g ⊗ₜ[k] h) = (φ g ⊗ₜ[k] (1 : S')) * ((1 : R') ⊗ₜ[k] ψ h) by simp [Φ]]
    exact ((IsLocalization.Away.algebraMap_isUnit g).map
        (includeLeft : R' →ₐ[k] R' ⊗[k] S')).mul
      ((IsLocalization.Away.algebraMap_isUnit h).map (includeRight : S' →ₐ[k] R' ⊗[k] S'))
  let G : L →ₐ[k] R' ⊗[k] S' := IsLocalization.Away.liftAlgHom (g ⊗ₜ[k] h) (f := Φ) hΦ
  have hG (x : R ⊗[k] S) : G (ι x) = Φ x :=
    IsLocalization.Away.lift_eq (g := Φ.toRingHom) (g ⊗ₜ[k] h) hΦ x
  have hF : F.comp Φ = ι := by
    ext r <;> simp [F, Φ, hf₁, hf₂, includeLeft_apply, includeRight_apply]
  have hFG : F.comp G = AlgHom.id k L := by
    refine IsLocalization.algHom_ext (Submonoid.powers (g ⊗ₜ[k] h)) (AlgHom.ext fun x => ?_)
    exact (congrArg F (hG x)).trans (DFunLike.congr_fun hF x)
  have hGF : G.comp F = AlgHom.id k (R' ⊗[k] S') := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun r => ?_)
      show G (F (φ r ⊗ₜ[k] 1)) = φ r ⊗ₜ[k] 1
      rw [show F (φ r ⊗ₜ[k] (1 : S')) = ι (r ⊗ₜ[k] 1) by simp [F, hf₁], hG]
      simp [Φ]
    · refine IsLocalization.algHom_ext (Submonoid.powers h) (AlgHom.ext fun s => ?_)
      show G (F (1 ⊗ₜ[k] ψ s)) = 1 ⊗ₜ[k] ψ s
      rw [show F ((1 : R') ⊗ₜ[k] ψ s) = ι (1 ⊗ₜ[k] s) by simp [F, hf₂], hG]
      simp [Φ]
  let e : L ≃ₐ[k] R' ⊗[k] S' := AlgEquiv.ofAlgHom G F hGF hFG
  let := Φ.toRingHom.toAlgebra
  let e' : L ≃ₐ[R ⊗[k] S] R' ⊗[k] S' := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) hG
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (g ⊗ₜ[k] h)) e'

end Algebra.TensorProduct
