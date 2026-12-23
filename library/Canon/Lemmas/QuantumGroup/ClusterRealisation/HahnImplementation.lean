import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap
import Canon.Lemmas.QuantumGroup.ClusterRealisation.MutationStep
import Canon.Lemmas.QuantumTorus.FractionField
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Automorphisms of a quantum torus as conjugations over its completion

An automorphism of a quantum torus seldom extends to the completion along a grading, as it need
not keep degrees. It is still the conjugation by an invertible element in an algebra containing
the completion: the completion lies in the Hahn series over the skew field of fractions, in
which every non-zero element of the torus is invertible, so that these series are a vector space
over the skew field of fractions and have a bijection semilinear for the automorphism.

## Main results

* `isUnit_of_ne_zero`: non-zero Hahn series over a division ring in one variable are invertible.
* `exists_semilinear_addEquiv`: semilinear bijections of a ring over a division ring.
* `exists_conjugation_extends`: the extension of the completion.
-/

open Skein
open scoped nonZeroDivisors

namespace QuasiRFactorisation

/-- A non-zero Hahn series in one variable over a division ring is invertible. -/
theorem isUnit_of_ne_zero {A : Type*} [DivisionRing A] {x : HahnSeries ℤ A} (hx : x ≠ 0) :
    IsUnit x := by
  rw [← LaurentSeries.single_order_mul_powerSeriesPart x]
  refine IsUnit.mul ⟨⟨HahnSeries.single x.order 1, HahnSeries.single (-x.order) 1, ?_, ?_⟩,
    rfl⟩ (IsUnit.map _ ?_)
  · rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one]
  · rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]
  set y := LaurentSeries.powerSeriesPart x with hy
  have h0 : PowerSeries.constantCoeff y ≠ 0 := by
    rw [hy, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.2 hx
  exact ⟨⟨y, PowerSeries.invOfUnit y (Units.mk0 _ h0),
    PowerSeries.mul_invOfUnit y (Units.mk0 _ h0) rfl,
    PowerSeries.invOfUnit_mul y (Units.mk0 _ h0) rfl⟩, rfl⟩

/-- A ring over a division ring has, for every automorphism of the latter, a semilinear
bijection. -/
theorem exists_semilinear_addEquiv {F A : Type*} [DivisionRing F] [Ring A] (ρ : F →+* A)
    (σ : F ≃+* F) : ∃ R : A ≃+ A, ∀ f x, R (ρ f * x) = ρ (σ f) * R x := by
  let : Module F A := Module.compHom A ρ
  let b := Module.Basis.ofVectorSpace F A
  refine ⟨b.repr.toAddEquiv.trans
    ((Finsupp.mapRange.addEquiv σ.toAddEquiv).trans b.repr.symm.toAddEquiv), fun f x => ?_⟩
  show b.repr.symm (Finsupp.mapRange.addEquiv σ.toAddEquiv (b.repr (f • x))) =
    σ f • b.repr.symm (Finsupp.mapRange.addEquiv σ.toAddEquiv (b.repr x))
  rw [← map_smul b.repr.symm, map_smul]
  congr 1
  ext i
  simp

universe u

variable {k : Type u} [Field k] {t : kˣ} {Λ : Type} [AddCommGroup Λ] [UniqueSums Λ]
  (ω : Λ →+ Λ →+ ℤ) (φ : Λ →+ ℤ)

/-- The completion of a quantum torus lies in an algebra in which a given automorphism of the
quantum torus is the conjugation by an invertible element. -/
theorem exists_conjugation_extends (σ : QuantumTorus k t ω ≃ₐ[k] QuantumTorus k t ω) :
    ∃ (S : Type u) (_ : Ring S) (_ : Algebra k S)
      (j : HahnSeries ℤ (QuantumTorus k t ω) →ₐ[k] S) (R₀ : Sˣ),
      Function.Injective j ∧ ∀ x : QuantumTorus k t ω,
        (R₀ : S) * j (torusToHahn t ω φ x) = j (torusToHahn t ω φ (σ x)) * R₀ := by
  let F := QuantumTorus.FractionField k t ω
  let W := HahnSeries ℤ F
  let ι : QuantumTorus k t ω →ₐ[k] F := QuantumTorus.toFractionField t ω
  let incl : HahnSeries ℤ (QuantumTorus k t ω) →ₐ[k] W :=
    { hahnMapRingHom ι.toRingHom with
      commutes' := fun c => HahnSeries.ext (funext fun m => by
        show ι ((algebraMap k (HahnSeries ℤ (QuantumTorus k t ω)) c).coeff m) =
          (algebraMap k (HahnSeries ℤ F) c).coeff m
        simp only [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
        split
        · exact ι.commutes c
        · exact map_zero ι) }
  have hincl : Function.Injective incl := fun x y h => HahnSeries.ext (funext fun m =>
    QuantumTorus.toFractionField_injective (congrArg (fun z => z.coeff m) h))
  let g : QuantumTorus k t ω →ₐ[k] W := incl.comp (torusToHahn t ω φ)
  have hg : Function.Injective g := hincl.comp torusToHahn_injective
  have hu : ∀ x : (QuantumTorus k t ω)⁰, IsUnit (g x) := fun x => isUnit_of_ne_zero
    ((map_ne_zero_iff _ hg).2 (nonZeroDivisors.coe_ne_zero x))
  let fS : (QuantumTorus k t ω)⁰ →* Wˣ :=
    IsUnit.liftRight ((g : QuantumTorus k t ω →* W).comp (QuantumTorus k t ω)⁰.subtype) hu
  let ρ : F →+* W := OreLocalization.universalHom g.toRingHom fS fun x => rfl
  have hρ : ∀ x, ρ (ι x) = g x := fun x => OreLocalization.universalHom_commutes _ _ _
  obtain ⟨R, hR⟩ :=
    exists_semilinear_addEquiv ρ (QuantumTorus.FractionField.congr σ).toRingEquiv
  have hlin : ∀ (c : k) (w : W), R (c • w) = c • R w := fun c w => by
    have hc := hR (ι (algebraMap k _ c)) w
    change R (ρ _ * w) = ρ (QuantumTorus.FractionField.congr σ
      (QuantumTorus.toFractionField t ω _)) * R w at hc
    rwa [QuantumTorus.FractionField.congr_toFractionField, σ.commutes, hρ, g.commutes,
      ← Algebra.smul_def, ← Algebra.smul_def] at hc
  let R₀ : W ≃ₗ[k] W := { R with map_smul' := hlin }
  refine ⟨Module.End k W, inferInstance, inferInstance, (Algebra.lmul k W).comp incl,
    LinearMap.GeneralLinearGroup.ofLinearEquiv R₀, ?_, fun x => LinearMap.ext fun w => ?_⟩
  · refine fun x y h => hincl ?_
    simpa using LinearMap.congr_fun h 1
  · show R (g x * w) = g (σ x) * R w
    rw [← hρ, ← hρ (σ x), hR]
    exact congrArg (fun z => ρ z * R w) (QuantumTorus.FractionField.congr_toFractionField σ x)

end QuasiRFactorisation
