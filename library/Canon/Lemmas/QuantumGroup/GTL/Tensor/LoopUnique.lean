/-
The deformed Drinfeld tensor product over the quantum loop algebra is unique.
-/
import Canon.Lemmas.QuantumGroup.GTL.Module
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Mathlib.LinearAlgebra.Contraction

/-!
# Uniqueness of the deformed Drinfeld tensor product of loop modules

Two modules which are `V ⊗_ζ W` carry the same action on `V ⊗ W`, as the formulas fix the
operators of the `φ^±` and of the currents.  An action on `V ⊗ W` that is given by the formulas
makes the space itself `V ⊗_ζ W`.

## Main results

* `QuantumGroup.GTL.isDrinfeldTensor_unique`
* `QuantumGroup.GTL.isDrinfeldTensor_twist`
-/

noncomputable section

open Filter Topology TensorProduct
open scoped ModuleCat Pointwise

namespace QuantumGroup.GTL

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The products of functionals on the factors separate the points of a tensor product. -/
theorem eq_of_dualDistrib_eq {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] {x y : M ⊗[ℂ] N}
    (h : ∀ (φ : Module.Dual ℂ M) (ψ : Module.Dual ℂ N),
      dualDistrib ℂ M N (φ ⊗ₜ ψ) x = dualDistrib ℂ M N (φ ⊗ₜ ψ) y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro χ
  obtain ⟨d, rfl⟩ := (dualDistribEquiv ℂ M N).surjective χ
  induction d with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul φ ψ => exact (map_sub _ x y).trans (sub_eq_zero.2 (h φ ψ))

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U]
  {U' : Type*} [AddCommGroup U'] [Module ℂ U'] [Module (QuantumAffine C q) U']
  [IsScalarTower ℂ (QuantumAffine C q) U']

/-- **Two deformed Drinfeld tensor products carry the same action.** -/
theorem isDrinfeldTensor_unique [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hq : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {ζ : ℂˣ} {t : V ⊗[ℂ] W ≃ₗ[ℂ] U} {t' : V ⊗[ℂ] W ≃ₗ[ℂ] U'}
    (ht : QuantumAffine.IsDrinfeldTensor C q ζ t) (ht' : QuantumAffine.IsDrinfeldTensor C q ζ t')
    (a : QuantumAffine C q) (x : V ⊗[ℂ] W) : t.symm (a • t x) = t'.symm (a • t' x) := by
  set f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
    (t.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ U)
  set g : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
    (t'.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ U')
  have hf : ∀ b y, f b y = t.symm (b • t y) := fun b y => rfl
  have hg : ∀ b y, g b y = t'.symm (b • t' y) := fun b y => rfl
  suffices f = g by simpa only [hf, hg] using LinearMap.congr_fun (AlgHom.congr_fun this a) x
  refine algHom_eq_of_phi hq (fun s i k => TensorProduct.ext' fun v w => ?_)
    (LinearMap.ext fun y => ?_) fun s i m => TensorProduct.ext' fun v w => ?_
  · rw [hf, hg]
    refine eq_of_dualDistrib_eq fun φ ψ => ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · obtain ⟨ε, h₁, h₂⟩ := ((ht.xPlus_apply i k φ ψ v w).and (ht'.xPlus_apply i k φ ψ v w)).exists
      exact h₁.trans h₂.symm
    · obtain ⟨ε, h₁, h₂⟩ :=
        ((ht.xMinus_apply i k φ ψ v w).and (ht'.xMinus_apply i k φ ψ v w)).exists
      exact h₁.trans h₂.symm
  · rw [hf, hg, ht.cHalf_smul, ht'.cHalf_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · rw [hf, hg, ht.phi_apply, ht'.phi_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]

open QuantumAffine in
/-- **An action on `V ⊗ W` given by the formulas is a deformed Drinfeld tensor product.** -/
theorem isDrinfeldTensor_twist {ζ : ℂˣ} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hcV : ∀ v : V, cHalf C q 1 • v = v) (hcW : ∀ w : W, cHalf C q 1 • w = w)
    (hd : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W))
    (D : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W)) (hc : D (cHalf C q 1) = 1)
    (hphi : ∀ (s : ℤˣ) (i : I) (m : ℕ) (v : V) (w : W),
      D (phi C q s i ((s : ℤ) * m)) (v ⊗ₜ w) = ∑ p ∈ Finset.range (m + 1),
        (ζ : ℂ) ^ ((s : ℤ) * p) • (phiOp C q V s i p v ⊗ₜ phiOp C q W s i (m - p) w))
    (hplus : ∀ (i : I) (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ) (D (x C q 1 i k) (v ⊗ₜ w)) =
        (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w +
          ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q W 1 i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
              z ^ k * φ (psiField C q V i (z / ζ) v) *
                ψ (RationalSeries.value (xModeOp C q W 1 i) z w))
    (hminus : ∀ (i : I) (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ) (D (x C q (-1) i k) (v ⊗ₜ w)) =
        φ v * ψ (x C q (-1) i k • w) +
          ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q V (-1) i),
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * p, ε),
              z ^ k * (ζ : ℂ)⁻¹ * φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) *
                ψ (psiField C q W i z w)) :
    QuantumAffine.IsDrinfeldTensor C q ζ (twistEquiv D) where
  finiteDimensional := ⟨inferInstance, inferInstance⟩
  cHalf_smul_factors := ⟨hcV, hcW⟩
  disjoint_poleSet := hd
  cHalf_smul u := by
    refine (twistEquiv D).symm.injective ?_
    obtain ⟨v, rfl⟩ := (twistEquiv D).surjective u
    rw [twistEquiv_symm_smul, hc, Module.End.one_apply, LinearEquiv.symm_apply_apply]
  phi_apply s i m v w := by
    refine (twistEquiv D).symm.injective ?_
    rw [twistEquiv_symm_smul, hphi, LinearEquiv.symm_apply_apply]
  xPlus_apply i k φ ψ v w := by simpa only [twistEquiv_symm_smul] using hplus i k φ ψ v w
  xMinus_apply i k φ ψ v w := by simpa only [twistEquiv_symm_smul] using hminus i k φ ψ v w

end QuantumGroup.GTL
