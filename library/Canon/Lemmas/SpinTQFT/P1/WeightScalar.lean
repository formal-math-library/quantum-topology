/-
The weights act on a spin theory by the powers of one number.
-/
import Canon.Lemmas.FurtherTheory.SpinWeight
import Canon.Lemmas.SpinTQFT.P1.FromWeights

/-!
# Weights act by the powers of one number

* `BordismB.SpinExtendedTQFT.exists_isWeightScalar`.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB.SpinExtendedTQFT

/-- **The weights act by the powers of one number**: the disjoint unions of `(W, n)` with the empty
cylinder of weight `m` and of `(W, n + m)` with that of weight `0` are one spin bordism. -/
theorem exists_isWeightScalar (Z : SpinExtendedTQFT) :
    ∃ lam : ℂ, lam ≠ 0 ∧ Z.IsWeightScalar lam := by
  obtain ⟨E₀, hE₀, hid⟩ := Z.map_cylinder ExtendedSpinSurface.empty
  let E : ℤ → ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty :=
    ExtendedSpinBordism.ofSpinBordism E₀.toSpinBordism
  let k : ℤ → ℂ := fun m => Z.unit (Z.map (E m) (Z.unit.symm 1))
  have hk : ∀ m, Z.map (E m) (Z.unit.symm 1) = k m • Z.unit.symm 1 := fun m => by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have hk₀ : k 0 = 1 := by
    have : E 0 = E₀ := by
      obtain ⟨⟨_, _⟩, _, _, _⟩ := E₀
      cases hE₀.1
      rfl
    simp only [k]
    rw [this, hid, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have key : ∀ {S T : ExtendedSpinSurface} (W : SpinBordism S.toSpinSurface T.toSpinSurface)
      (n m : ℤ), Z.map (ExtendedSpinBordism.ofSpinBordism W (n + m)) =
        k m • Z.map (ExtendedSpinBordism.ofSpinBordism W n) := by
    intro S T W n m
    obtain ⟨σ₀, h₀⟩ := FurtherTheory.SpinWeight.exists_isSum S ExtendedSpinSurface.empty
    obtain ⟨σ₁, h₁⟩ := FurtherTheory.SpinWeight.exists_isSum T ExtendedSpinSurface.empty
    let F : ℤ → ExtendedSpinBordism S T := ExtendedSpinBordism.ofSpinBordism W
    obtain ⟨q, hin, hout, hl, hr⟩ := FurtherTheory.SpinWeight.exists_sum (F n) (E m) h₀ h₁
    let U : ℤ → ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩ := fun l =>
      ⟨⟨W.toBordismB.sum E₀.toExtendedBordismB.toBordismB, l⟩, q, hin, hout⟩
    refine LinearMap.ext fun x => ?_
    have a : Z.map (U (n + m)) (Z.tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] Z.unit.symm 1)) =
        Z.tensor _ _ σ₁ h₁ (Z.map (F n) x ⊗ₜ[ℂ] Z.map (E m) (Z.unit.symm 1)) :=
      Z.map_sum (F n) (E m) σ₀ h₀ σ₁ h₁ q hin hout hl hr x _
    have b : Z.map (U (n + m + 0)) (Z.tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] Z.unit.symm 1)) =
        Z.tensor _ _ σ₁ h₁ (Z.map (F (n + m)) x ⊗ₜ[ℂ] Z.map (E 0) (Z.unit.symm 1)) :=
      Z.map_sum (F (n + m)) (E 0) σ₀ h₀ σ₁ h₁ q hin hout hl hr x _
    rw [add_zero] at b
    rw [hk, TensorProduct.tmul_smul] at a
    rw [hk, hk₀, one_smul] at b
    have := congrArg (TensorProduct.rid ℂ (Z.space T) ∘
      TensorProduct.map LinearMap.id Z.unit.toLinearMap)
      ((Z.tensor _ _ σ₁ h₁).injective (b.symm.trans a))
    simpa [F] using this
  have hadd : ∀ a b, k (a + b) = k b * k a := fun a b =>
    (congrArg (fun f => Z.unit (f (Z.unit.symm 1))) (key (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E₀.toSpinBordism a b)).trans (map_smul Z.unit _ _)
  have h1 : k 1 ≠ 0 := fun h => by
    have := hadd (-1) 1
    rw [neg_add_cancel, hk₀, h, zero_mul] at this
    exact one_ne_zero this
  refine ⟨k 1, h1, fun S T W n => ?_⟩
  have hn : k n = k 1 ^ n := by
    induction n using Int.induction_on with
    | zero => rw [hk₀, zpow_zero]
    | succ i ih => rw [hadd, ih, zpow_add_one₀ h1, mul_comm]
    | pred i ih =>
      have := hadd (-(i : ℤ) - 1) 1
      rw [sub_add_cancel, ih] at this
      rw [zpow_sub_one₀ h1, this]
      field_simp
  rw [← hn, ← key, zero_add]

end BordismB.SpinExtendedTQFT
