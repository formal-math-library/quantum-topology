/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPair
import Canon.Lemmas.OblomkovRozansky.PushResolution
import Canon.Lemmas.OblomkovRozansky.StabilisationResolution

/-!
# From the fibre product to the graph closure of a crossing

A resolution of the forms on the fibre product with a crossing fixed by the torus of the middle
copy becomes, by erasing `Y₂` and passing through the pair `[[0, f], [p, 0]]` on the fibre, one of
the fixed forms on the part of the fibre on the graph closure, twisted by the character of the
second copy of the pair.

## Main results

* `OblomkovRozansky.isResolvedBy_dualLocus`.
* `OblomkovRozansky.exists_isResolvedBy_equationLocus`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization
open MatrixFactorization.BorelSpace (intertwinesUpTo_locusOperator_zero eq_locusOperator_zero)

namespace OblomkovRozansky

variable {n : ℕ} {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  {j : Fin (n - 1)} {C : MixedFactorization (configurationSpace n 2) (potential n)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V}

/-- The function `W` as a form is the potential. -/
theorem ofFunction_outerPotential_eq (n : ℕ) :
    ScalarForms.ofFunction (Root n 3) _ (outerPotential n) =
      (proj13 n).toMorphism.invariantComap
        (invariantPotential (potential_mem_leftInvariants n)) :=
  (ofFunction_outerPotential n).trans (congrArg _ (ScalarForms.ext rfl))

/-- The resolution moves to the part of the fibre where the dual factor vanishes. -/
theorem isResolvedBy_dualLocus
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (h : C.IsResolvedBy ((proj13 n).locusInvariantsAction (fibreProduct Z j) ρ)
      ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ))) :
    C.IsResolvedBy ((proj13 n).locusInvariantsAction (dualLocus Z j) ρ)
      ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) := by
  have hF := potential_mem_leftInvariants n
  have hvan : ∀ z ∈ dualLocus Z j, potential n ((proj13 n).toMorphism.toFun z) = 0 := fun z hz => by
    have := outerPotential_eq_mul hX₀ hX₁ hz.1
    simp only [fibreDual, hz.2, zero_mul] at this
    exact this
  have hvan' : ∀ z ∈ fibreProduct Z j, potential n ((proj13 n).toMorphism.toFun z) = 0 :=
    fun z hz => by
      rw [← proj13_eraseMiddle]
      exact hvan _ (eraseMiddle_mem_dualLocus hZY hz)
  have hf := isModuleHom_fixedFlip (j := j) hZY (BorelSpace.locusOperator_smul 0)
    (BorelSpace.locusOperator_smul 0)
    (fun v => by
      rw [BorelSpace.locusOperator_one_tmul, BorelSpace.locusOperator_one_tmul]
      simp) ρ
    (intertwinesUpTo_locusOperator_zero ρ) (intertwinesUpTo_locusOperator_zero ρ)
  refine h.lift hF ?_ ?_ (BorelSpace.Projection.locusInvariantsAction_smul _)
    (BorelSpace.Projection.locusInvariantsAction_smul _)
    (IsAcyclicMap.of_bijective hf (bijective_fixedFlip hZY ρ))
  · exact (proj13 n).isSemilinearFactor_fixedEnd_of_comp hF _
      (BorelSpace.isSemilinearFactor_locusOperator_zero _ hvan')
  · exact (proj13 n).isSemilinearFactor_fixedEnd_of_comp hF _
      (BorelSpace.isSemilinearFactor_locusOperator_zero _ hvan)

/-- The resolution moves through the pair to the graph closure of the crossing. -/
theorem exists_isResolvedBy_equationLocus
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hPd : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (dualLocus Z j)
      fun _ : Fin 1 => fibreDual j)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j)
    (h : C.IsResolvedBy ((proj13 n).locusInvariantsAction (dualLocus Z j) ρ)
      ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ))) :
    ∃ ρ' : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V,
      (∀ x v, ρ' x v = ((pairCharacter j x)⁻¹ : ℂˣ) • ρ x v) ∧
      C.IsResolvedBy ((proj13 n).locusInvariantsAction (equationLocus Z j) ρ')
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ')) := by
  let ρ₀ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V :=
    { toFun := fun x => ((pairCharacter j x)⁻¹ : ℂˣ) • ρ x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, mul_inv]
        exact LinearMap.ext fun v => by simp [mul_smul] }
  have hρ₀ : ⨆ χ, weightVectors ρ₀ χ = ⊤ := by
    refine eq_top_iff.2 fun v hv' => ?_
    clear hv'
    have hv : v ∈ ⨆ χ, weightVectors ρ χ := hρ ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mem χ x hx =>
      exact Submodule.mem_iSup_of_mem ((Units.coeHom ℂ).comp (pairCharacter j)⁻¹ * χ) fun s => by
        show ((pairCharacter j s)⁻¹ : ℂˣ) • ρ s x = _
        rw [hx s, Units.smul_def, smul_smul, MonoidHom.mul_apply, MonoidHom.comp_apply,
          MonoidHom.inv_apply, Units.coeHom_apply]
  have hMd : IsRelativeKoszulModel ((proj13 n).toMorphism.invariantComap
      (invariantPotential (potential_mem_leftInvariants n))) (pairTotal Z j V) (pairAction j ρ₀)
      (swapEquiv V) fun _ : Fin 1 => fibreDual j :=
    ofFunction_outerPotential_eq n ▸ isRelativeKoszulModel_dual hX₀ hX₁ ρ₀ hρ₀
  have hMe : IsRelativeKoszulModel ((proj13 n).toMorphism.invariantComap
      (invariantPotential (potential_mem_leftInvariants n))) (pairTotal Z j V) (pairAction j ρ₀)
      (LinearEquiv.refl ℂ _) fun _ : Fin 1 => fibreEquation j :=
    ofFunction_outerPotential_eq n ▸ isRelativeKoszulModel_equation hX₀ hX₁ ρ₀ hρ₀
  have hd : RelativeAugmentation.bottomTotal hMd hPd =
      (configurationSpace n 3).locusOperator (dualLocus Z j) 0 := by
    refine eq_locusOperator_zero
      (RelativeAugmentation.isSemilinearFactor_bottomTotal hMd hPd).map_smul ?_
    rw [RelativeAugmentation.locusColumn_bottomTotal hMd hPd]
    refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
    rw [bottomColumn_apply, BorelSpace.locusColumn_apply, locusEval_pairTotal,
      componentAt_swapEquiv, monomialAt_swapEquiv]
    split_ifs
    · simp [hPd.vanishes (0 : Fin 1) z.1 z.2]
    · rfl
  have he : RelativeAugmentation.bottomTotal hMe hPe =
      (configurationSpace n 3).locusOperator (equationLocus Z j) 0 := by
    refine eq_locusOperator_zero
      (RelativeAugmentation.isSemilinearFactor_bottomTotal hMe hPe).map_smul ?_
    rw [RelativeAugmentation.locusColumn_bottomTotal hMe hPe]
    refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
    rw [bottomColumn_apply, BorelSpace.locusColumn_apply, locusEval_pairTotal]
    split_ifs <;> simp [componentAt, monomialAt]
  have hbd : RelativeAugmentation.bottomAction hMd = ρ := MonoidHom.ext fun x =>
    LinearMap.ext fun v => by
      show componentAt (swapEquiv V) ∅ (pairAction j ρ₀ x (monomialAt (swapEquiv V) ∅ v)) = _
      rw [componentAt_swapEquiv, monomialAt_swapEquiv, pairAction_apply]
      show ((pairCharacter j x : ℂ) ^ ((∅ : Finset (Fin 1))ᶜ).card) •
        (((pairCharacter j x)⁻¹ : ℂˣ) • ρ x _) = _
      simp [Units.smul_def, smul_smul]
  have hbe : RelativeAugmentation.bottomAction hMe = ρ₀ := MonoidHom.ext fun x =>
    LinearMap.ext fun v => by
      show componentAt (LinearEquiv.refl ℂ _) ∅
        (pairAction j ρ₀ x (monomialAt (LinearEquiv.refl ℂ _) ∅ v)) = _
      simp [componentAt, monomialAt, pairAction_apply]
  have hF := potential_mem_leftInvariants n
  refine ⟨ρ₀, fun x v => rfl, ?_⟩
  have hA := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hMd hPd
  have hB := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hMe hPe
  have h' : C.IsResolvedBy ((proj13 n).locusInvariantsAction (dualLocus Z j)
      (RelativeAugmentation.bottomAction hMd))
      ((proj13 n).fixedEnd (RelativeAugmentation.intertwinesUpTo_bottomTotal hMd hPd)) := by
    suffices ∀ ρ', ρ' = RelativeAugmentation.bottomAction hMd →
        C.IsResolvedBy ((proj13 n).locusInvariantsAction (dualLocus Z j) ρ')
          ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ')) by
      simpa only [hd] using this _ rfl
    rintro _ rfl
    rw [hbd]
    exact h
  have h'' := (h'.lift hF
    ((proj13 n).isSemilinearFactor_fixedEnd _
      (RelativeAugmentation.isSemilinearFactor_bottomTotal hMd hPd))
    ((proj13 n).isSemilinearFactor_fixedEnd _ hMd.semilinear)
    (BorelSpace.Projection.locusInvariantsAction_smul _)
    (BorelSpace.Projection.locusInvariantsAction_smul _) hA).map hB
  suffices ∀ ρ', RelativeAugmentation.bottomAction hMe = ρ' →
      C.IsResolvedBy ((proj13 n).locusInvariantsAction (equationLocus Z j) ρ')
        ((proj13 n).fixedEnd (intertwinesUpTo_locusOperator_zero ρ')) from this _ hbe
  rintro _ rfl
  simpa only [he] using h''

end OblomkovRozansky
