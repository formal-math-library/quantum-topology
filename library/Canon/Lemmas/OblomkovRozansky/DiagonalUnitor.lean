/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.DiagonalUnit
import Canon.Lemmas.OblomkovRozansky.FixedAugmentation
import Canon.Lemmas.OblomkovRozansky.LocusSpace
import Canon.Lemmas.OblomkovRozansky.Resolution

/-!
# The end of the unitor

The forms on a diagonal of the middle copy in `𝒳_3` with values in a factorisation `Y` of `𝒳_2`,
fixed by the torus of the middle copy, map to the free module of `Y` by restriction to `b = 1`.
This is an acyclic map, natural in `Y`: both unitors of the convolution end with it.

## Main definitions

* `OblomkovRozansky.diagonalUnitor`.

## Main results

* `OblomkovRozansky.isAcyclicMap_diagonalUnitor`, `OblomkovRozansky.diagonalUnitor_natural`.
-/

noncomputable section

open MatrixFactorization TensorProduct

namespace OblomkovRozansky

variable {n : ℕ} {o : Fin 2} {Y : MixedFactorization (configurationSpace n 2) (potential n)}
  {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ Y.carrier}

variable (ρ) in
/-- Restriction to `b = 1` of the fixed forms on the diagonal with values in `Y`. -/
def diagonalUnitor (o : Fin 2) : (proj13 n).locusInvariants (diagonalLocus n o) ρ →ₗ[ℂ]
    (configurationSpace n 2).InvariantForms ⊗[ℂ] Y.carrier :=
  unitRestriction Y o ∘ₗ (configurationSpace n 3).locusPullback (diagonalLocus n o) Y.carrier ∘ₗ
    ((proj13 n).locusInvariants (diagonalLocus n o) ρ).subtype

theorem diagonalUnitor_apply (x : (proj13 n).locusInvariants (diagonalLocus n o) ρ) :
    diagonalUnitor ρ o x =
      unitRestriction Y o ((configurationSpace n 3).locusPullback _ Y.carrier x.1) :=
  rfl

variable (hρ : ∀ p w,
  ρ p w = Y.generatorAction (restrictTorus n (diagonalInner n o).copies p.1, p.2) w)
  (hY : Y.LeftTrivial)
  {D : Module.End ℂ ((configurationSpace n 3).LocusForms (diagonalLocus n o) Y.carrier)}
  (hw : IntertwinesUpTo ((configurationSpace n 3).locusAction (diagonalLocus n o) ρ)
    ((configurationSpace n 3).locusAction (diagonalLocus n o) ρ) (degreeCharacter n 3 1) D)
  (hD : ∀ (ω : (configurationSpace n 3).InvariantForms) y,
    D (ω • y) = (configurationSpace n 3).invariantCe ω • y + ScalarForms.parity ω • D y)
  (hD₁ : ∀ w, D ((configurationSpace n 3).toLocus _ Y.carrier (1 ⊗ₜ w)) =
    (configurationSpace n 3).toLocus _ Y.carrier
      ((forgetCopy n 2 (gluedCopy o)).toMorphism.invariantComap.toLinearMap.rTensor Y.carrier
        (EquivariantFactorization.freeTotal hY (1 ⊗ₜ w))))

include hρ hY hw hD hD₁

/-- **The unitor ends in an acyclic map.** -/
theorem isAcyclicMap_diagonalUnitor :
    EquivariantFactorization.IsAcyclicMap (potential n)
      ((proj13 n).locusInvariantsAction (diagonalLocus n o) ρ) Y.freeAction
      ((proj13 n).fixedEnd hw) (EquivariantFactorization.freeTotal hY) (diagonalUnitor ρ o) := by
  have hact : diagonalAction Y o = tensorAction (diagonalSpace n o).invariantAction ρ :=
    MonoidHom.ext fun p => TensorProduct.ext' fun r w => by
      rw [diagonalAction_tmul, tensorAction_tmul, hρ]
  have hΨ : IsFixedPart (diagonalOuter n o).invariantComap
      ((extendTorus n (1 : Fin 3)).prodMap (MonoidHom.id ℤˣ))
      ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp (copyTorusHom n (1 : Fin 3)))
      ((proj13 n).locusInvariantsAction (diagonalLocus n o) ρ) (diagonalAction Y o)
      ((configurationSpace n 3).locusPullback (diagonalLocus n o) Y.carrier ∘ₗ
        ((proj13 n).locusInvariants (diagonalLocus n o) ρ).subtype) := by
    rw [hact]
    exact (proj13 n).isFixedPart_locusPullback ρ (coordinateSection (n := n) (0 : Fin 3))
  have hDM : ∀ x, (configurationSpace n 3).locusPullback (diagonalLocus n o) Y.carrier
      ((proj13 n).fixedEnd hw x).1 =
      diagonalTotal hY o ((configurationSpace n 3).locusPullback _ Y.carrier x.1) := fun x => by
    rw [(proj13 n).coe_fixedEnd hw x]
    refine BorelSpace.locusPullback_operator (D' := diagonalTotal hY o) hD
      (EquivariantFactorization.isSemilinearFactor_freeTotal
        (hY.pullbackObj (diagonalInner n o))
        ((diagonalInner n o).comp_mem_leftInvariants (potential_mem_leftInvariants n))).map_smul
      (fun w => ?_) x.1
    rw [hD₁, BorelSpace.locusPullback_toLocus, diagonalTotal_tmul hY]
    have h0 : (diagonalSpace n o).invariantCe 1 = 0 := by
      have h := BorelSpace.invariantCe_mul (S := diagonalSpace n o) 1 1
      rw [mul_one, mul_one, map_one ScalarForms.parity, one_mul] at h
      exact (add_eq_left.1 h.symm)
    rw [h0, zero_tmul, zero_add, map_one ScalarForms.parity, one_smul, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp]
    refine congrArg (fun f => LinearMap.rTensor Y.carrier f _) (LinearMap.ext fun ω => ?_)
    exact (BorelSpace.Morphism.invariantComap_restrict (S := configurationSpace n 3)
      (forgetCopy n 2 (gluedCopy o)).toMorphism ω).symm
  exact ⟨isModuleHom_unitRestriction hΨ hY hDM,
    fun _ _ => isTotallyAcyclicFrom_unitRestriction hΨ hY hDM⟩

omit hρ hY hw hD hD₁

/-- **Naturality.** A map of forms on the diagonal given by pulled back columns commutes with the
restriction to `b = 1`. -/
theorem diagonalUnitor_natural
    {Y' : MixedFactorization (configurationSpace n 2) (potential n)}
    {ρ' : ScaledTorus n 3 × ℤˣ →* Module.End ℂ Y'.carrier}
    (L : Y.carrier →ₗ[ℂ] (configurationSpace n 2).InvariantForms ⊗[ℂ] Y'.carrier)
    {x : (proj13 n).locusInvariants (diagonalLocus n o) ρ}
    {x' : (proj13 n).locusInvariants (diagonalLocus n o) ρ'}
    {y : (configurationSpace n 3).InvariantForms ⊗[ℂ] Y.carrier}
    (hx : x.1 = (configurationSpace n 3).toLocus _ Y.carrier y)
    (hx' : x'.1 = (configurationSpace n 3).toLocus _ Y'.carrier
      (extend (AlgHom.id ℂ _)
        ((forgetCopy n 2 (gluedCopy o)).toMorphism.invariantComap.toLinearMap.rTensor Y'.carrier ∘ₗ
          L) y)) :
    diagonalUnitor ρ' o x' = extend (AlgHom.id ℂ _) L (diagonalUnitor ρ o x) := by
  rw [diagonalUnitor_apply, diagonalUnitor_apply, hx, hx', BorelSpace.locusPullback_toLocus,
    BorelSpace.locusPullback_toLocus, ← unitRestriction_natural]
  congr 1
  clear hx hx'
  induction y with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul ω w =>
    rw [extend_tmul, AlgHom.id_apply, BorelSpace.Morphism.rTensor_invariantComap_smul,
      LinearMap.rTensor_tmul, extend_tmul, AlgHom.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := LinearMap.rTensor _ _),
      ← LinearMap.rTensor_comp]
    refine congrArg₂ _ rfl (congrArg (fun f => LinearMap.rTensor Y'.carrier f _)
      (LinearMap.ext fun η => ?_))
    exact (BorelSpace.Morphism.invariantComap_restrict (S := configurationSpace n 3)
      (forgetCopy n 2 (gluedCopy o)).toMorphism η).symm

end OblomkovRozansky
