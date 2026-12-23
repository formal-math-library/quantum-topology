/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.OblomkovRozansky.InverseSections
import Canon.Lemmas.OblomkovRozansky.PairTransfers

/-!
# The negative crossing inverts the positive one

Both products of a positive and a negative crossing of the same strands resolve the forms on the
zeros of the equations of the unit, with the action of its bottom. So they are isomorphic to the
unit up to homotopy.

## Main results

* `OblomkovRozansky.nonempty_iso_convolutionObj_positive_negative`.
* `OblomkovRozansky.nonempty_iso_convolutionObj_negative_positive`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} {i : Fin (n - 1)}

variable (i) in
/-- `positiveBottom` as a homomorphism. -/
def positiveBottomCharacter : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  crossingBottomCharacter i *
    (torusEntry _ 0 (leftStrand i) * (torusEntry _ 1 (rightStrand i))⁻¹)

theorem coe_positiveBottomCharacter :
    (fun s => positiveBottomCharacter i s) = positiveBottom i := by
  funext s
  simp [positiveBottomCharacter, positiveBottom, ← coe_crossingBottomCharacter]

theorem positiveBottomCharacter_mem :
    positiveBottomCharacter i ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem (crossingBottomCharacter_mem i)
    (mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _)))

/-- A positive crossing leaves `μ λ` and the twist on its last bottom. -/
theorem crossingTop_positiveBottom (s : ScaledTorus n 2) :
    crossingTop i (positiveBottom i) s =
      s.2.2 * s.2.1 * (s.1 0 (leftStrand i) * (s.1 1 (rightStrand i))⁻¹) := by
  rw [← crossingTop_crossingBottom i s, crossingTop, crossingTop]
  exact mul_right_comm _ _ _

theorem minorWeight_torusIncl (t : ScaledTorus n 3) :
    minorWeight i (torusIncl (GL (Fin n) ℂ) n 3 t) =
      t.2.1⁻¹ ^ 2 * (t.1 0 (leftStrand i) * t.1 1 (leftStrand i) *
        (t.1 2 (leftStrand i) * t.1 2 (rightStrand i))⁻¹) := by
  simp [minorWeight, torusIncl, copyEntry_strongIncl, scaleWeight_apply]
  rfl

theorem oppositeWeight_torusIncl (t : ScaledTorus n 3) :
    oppositeWeight i (torusIncl (GL (Fin n) ℂ) n 3 t) =
      t.2.1⁻¹ ^ 2 * (t.1 0 (leftStrand i) ^ 2 *
        (t.1 1 (rightStrand i) * t.1 2 (leftStrand i))⁻¹) := by
  simp [oppositeWeight, torusIncl, copyEntry_strongIncl, scaleWeight_apply]
  rfl

/-- A resolution of the forms on the zeros of the equations of the unit gives the unit. -/
theorem nonempty_iso_unit
    {C X Y U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hC : Nonempty (C ≅ convolutionObj X Y))
    (hres : C.IsResolvedBy
      ((configurationSpace n 2).locusAction (unitLocus n)
        (bottomScalar (unitBottomCharacter n) (lowerCount n)))
      ((configurationSpace n 2).locusOperator (unitLocus n) 0))
    (hU : IsUnitFactorization U) :
    Nonempty ((homotopyClass n).obj (convolutionObj X Y) ≅ (homotopyClass n).obj U) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_unitRow n
  refine nonempty_iso_stabilisation (χ := unitRowWeight) hC hres ?_ unitRowWeight_scalingElement
    (fun a g => (congrFun (coe_unitRowCharacter a) _).symm.trans ((unitRowCharacter_mem a).1 g))
    unitBottomCharacter_mem.1 hl fun _ => potential_eq_zero_of_mem_unitLocus
  rw [coe_unitBottomCharacter]
  exact hU

variable {U P N : MixedFactorization (configurationSpace n 2) (potential n)}

/-- **A negative crossing times the positive one of the same strands is the unit** up to
homotopy. -/
theorem nonempty_iso_convolutionObj_negative_positive (hU : IsUnitFactorization U)
    (hP : IsPositiveCrossing i P) (hN : IsNegativeCrossing i N) :
    Nonempty ((homotopyClass n).obj (convolutionObj N P) ≅ (homotopyClass n).obj U) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_crossingRow (i := i)
  have hN' : IsKoszulStabilisation
      (fun a => ((⟨crossingRow i a, crossingRow_mem i a⟩ :
        (configurationSpace n 2).leftInvariants) : (configurationSpace n 2).Point → ℂ))
      (crossingRowWeight i) (fun s => crossingBottomCharacter i s) (lowerCount n + 1) N := by
    rw [coe_crossingBottomCharacter]
    exact hN
  obtain ⟨hT, Φ, hM, hb, hD⟩ := hN'.exists_isKoszulModel (crossingRowWeight_scalingElement i)
    (crossingBottomCharacter_mem i).1
    (fun a g => (congrFun (coe_crossingRowCharacter i a) _).symm.trans
      ((crossingRowCharacter_mem i a).1 g))
  obtain ⟨C, hC, hres⟩ := exists_isResolvedBy_image_mul_crossing (Z := crossingLocus i)
    (W := unitLocus n) mem_crossingLocus_of_eq
    (fun _ hw _ _ h => framedX_eq_zero_of_mem_crossingLocus hw h)
    (fun _ hw _ _ h => conj_eq_zero_of_mem_crossingLocus hw h) hM hD hP
    (fun g => (congrFun (coe_positiveBottomCharacter (i := i)) _).symm.trans
      (positiveBottomCharacter_mem.1 g))
    (isRelativePresentation_leftFactor hl.isRelativePresentation (crossingRow_eq_of_eq i)
      mem_crossingLocus_of_eq parabolicGraph_free)
    (isRelativePresentation_fibreDual mem_crossingLocus_of_eq)
    (isRelativePresentation_fibreEquation_crossingLocus i)
    (fun _ => potential_eq_zero_of_mem_unitLocus)
    (ψ := bottomScalar (unitBottomCharacter n) (lowerCount n))
    fun ρ hρ => exists_isAcyclicMap_minorSection fun x => by
      rw [hρ, hb, bottomScalar_apply, mul_one, mul_one, mul_one, crossingTop_positiveBottom,
        minorWeight_torusIncl, crossingBottomCharacter, MonoidHom.mul_apply,
        unitBottomCharacter_restrictTorus]
      obtain ⟨t, u⟩ := x
      simp only [pairCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, torusEntry_apply,
        scaleCharacter_apply, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.coe_map]
      show _ * ((t.1 0 (leftStrand i) : ℂ) * (t.1 1 (leftStrand i) : ℂ)⁻¹ * (t.2.1 : ℂ)⁻¹) * _ *
        ((t.2.2 : ℂ) * (t.2.1 : ℂ) *
          ((t.1 1 (leftStrand i) : ℂ) * (t.1 2 (rightStrand i) : ℂ)⁻¹)) * _ = _
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp [pow_succ] <;> field_simp
  exact nonempty_iso_unit hC hres hU

/-- **A positive crossing times the negative one of the same strands is the unit** up to
homotopy. -/
theorem nonempty_iso_convolutionObj_positive_negative (hU : IsUnitFactorization U)
    (hP : IsPositiveCrossing i P) (hN : IsNegativeCrossing i N) :
    Nonempty ((homotopyClass n).obj (convolutionObj P N) ≅ (homotopyClass n).obj U) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_crossingRow (i := i)
  have hP' : IsKoszulStabilisation
      (fun a => ((⟨crossingRow i a, crossingRow_mem i a⟩ :
        (configurationSpace n 2).leftInvariants) : (configurationSpace n 2).Point → ℂ))
      (crossingRowWeight i) (fun s => positiveBottomCharacter i s) (lowerCount n + 1) P := by
    rw [coe_positiveBottomCharacter]
    exact hP
  obtain ⟨C, hC, hres⟩ := exists_isResolvedBy_step (W := unitLocus n) hP'
    (crossingRowWeight_scalingElement i)
    (fun a g => (congrFun (coe_crossingRowCharacter i a) _).symm.trans
      ((crossingRowCharacter_mem i a).1 g))
    positiveBottomCharacter_mem.1 hl (crossingRow_eq_of_eq i) hN mem_crossingLocus_of_eq
    (fun _ hw _ _ h => framedX_eq_zero_of_mem_crossingLocus hw h)
    (fun _ hw _ _ h => conj_eq_zero_of_mem_crossingLocus hw h)
    (isRelativePresentation_fibreEquation_crossingLocus i)
    (fun _ => potential_eq_zero_of_mem_unitLocus)
    (ψ := bottomScalar (unitBottomCharacter n) (lowerCount n))
    fun ρ hρ => exists_isAcyclicMap_oppositeSection fun x => by
      rw [hρ, bottomScalar_apply, mul_one, mul_one, oppositeWeight_torusIncl,
        positiveBottomCharacter, crossingBottomCharacter, MonoidHom.mul_apply, MonoidHom.mul_apply,
        unitBottomCharacter_restrictTorus]
      obtain ⟨t, u⟩ := x
      simp only [pairCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, torusEntry_apply,
        scaleCharacter_apply, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.coe_map]
      show _ * ((t.1 0 (leftStrand i) : ℂ) * (t.1 1 (leftStrand i) : ℂ)⁻¹ * (t.2.1 : ℂ)⁻¹) *
        ((t.1 0 (leftStrand i) : ℂ) * (t.1 1 (rightStrand i) : ℂ)⁻¹) * _ * _ * _ = _
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp [pow_succ] <;> field_simp
  exact nonempty_iso_unit hC hres hU

end OblomkovRozansky
