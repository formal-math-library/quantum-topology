/-
The poles of loop modules.
-/
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldPoles

/-!
# Poles of loop modules

A finite-dimensional loop module has finitely many poles, none at `0`, and those of the module
attached to a Yangian module do not depend on the choice of the action; so a rotation of the poles
of one misses those of another off a discrete set.

## Main statements

* `QuantumGroup.QuantumAffine.finite_poleSet`
* `QuantumGroup.GTL.eventually_disjoint_loopPoleSet`
-/

noncomputable section

open Filter
open scoped ModuleCat Pointwise

namespace QuantumGroup.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The inverse of the expansion of `Ψ_i(z)` at `∞`. -/
theorem inverse_mk_phiOp (i : I) :
    Ring.inverse (PowerSeries.mk (phiOp C q V 1 i)) =
      PowerSeries.invOfUnit (PowerSeries.mk (phiOp C q V 1 i))
        (Units.map ((Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) :
          QuantumAffine C q →* Module.End ℂ V)
          (kUnit C q i)) := by
  set u := Units.map ((Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) :
    QuantumAffine C q →* Module.End ℂ V) (kUnit C q i)
  set φ := PowerSeries.mk (phiOp C q V 1 i)
  have hu : PowerSeries.constantCoeff φ = u := by simp [φ, u, phiOp, phi_zero, kUnit]
  exact Ring.inverse_unit
    ⟨φ, φ.invOfUnit u, PowerSeries.mul_invOfUnit _ u hu, PowerSeries.invOfUnit_mul _ u hu⟩

/-- **A finite-dimensional loop module has finitely many poles, none at `0`.** -/
theorem finite_poleSet [Finite I] [FiniteDimensional ℂ V] (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hv : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) :
    (poleSet C q V).Finite ∧ (0 : ℂ) ∉ poleSet C q V := by
  refine ⟨Set.finite_iUnion fun i => ?_, ?_⟩
  · rw [inverse_mk_phiOp]
    exact ((finite_poles_phiOp hc (hv i)).1.union (finite_poles_phiOp_inv hc (hv i)).1).union
      (Set.finite_iUnion fun s => (finite_poles_xModeOp hc (hv i) s).1)
  · simp only [poleSet, inverse_mk_phiOp, Set.mem_iUnion, Set.mem_union, not_exists, not_or]
    exact fun i => ⟨⟨(finite_poles_phiOp hc (hv i)).2, (finite_poles_phiOp_inv hc (hv i)).2⟩,
      fun s => (finite_poles_xModeOp hc (hv i) s).2⟩

end QuantumGroup.QuantumAffine

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}
  {V W : ModuleCat.{v} (Yangian C ħ)}
  {GV GV' GW : ModuleCat.{v} (QuantumAffine C q)} {gV : V ≃ₗ[ℂ] GV} {gV' : V ≃ₗ[ℂ] GV'}
  {gW : W ≃ₗ[ℂ] GW}

/-- The poles of the loop module do not depend on the chosen action. -/
theorem loopPoleSet_eq (h : IsGTLAction (q := q) C ħ c gV)
    (h' : IsGTLAction (q := q) C ħ c gV') :
    QuantumAffine.poleSet C q GV' = QuantumAffine.poleSet C q GV := by
  refine Set.iUnion_congr fun i => ?_
  rw [QuantumAffine.inverse_mk_phiOp, QuantumAffine.inverse_mk_phiOp]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) (Set.iUnion_congr fun s => ?_)
  · exact poles_lsmul h h' _
  · exact poles_invOfUnit_lsmul h h' (fun n => QuantumAffine.phi C q 1 i (((1 : ℤˣ) : ℤ) * n))
      (QuantumAffine.kUnit C q i) (by simp [QuantumAffine.phi_zero, QuantumAffine.kUnit])
  · exact poles_lsmul h h' _

/-- **Off a discrete set a rotation of the poles of one loop module misses those of another.** -/
theorem eventually_disjoint_loopPoleSet (hgV : IsGTLAction (q := q) C ħ c gV)
    (hgW : IsGTLAction (q := q) C ħ c gW) :
    ∀ᶠ s in codiscrete ℂ, ∀ (GV' GW' : ModuleCat.{v} (QuantumAffine C q)) (gV' : V ≃ₗ[ℂ] GV')
      (gW' : W ≃ₗ[ℂ] GW'), IsGTLAction (q := q) C ħ c gV' → IsGTLAction (q := q) C ħ c gW' →
      Disjoint (cycExp s • QuantumAffine.poleSet C q GV') (QuantumAffine.poleSet C q GW') := by
  have := hgV.nonCongruent.1
  have := hgW.nonCongruent.1
  have := Module.Finite.equiv gV
  have := Module.Finite.equiv gW
  have hv : ∀ i, (QuantumAffine.qPow C q i : ℂ) ^ 4 ≠ 1 := fun i h =>
    qPow_zpow_ne_one (C := C) hgV.q_eq hgV.irrational i (n := (4 : ℕ)) (by norm_num)
      (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, h, Units.val_one]))
  obtain ⟨hA, hA0⟩ := QuantumAffine.finite_poleSet (V := GV) hgV.cHalf_smul hv
  filter_upwards [QuantumAffine.eventually_disjoint_cycExp_smul hA hA0
    (QuantumAffine.finite_poleSet (V := GW) hgW.cHalf_smul hv).1] with s hs GV' GW' gV' gW' h h'
  rw [loopPoleSet_eq hgV h, loopPoleSet_eq hgW h']
  exact hs

end QuantumGroup.GTL

end
