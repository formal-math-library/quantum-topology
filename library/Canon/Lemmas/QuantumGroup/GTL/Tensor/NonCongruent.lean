/-
Modules over the Yangian whose series `ξ_i(u)` have non-congruent poles.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.Module
import Canon.Lemmas.QuantumGroup.GTL.Regular

/-!
# Non-congruent modules

The poles of the currents of a node are poles of its `ξ_i(u)`, so `GTL.gtlHom` is defined on a
module as soon as the poles of each `ξ_i(u)` are non-congruent.
-/

noncomputable section

open Polynomial
open scoped ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type v} [Ring A] [Algebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

/-- **The poles of `x^±_i(u)` are poles of `ξ_i(u)`.** -/
theorem IsPoleBound.poles_xSeq_subset_poles_xiSeq (h : IsPoleBound ρ P K) (s : Bool) (i : I) :
    RationalSeries.poles (xSeq ρ s i) ⊆ RationalSeries.poles (xiSeq ρ i) := by
  intro p hp
  by_contra hpξ
  refine (h s i).notMem_poles (fun l => ?_) hp
  have hξ : evalSeq (nodeXi ρ i) (interp (P i) K p l) = 0 :=
    Subtype.ext ((coe_evalSeq_nodeXi i _).trans
      ((h.xiSeq_adapted i).part_eq_zero_of_notMem hpξ l))
  exact (coe_evalSeq_nodeX i s _).symm.trans
    (congrArg Subtype.val (map_evalSeq_nodeX_eq_zero (AlgHom.id ℂ (nodeAlgebra ρ i)) hξ s))

/-- The currents of a finite-dimensional module have a bound in the poles of the `ξ_i(u)`. -/
theorem hasBoundIn_xiPoles [Fintype I] (hħ : ħ ≠ 0) (V : Type v) [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] :
    HasBoundIn C ħ V (xiPoles C ħ V) := by
  obtain ⟨P, K, hP, -⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  refine hasBoundIn fun s i => ?_
  rw [xiPoles, RationalSeries.poles_const_smul hħ]
  exact hP.poles_xSeq_subset_poles_xiSeq s i

/-- **The action exists on a non-congruent module.** -/
theorem exists_isGTLAction {q : ℂˣ} {c : Bool → I → ℂ} [Fintype I]
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (V : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ V]
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i)) :
    ∃ (G : ModuleCat.{v} (QuantumAffine C q)) (g : V ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g :=
  have hb : HasBoundIn C ħ V (xiPoles C ħ V) := hasBoundIn_xiPoles (by simpa using hħ 0) V
  ⟨twist (gtlHom hV hq hħ hc hb), twistEquiv _, isGTLAction_gtlHom hV hq hħ hc hb⟩

end QuantumGroup.GTL
