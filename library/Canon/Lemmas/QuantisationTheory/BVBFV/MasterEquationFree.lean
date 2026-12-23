/-
The state of abelian BF theory on cohomological residual fields solves the master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.UnitFunctional

/-!
# The master equation of abelian BF theory

On residual fields with zero differential, in particular cohomological ones, the state of a theory
without monomials is annihilated by `ħ² Δ + Ω`, in every dimension, the interval included.

## Main results

* `QuantisationTheory.BVBFV.MasterEquationFree.state_eq_feynmanState`: no residual term.
* `QuantisationTheory.BVBFV.MasterEquationFree.master_state_eq_zero`: the master equation.
* `QuantisationTheory.BVBFV.MasterEquationFree.master_state_ofBases`: on cohomological fields.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.MasterEquationFree

variable {W' W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R] {s : ℤ}

/-- A derivation along a field with zero values kills formal functions. -/
theorem derivation_eq_zero_of_apply (L : GradedMap W W s) (hL : ∀ x, ∀ y ∈ L.apply x, y.2 = 0)
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) : derivation L f = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, ih (insertion_mem hf x), Pi.zero_apply, mul_zero, add_zero]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have h := hf.2.1 [] l y.1 0 0
    simp only [smul_zero, zero_smul, List.nil_append] at h
    rw [show y = ⟨y.1, 0⟩ from Sigma.ext rfl (heq_of_eq (hL x y hy))]
    exact h

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [DecidableEq ι]
  (V : Interaction n P.M ι) [IsEmpty V.Monomial] (S : ResidualSpace P)

omit [IsEmpty V.Monomial] in
/-- With zero differential there is no residual term in the state. -/
theorem state_eq_feynmanState [Fintype ι] (hd : ∀ r r', S.differential r r' = 0) :
    S.state V = feynmanState V S.gaugeData P.orientation P.boundaryOrientation := by
  have h0 : (S.residualAction : List (S.gaugeData.variables ι).Point → StateRing) = 0 := by
    funext l
    match l with
    | [⟨Sum.inl (bx, i, r), v⟩, ⟨Sum.inl (b_y, j, t), w⟩] =>
      cases bx <;> cases b_y <;>
        simp [ResidualSpace.residualAction, ResidualSpace.actionCoefficient, hd,
          constantCoefficient, hbarMonomial]
    | [] => rfl
    | [⟨Sum.inl _, _⟩] => rfl
    | [⟨Sum.inr _, _⟩] => rfl
    | [⟨Sum.inr _, _⟩, _] => rfl
    | [⟨Sum.inl _, _⟩, ⟨Sum.inr _, _⟩] => rfl
    | ⟨Sum.inl _, _⟩ :: ⟨Sum.inl _, _⟩ :: _ :: _ => rfl
    | ⟨Sum.inl _, _⟩ :: ⟨Sum.inr _, _⟩ :: _ :: _ => rfl
    | ⟨Sum.inr _, _⟩ :: _ :: _ :: _ => rfl
  rw [ResidualSpace.state, h0, IntervalWitness.exp_zero, one_mul']

/-- An interaction without monomials solves the classical master equation. -/
theorem satisfiesCME [Fintype ι] : V.SatisfiesCME := fun _ _ _ _ =>
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s _ => isEmptyElim s

/-- An interaction without monomials is unimodular. -/
theorem isUnimodular [Fintype ι] : V.IsUnimodular := fun _ _ _ _ =>
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun t _ => isEmptyElim t

/-- **The master equation of abelian BF theory:** on residual fields with zero differential
`(ħ² Δ + Ω) ψ = 0` for the state `ψ`, in every dimension. -/
theorem master_state_eq_zero [Fintype ι] (hd : ∀ r r', S.differential r r' = 0) :
    S.master V (S.state V) = 0 := by
  have hF : feynmanState V S.gaugeData P.orientation P.boundaryOrientation ∈
      formalFunctionals (S.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals S.deg_le
      (QuantisationTheory.BVBFV.feynmanStateConverges S V)
  have hD : derivation (residualDifferential S ι)
      (feynmanState V S.gaugeData P.orientation P.boundaryOrientation) = 0 := by
    refine derivation_eq_zero_of_apply _ (fun x y hy => ?_) hF
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨b, j, t⟩ | c', v⟩ := x
    · cases b <;>
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc
        simp [hd]
        rfl
    · exact absurd hc List.not_mem_nil
  rw [state_eq_feynmanState V S hd]
  funext l
  refine PowerSeries.ext fun K => ?_
  have h := coeff_master_feynmanState_add_derivation_eq_zero S (satisfiesCME V) (isUnimodular V)
    (FreeModel.hiddenFacesVanish V S.gaugeData) K l
  rw [hD, Pi.zero_apply, mul_zero, add_zero] at h
  exact h.trans (map_zero _).symm

/-- On cohomological residual fields the state of abelian BF theory solves the master equation. -/
theorem master_state_ofBases [Fintype ι] {gf : GaugeFixing P} (c : ResidualBases gf) :
    (ResidualSpace.ofBases c).master V ((ResidualSpace.ofBases c).state V) = 0 :=
  master_state_eq_zero V _ fun _ _ => rfl

end QuantisationTheory.BVBFV.MasterEquationFree

end
