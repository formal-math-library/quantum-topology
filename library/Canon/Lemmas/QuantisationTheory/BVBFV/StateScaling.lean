/-
The master equation and gauge equivalence do not see the constant factor of a state.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Constant factors of states

A state is a constant series, the torsion of the manifold in the perturbative theories, times the
sum over graphs.  The boundary operator and `ħ² Δ + Ω` are linear over constant series, so the
master equation holds for a state exactly when it holds for the state times an invertible constant,
and gauge equivalence of two states is unchanged when each is given its own invertible constant.

## Main results

* `QuantisationTheory.BVBFV.StateScaling.boundaryOperator_smul`: `Ω (a F) = a Ω F`.
* `QuantisationTheory.BVBFV.StateScaling.masterOperator_smul`: the same for `ħ² Δ + Ω`.
* `QuantisationTheory.BVBFV.StateScaling.satisfiesModifiedQME_smul_iff`: the master equation is
  insensitive to an invertible constant factor.
* `QuantisationTheory.BVBFV.StateScaling.areGaugeEquivalent_smul_smul`: gauge equivalence is
  insensitive to invertible constant factors of either state.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.StateScaling

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The derivation behind `Ω₀` commutes with a constant factor. -/
theorem boundaryDeRhamAux_const_smul (a : StateRing) (F : List (G.variables ι).Point → StateRing)
    (pre l : List (G.variables ι).Point) :
    boundaryDeRhamAux G (a • F) pre l = a * boundaryDeRhamAux G F pre l := by
  induction l generalizing pre with
  | nil => exact (mul_zero a).symm
  | cons x l ih =>
    show _ + boundaryDeRhamAux G (a • F) _ l = a * (_ + boundaryDeRhamAux G F _ l)
    simp only [ih, Pi.smul_apply, smul_eq_mul, List.sum_map_mul_left, mul_add, mul_left_comm a]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value of a functional after a collapse commutes with a constant factor. -/
theorem collapsedValue_const_smul (a : StateRing) (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) (rest : List (G.variables ι).Point) :
    collapsedValue G oN inA J q σ (a • F) rest = a * collapsedValue G oN inA J q σ F rest := by
  unfold collapsedValue
  split_ifs
  · rfl
  · exact (mul_zero a).symm
  · rw [mul_finsum]
    exact finsum_congr fun y => mul_left_comm _ a _
  · exact mul_left_comm _ a _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Each term of `Ω_pert` commutes with a constant factor. -/
theorem collapseTerm_const_smul (a : StateRing) (k : ℕ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    collapseTerm V G oN k (a • F) l = a * collapseTerm V G oN k F l := by
  simp only [collapseTerm, collapsedValue_const_smul, mul_left_comm _ a, ← Finset.mul_sum]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The boundary operator is linear over constant series.** -/
theorem boundaryOperator_smul (a : StateRing) (F : List (G.variables ι).Point → StateRing) :
    boundaryOperator V G oN (a • F) = a • boundaryOperator V G oN F := by
  funext l
  have h : ∀ F' : List (G.variables ι).Point → StateRing,
      perturbativeBoundaryOperator V G oN F' l =
        PowerSeries.mk fun K =>
          PowerSeries.coeff K (∑ k ∈ Finset.range K,
            PowerSeries.X ^ (k + 1) * collapseTerm V G oN k F' l) := by
    intro F'
    refine PowerSeries.ext fun K => ?_
    simp only [perturbativeBoundaryOperator, PowerSeries.coeff_mk, map_sum,
      PowerSeries.coeff_X_pow_mul']
    exact Finset.sum_congr rfl fun k hk => (if_pos (Finset.mem_range.1 hk)).symm
  simp only [boundaryOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    boundaryDeRhamOperator, boundaryDeRhamAux_const_smul, mul_left_comm a]
  congr 1
  refine PowerSeries.ext fun K => ?_
  rw [h, h, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  -- the coefficient at `K` sees only the terms with fewer than `K` collapsing vertices
  have hd : ∀ p ∈ Finset.antidiagonal K,
      PowerSeries.coeff p.2 (∑ k ∈ Finset.range p.2,
          PowerSeries.X ^ (k + 1) * collapseTerm V G oN k F l) =
        PowerSeries.coeff p.2 (∑ k ∈ Finset.range K,
          PowerSeries.X ^ (k + 1) * collapseTerm V G oN k F l) := by
    intro p hp
    have hle : p.2 ≤ K := by
      have := Finset.mem_antidiagonal.1 hp; omega
    rw [map_sum, map_sum]
    refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_neg]
    exact fun h' => hk (Finset.mem_range.2 (by omega))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p hp => by
    rw [PowerSeries.coeff_mk, hd p hp]).symm
  rw [← PowerSeries.coeff_mul, Finset.mul_sum]
  simp only [collapseTerm_const_smul, mul_left_comm a]

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The operator of the master equation is linear over constant series.** -/
theorem masterOperator_smul (a : StateRing) (F : List (G.variables ι).Point → StateRing) :
    masterOperator V G oN (a • F) = a • masterOperator V G oN F := by
  funext l
  simp only [masterOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    boundaryOperator_smul, residualLaplacian]
  simp only [mul_left_comm a, Finset.mul_sum]

/-- **The master equation does not see an invertible constant factor**, such as the torsion. -/
theorem satisfiesModifiedQME_smul_iff {κ : StateRing} (hκ : IsUnit κ)
    (F : List (G.variables ι).Point → StateRing) :
    SatisfiesModifiedQME V G oN (κ • F) ↔ SatisfiesModifiedQME V G oN F := by
  unfold SatisfiesModifiedQME
  rw [masterOperator_smul, hκ.smul_eq_zero]

variable {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The dependence on the boundary fields at fixed residual arguments is a formal functional. -/
theorem boundarySlice_mem {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (R : List (G.variables ι).Point) :
    (fun b => F (b.map (boundaryInclusion G η) ++ R)) ∈
      formalFunctionals ((G.boundaryData η).variables ι) StateRing := by
  have hinc : ∀ (c : _) (v : _),
      boundaryInclusion G η (ι := ι) ⟨Sum.inr c, v⟩ = ⟨Sum.inr c, v⟩ := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro pre post (⟨_, _, r⟩ | i) v v'
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, hinc]
      exact hF.1 _ _ (Sum.inr i) v v'
  · rintro pre post (⟨_, _, r⟩ | i) c v
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, hinc]
      exact hF.2.1 _ _ (Sum.inr i) c v
  · rintro pre post ⟨⟨_, _, r⟩ | i, v⟩ ⟨⟨_, _, r'⟩ | j, w⟩
    · exact (r : Empty).elim
    · exact (r : Empty).elim
    · exact (r' : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, hinc]
      exact hF.2.2 _ _ ⟨Sum.inr i, v⟩ ⟨Sum.inr j, w⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The extension of a conjugation to residual fields commutes with a constant factor on formal
functionals symmetric in their letters. -/
theorem extendToResidual_smul
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) (a : StateRing)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G F) :
    extendToResidual G η u (a • F) = a • extendToResidual G η u F := by
  funext l
  set R := l.filter fun x => (boundaryPart? G η x).isNone
  have hs : IsWordSymmetric (G.boundaryData η)
      fun b => F (b.map (boundaryInclusion G η) ++ R) := by
    intro pre post inA v w x y q α
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact hw _ _ inA v w x y q α
  have h := congrFun ((hu _ (boundarySlice_mem hF R) hs).2.2.2.1 a)
    (l.filterMap (boundaryPart? G η))
  show _ * u (a • fun b => F (b.map (boundaryInclusion G η) ++ R)) _ = _
  rw [h, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Gauge equivalence does not see invertible constant factors**: each of two equivalent states
may be given its own, as the torsions in two coordinate systems on the residual fields. -/
theorem areGaugeEquivalent_smul_smul {Ψ Ψ' : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G Ψ)
    {κ κ' : StateRing} (hκ : IsUnit κ) (hκ' : IsUnit κ')
    (h : AreGaugeEquivalent G η V oN Ψ Ψ') :
    AreGaugeEquivalent G η V oN (κ • Ψ) (κ' • Ψ') := by
  obtain ⟨u, z, ξ, hu, hz, hξ, hξw, hξd, he⟩ := h
  obtain ⟨d, hd⟩ := hκ'
  refine ⟨u, κ * z * (d⁻¹ : StateRingˣ), κ • ξ, hu, (hκ.mul hz).mul (Units.isUnit _),
    Submodule.smul_mem _ κ hξ, ?_, fun l hl => ?_, ?_⟩
  · intro pre post inA v w x y q α
    exact (congrArg (κ * ·) (hξw pre post inA v w x y q α)).trans (mul_left_comm κ _ _)
  · exact (congrArg (κ * ·) (hξd l hl)).trans (mul_zero κ)
  · rw [extendToResidual_smul hu κ hΨ hw, masterOperator_smul, ← he, smul_sub, smul_smul,
      smul_smul, mul_assoc (κ * z), ← hd, Units.inv_mul, mul_one]

end QuantisationTheory.BVBFV.StateScaling
