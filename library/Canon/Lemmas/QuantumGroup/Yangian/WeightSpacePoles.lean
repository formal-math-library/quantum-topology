/-
The poles of the currents of a Yangian module on its weight spaces.
-/
import Canon.Lemmas.QuantumGroup.Yangian.IntegrableModule

/-!
# Poles on weight spaces

The currents `ξ_i(u)` and `x^±_i(u)` of a finite-dimensional module are rational on each weight
space.  Their poles on the module are the numbers that are a pole on one of the weight spaces.

## Main results

* `QuantumGroup.Yangian.WeightSpacePoles.xPoles_eq_iUnion`
* `QuantumGroup.Yangian.WeightSpacePoles.poleSet_eq_iUnion`
-/

noncomputable section

open LinearRecurrence QuantumGroup.GTL

namespace QuantumGroup.Yangian.WeightSpacePoles

/-- **The poles of a series of linear maps** are its poles on subspaces that span the space, if only
finitely many of them are nonzero. -/
theorem poles_eq_iUnion {M N ι : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (c : ℕ → M →ₗ[ℂ] N) {p : ι → Submodule ℂ M} (hp : ⨆ i, p i = ⊤)
    (hfin : {i | p i ≠ ⊥}.Finite) :
    RationalSeries.poles c = ⋃ i, RationalSeries.poles fun r => (c r).domRestrict (p i) := by
  classical
  have hgen {g : Polynomial ℂ} (i : ι) : IsGeneratingPoly g (fun r => (c r).domRestrict (p i)) ↔
      ∀ h, p i ≤ LinearMap.ker (evalSeq c (h * g)) :=
    isGeneratingPoly_iff.trans <| forall_congr' fun h =>
      (Iff.of_eq <| congrArg (· = 0) <|
        (map_evalSeq (LinearMap.lcomp ℂ N (p i).subtype) c _).symm).trans
        (LinearMap.ext_iff.trans Subtype.forall)
  refine Set.Subset.antisymm (fun a ha => by_contra fun h => ?_) <|
    Set.iUnion_subset fun i a ha g hg => ha g <| (hgen i).2 fun h => by
      rw [isGeneratingPoly_iff.1 hg h, LinearMap.ker_zero]
      exact le_top
  have hex : ∀ i, ∃ g : Polynomial ℂ, (∀ h, p i ≤ LinearMap.ker (evalSeq c (h * g))) ∧
      g.eval a ≠ 0 := fun i => by
    by_contra! h'
    exact h (Set.mem_iUnion.2 ⟨i, fun g hg => h' g ((hgen i).1 hg)⟩)
  choose g hg hga using hex
  have h0 := ha (∏ i ∈ hfin.toFinset, g i)
    (isGeneratingPoly_iff.2 fun h => LinearMap.ker_eq_top.1 (top_le_iff.1 ?_))
  · rw [Polynomial.eval_prod] at h0
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hga i) h0
  · rw [← hp]
    refine iSup_le fun i => ?_
    by_cases hi : p i = ⊥
    · rw [hi]
      exact bot_le
    · rw [← Finset.prod_erase_mul _ _ (hfin.mem_toFinset.2 hi), ← mul_assoc]
      exact hg i _

variable {I : Type*} [Finite I] {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- The poles of a series of operators on the module are its poles on the weight spaces. -/
theorem poles_eq_iUnion_weightSpace (c : ℕ → Module.End ℂ V) :
    RationalSeries.poles c =
      ⋃ μ, RationalSeries.poles fun r => (c r).domRestrict (weightSpace C ħ V μ) := by
  cases nonempty_fintype I
  refine poles_eq_iUnion c (top_le_iff.1 ?_)
    IntegrableModule.finite_weights_of_finiteDimensional
  exact (iSup_weightSpace_eq_top C ħ V).ge.trans (iSup_le fun μ => le_iSup (weightSpace C ħ V) _)

variable (C ħ V) in
/-- **The poles of `x^±_i(u)`** on a finite-dimensional module are its poles on the weight
spaces. -/
theorem xPoles_eq_iUnion (s : Bool) (i : I) : xPoles C ħ V s i =
    ⋃ μ, RationalSeries.poles fun r => (ħ • xOp C ħ V s i r).domRestrict (weightSpace C ħ V μ) :=
  poles_eq_iUnion_weightSpace _

variable (C ħ V) in
/-- **The set `σ(V)`** of a finite-dimensional module consists of the poles of the `ξ_i(u)^{±1}` and
the `x^±_i(u)` on the weight spaces. -/
theorem poleSet_eq_iUnion : poleSet C ħ V = ⋃ μ, ⋃ i,
    (RationalSeries.poles fun r => (ħ • xiOp C ħ V i r).domRestrict (weightSpace C ħ V μ)) ∪
    (RationalSeries.poles fun r => (xiInvOp C ħ V i r).domRestrict (weightSpace C ħ V μ)) ∪
    ⋃ s, RationalSeries.poles fun r => (ħ • xOp C ħ V s i r).domRestrict (weightSpace C ħ V μ) := by
  rw [Set.iUnion_comm]
  refine Set.iUnion_congr fun i => ?_
  rw [Set.iUnion_union_distrib, Set.iUnion_union_distrib, Set.iUnion_comm]
  exact congrArg₂ _ (congrArg₂ _ (poles_eq_iUnion_weightSpace _) (poles_eq_iUnion_weightSpace _))
    (Set.iUnion_congr fun s => poles_eq_iUnion_weightSpace _)

end QuantumGroup.Yangian.WeightSpacePoles
