/-
The states of two pieces can be contracted along a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Family
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ExpansionKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.GraphKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ManyFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The pairing of the states of two pieces along a seam

For any gauge fixings of two pieces the sums over graphs with marked variables can be contracted
along a seam: kernels are given by the graphs, and many fields on the seam give zero at each
order.  So the pairing along the seam of the states exists.

## Main results

* `QuantisationTheory.BVBFV.markedContractible`
* `QuantisationTheory.BVBFV.exists_isCompositeSeamPairing_feynmanState`
-/

open Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type} (V₁ : Interaction n P₁.M ι) (V₂ : Interaction n P₂.M ι)

/-- **Fields on the seam more than a bound, which only counts letters and residual coordinates,
give zero.** -/
theorem coeff_markedSum_seamB_eq_zero_of_lt (ys a : List (c₁.gaugeData.variables ι).Point) {K k : ℕ}
    (hk : K * maxArity V₁ + ((ys ++ a).map (sideWeight true)).sum +
      (ys ++ a).countP isResidualVariable < k) {K' : ℕ} (hK' : K' ≤ K) (i : Fin k → ι)
    (q : Fin k → Fin (n + 1)) (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)) :
    PowerSeries.coeff K' (markedSum P₁.orientation P₁.boundaryOrientation V₁ ys
      (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0 := by
  refine coeff_markedSum_eq_zero_of_manyLetters false ys _ ?_
  set seam := List.ofFn fun r => seamVariableB (c₁ := c₁) G (i r) (β r)
  have hK : K' * maxArity V₁ ≤ K * maxArity V₁ := Nat.mul_le_mul_right _ hK'
  have h1 : (seam.map (sideWeight true)).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
    rfl
  have h2 : seam.countP isResidualVariable = 0 := List.countP_eq_zero.2 fun y hy => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
    exact Bool.false_ne_true
  have h3 : seam.countP (isLetterVariable false) = k := by
    refine (List.countP_eq_length.2 fun y hy => ?_).trans List.length_ofFn
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
    rfl
  simp only [Bool.not_false, List.map_append, List.sum_append, List.countP_append, h1, h2, h3]
    at hk ⊢
  omega

/-- **Many fields on the seam give zero at each order.** -/
theorem exists_coeff_markedSum_seamB_eq_zero (ys a : List (c₁.gaugeData.variables ι).Point)
    (K : ℕ) : ∃ m, ∀ k, m < k → ∀ K' ≤ K, ∀ (i : Fin k → ι) (q : Fin k → Fin (n + 1))
      (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)),
      PowerSeries.coeff K' (markedSum P₁.orientation P₁.boundaryOrientation V₁ ys
        (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0 :=
  ⟨_, fun _ hk _ hK' i q β =>
    coeff_markedSum_seamB_eq_zero_of_lt G c₁ V₁ ys a hk hK' i q β⟩

/-- **All sums with marked variables of two pieces can be contracted along the seam.** -/
theorem markedContractible : MarkedContractible G c₁ c₂ V₁ V₂ := fun Y₁ Y₂ =>
  seamContractible_of_expansions (exists_coeff_markedSum_seamB_eq_zero G c₁ V₁ Y₁)
    (fun a _ i K => hasSeamExpansion_seamB (K := K) (G := G) i Y₁ a)
    fun b _ i K => hasSeamExpansion_seamA (K := K) (G := G) i Y₂ b

/-- **The states of two pieces can be contracted along the seam.** -/
theorem seamContractible_feynmanState :
    SeamContractible G (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) := by
  have h := markedContractible G c₁ c₂ V₁ V₂ [] []
  rwa [markedSum_nil_eq_feynmanState, markedSum_nil_eq_feynmanState] at h

/-- **The pairing along the seam of the states exists**, for any gauge fixings of the pieces. -/
theorem exists_isCompositeSeamPairing_feynmanState [Fintype ι] :
    ∃ F, IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F :=
  exists_isCompositeSeamPairing_of_contractible (seamContractible_feynmanState G c₁ c₂ V₁ V₂)
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₁ V₁ gf₁ c₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₂ V₂ gf₂ c₂))

end QuantisationTheory.BVBFV
