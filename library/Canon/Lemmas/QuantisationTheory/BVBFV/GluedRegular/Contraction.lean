/-
The contraction along a seam has regular coefficients.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamTermRegular
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contractible
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Feynman

/-!
# The contraction of two pieces is regular

At a given order the contraction along the seam is a sum over boundedly many seam fields and
finitely many powers of `ħ`, bounds that depend only on the words of the fields.  So it is a
finite sum of terms of the contraction, hence a regular functional of the glued fields.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.hasRegularContraction_of_hasLogTerms`
* `QuantisationTheory.BVBFV.GluedRegular.hasRegularContraction_feynmanState`
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
  [Fintype ι] {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂}

/-- **The contraction of two series with regular dependences is regular.** -/
theorem hasRegularContraction_of_hasLogTerms (hn : 1 ≤ n)
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    (hcon : SeamContractible G f₁ f₂)
    (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
    (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing)
    (hlog₁ : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ) (e : ℤ)
      (r : List ((Bool × ι × c₁.gaugeData.Res) × ℝ)),
      HasLogTerms (aPart := P₁.aPart) P₁.boundaryOrientation c fun q β => (PowerSeries.coeff K
        (f₁ (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (hlog₂ : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ) (e : ℤ)
      (r : List ((Bool × ι × c₂.gaugeData.Res) × ℝ)),
      HasLogTerms (aPart := P₂.aPart) P₂.boundaryOrientation c fun q β => (PowerSeries.coeff K
        (f₂ (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e)
    (hvanish : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ)
      (r : List ((Bool × ι × c₁.gaugeData.Res) × ℝ)), ∃ m, ∀ (q : Fin l → ℕ)
      (β : ∀ a, KindForms n P₁.N P₁.aPart ((c a).inDegree (q a))),
      VanishesBeyond G f₁ (variableList r (fun a => (c a).inDegree (q a)) β) K m)
    (hfin : ∀ (l : ℕ) (c : Fin l → WordKind ι) (K : ℕ)
      (r : List ((Bool × ι × c₁.gaugeData.Res) × ℝ)), ∃ S : Finset ℤ, ∀ e ∉ S, ∀ (q : Fin l → ℕ)
      (β : ∀ a, KindForms n P₁.N P₁.aPart ((c a).inDegree (q a))),
      (PowerSeries.coeff K (f₁ (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e = 0)
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : ∀ a b, IsCompositeSeamContraction G f₁ f₂ a b (w a b)) :
    HasRegularContraction G w := by
  classical
  intro r₁ r₂ k₁ k₂ c K e s
  obtain ⟨m, hm⟩ := hvanish k₁ (fun a => c (Fin.castAdd k₂ a)) K r₁
  choose S hS using fun (k : ℕ) (i : Fin k → ι) (K' : ℕ) => hfin (k + k₁)
    (Fin.append (letterKinds false i) fun a => c (Fin.castAdd k₂ a)) K' r₁
  have key := hasLogTerms_finsetSum (aPart := P.aPart) (oN := P.boundaryOrientation) (c := c)
    (Finset.range (m + 1)) fun k _ => HasLogTerms.const_mul
      (hasLogTerms_finsetSum (Finset.univ : Finset (Fin k → ι)) fun i _ =>
        hasLogTerms_finsetSum (Finset.range (K + 1)) fun K' _ =>
          hasLogTerms_finsetSum (S k i K') fun e₁ _ =>
            hasLogTerms_seamTerm G hn hf₁ hf₂ hlog₁ hlog₂ i K' (K - K') e₁ (e - e₁ - k) r₁ r₂ c s)
      ((Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ))
  refine cast (congrArg _ (funext fun q => funext fun β => ?_)) key.isLogSum
  rw [coeff_eq_contractionCoeff hcon (hw _ _) (hm _ _) e, contractionCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Finset.mul_sum (a := s _)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K' _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) (finsum_eq_sum_of_support_subset _ fun e₁ he => ?_).symm
  by_contra h
  refine he (seamTerm_eq_zero_left hcon fun u βs => ?_)
  obtain ⟨β', -, -, hval⟩ := exists_apply_seamPoints G hf₁ (inA := false)
    G.seam₁_spec.2.2.2.2 i K' e₁ r₁ (fun a => c (Fin.castAdd k₂ a)) (fun r => (u r : ℕ)) βs
    (fun a => q (Fin.castAdd k₂ a)) fun a => leftKind G _ (β (Fin.castAdd k₂ a))
  exact hval.trans (mul_eq_zero_of_right _ (hS k i K' e₁ h _ β'))

omit [Fintype ι] in
/-- A function of residual variables and fields that does not see the fields. -/
theorem map_variableList_congr {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ρ : Type}
    {deg : ρ → ℕ} {l : ℕ} {kd kd' : Fin l → FieldKind ι} (r : List ((Bool × ι × ρ) × ℝ))
    {β : ∀ a, KindForms n N aPart (kd a)} {β' : ∀ a, KindForms n N aPart (kd' a)} {α : Type*}
    (f : (compositeSpace n N ι ρ aPart deg).Point → α)
    (h : ∀ a, f ⟨Sum.inr (kd a), β a⟩ = f ⟨Sum.inr (kd' a), β' a⟩) :
    (variableList r kd β).map f = (variableList r kd' β').map f := by
  simp only [variableList, List.map_append, List.map_ofFn]
  exact congrArg (_ ++ ·) (congrArg List.ofFn (funext h))

variable (c₁ c₂) in
/-- **The contraction of the Feynman series of two pieces is regular.** -/
theorem hasRegularContraction_feynmanState (hn : 1 ≤ n) (V₁ : Interaction n P₁.M ι)
    (V₂ : Interaction n P₂.M ι)
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : ∀ a b, IsCompositeSeamContraction G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) a b (w a b)) :
    HasRegularContraction G w := by
  refine hasRegularContraction_of_hasLogTerms G hn (seamContractible_feynmanState G c₁ c₂ V₁ V₂)
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₁ V₁ gf₁ c₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges_gaugeData P₂ V₂ gf₂ c₂))
    (fun l c K e r => hasLogTerms_coeff_feynmanState hn V₁ (ResidualSpace.ofBases c₁) c K e r)
    (fun l c K e r => hasLogTerms_coeff_feynmanState hn V₂ (ResidualSpace.ofBases c₂) c K e r)
    (fun l c K r => ?_)
    (fun l c K r => exists_finset_coeff_feynmanState_eq_zero V₁ (ResidualSpace.ofBases c₁) c K r)
    hw
  let L₀ : List (c₁.gaugeData.variables ι).Point :=
    variableList r (fun a => (c a).inDegree 0) fun _ => 0
  refine ⟨K * maxArity V₁ + ((L₀.map (sideWeight true)).sum + L₀.countP isResidualVariable),
    fun q β k hk K' hK' i u βs => ?_⟩
  rw [← markedSum_nil_eq_feynmanState]
  refine coeff_markedSum_seamB_eq_zero_of_lt G c₁ V₁ [] _ ?_ hK' i u βs
  have hmap : ∀ {α : Type} (f : (c₁.gaugeData.variables ι).Point → α),
      (∀ a, f ⟨Sum.inr ((c a).inDegree (q a)), β a⟩ =
        f ⟨Sum.inr ((c a).inDegree 0), (0 : KindForms n P₁.N P₁.aPart ((c a).inDegree 0))⟩) →
      (variableList r (fun a => (c a).inDegree (q a)) β : List _).map f = L₀.map f :=
    fun f h => map_variableList_congr (deg := c₁.gaugeData.deg) r f h
  have hc := congrArg (List.countP id) (hmap isResidualVariable fun _ => rfl)
  refine lt_of_eq_of_lt ?_ hk
  rw [List.nil_append, add_assoc]
  exact congrArg _ (congrArg₂ (· + ·) (congrArg List.sum (hmap (sideWeight true) fun _ => rfl))
    ((List.countP_map.symm.trans hc).trans List.countP_map))

end QuantisationTheory.BVBFV.GluedRegular

end
