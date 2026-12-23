/-
The contractions along a seam of the sums over graphs with marked variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Induction
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Reduction
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The contractions of the sums with marked variables

The contractions along a seam of the sums over graphs in which given variables of the two pieces
lie in no component form a family of functions of two lists.  The member without marks is the
contraction of the states, formal in each list, and at each order a member vanishes as soon as the
marked variables are many.  So if cancelling the pairs of the seam at a residual coordinate stays
in the family up to products with functionals of one entry, the pairing of the states along the
seam has a fibre integral.

## Main definitions

* `QuantisationTheory.BVBFV.MarkedContractible`: all these sums can be contracted along the seam.
* `QuantisationTheory.BVBFV.contractionFamily`: their contractions.

## Main results

* `QuantisationTheory.BVBFV.coeff_contractionFamily_eq_zero`
* `QuantisationTheory.BVBFV.cancelledBounds_of_rules`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A functional that follows the real combinations which a formal functional follows is formal. -/
theorem mem_formalFunctionals_of_combination {W : GradedSpace}
    {f φ : List W.Point → StateRing} (hf : f ∈ formalFunctionals W StateRing)
    (h : ∀ (a a' as : List W.Point) (r r' : ℝ), W.listDegree a = W.listDegree as →
      W.listDegree a' = W.listDegree as →
      (∀ l, f (l ++ as) = r • f (l ++ a) + r' • f (l ++ a')) → φ as = r • φ a + r' • φ a') :
    φ ∈ formalFunctionals W StateRing := by
  refine ⟨fun pre post j v v' => ?_, fun pre post j r v => ?_, fun pre post x y => ?_⟩
  · simpa using h (pre ++ ⟨j, v⟩ :: post) (pre ++ ⟨j, v'⟩ :: post) (pre ++ ⟨j, v + v'⟩ :: post)
      1 1 (by simp [GradedSpace.listDegree]) (by simp [GradedSpace.listDegree]) fun l => by
        rw [one_smul, one_smul, ← List.append_assoc, hf.1, List.append_assoc, List.append_assoc]
  · simpa using h (pre ++ ⟨j, v⟩ :: post) (pre ++ ⟨j, v⟩ :: post) (pre ++ ⟨j, r • v⟩ :: post)
      r 0 (by simp [GradedSpace.listDegree]) (by simp [GradedSpace.listDegree]) fun l => by
        rw [← List.append_assoc, hf.2.1, List.append_assoc, zero_smul, add_zero]
  · rw [koszulSign_mul_eq_smul]
    simpa using h (pre ++ y :: x :: post) (pre ++ y :: x :: post) (pre ++ x :: y :: post)
      ((((W.degree x.1 * W.degree y.1).negOnePow : ℤˣ) : ℤ)) 0
      (by simp [GradedSpace.listDegree]; ring) (by simp [GradedSpace.listDegree]; ring) fun l => by
        rw [← List.append_assoc, hf.2.2, List.append_assoc, koszulSign_mul_eq_smul, zero_smul,
          add_zero]

section Variables

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- A residual coordinate, or a field of one letter in the given part of the boundary. -/
def isMarkedVariable (inA : Bool) (x : (G.variables ι).Point) : Prop :=
  isResidualVariable x = true ∨ isLetterVariable inA x = true

/-- The weight of a variable against the marks in the given part of the boundary. -/
def markWeight (inA : Bool) (x : (G.variables ι).Point) : ℕ :=
  compositeWeight x + sideWeight (!inA) x

/-- Marked variables are residual or of one letter, not both, and have no weight. -/
theorem countP_marked {inA : Bool} {ys : List (G.variables ι).Point}
    (h : ∀ x ∈ ys, isMarkedVariable inA x) :
    ys.length = ys.countP isResidualVariable + ys.countP (isLetterVariable inA) ∧
      (ys.map compositeWeight).sum = 0 ∧ (ys.map (sideWeight (!inA))).sum = 0 := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    suffices hx : ((isResidualVariable x).toNat + (isLetterVariable inA x).toNat = 1) ∧
        compositeWeight x = 0 ∧ sideWeight (!inA) x = 0 by
      simp only [List.map_cons, List.sum_cons, h2, h3, hx.2, add_zero, and_true,
        List.countP_cons, List.length_cons]
      cases hr : isResidualVariable x <;> cases hl : isLetterVariable inA x <;>
        simp_all <;> omega
    have hp := h x List.mem_cons_self
    rcases hb : CompositeIndex.block? x.1 with _ | ⟨b, I⟩
    · simp [isResidualVariable, isLetterVariable, compositeWeight, sideWeight, hb]
    · simp only [isMarkedVariable, isResidualVariable, isLetterVariable, hb, Option.isNone_some,
        Bool.false_eq_true, false_or, decide_eq_true_eq] at hp
      simp [isResidualVariable, isLetterVariable, compositeWeight, sideWeight, hb, hp.1, hp.2]

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {V : Interaction n M ι}

/-- **Without marks the sum is the state.** -/
theorem markedSum_nil_eq_feynmanState :
    markedSum oM oN V ([] : List (G.variables ι).Point) = feynmanState V G oM oN := by
  funext l
  refine Eq.trans ?_ (markedState_free (m := fun _ : Fin l.length => PairMark.free) fun _ => rfl)
  refine (markedState_eq_seamMarked (List.ext_getElem (by simp) fun j h1 h2 => ?_)).symm
  simp

/-- **A sum with many marked variables vanishes at an order.** -/
theorem coeff_markedSum_eq_zero_of_marked {inA : Bool} {K : ℕ}
    {ys : List (G.variables ι).Point} (hys : ∀ x ∈ ys, isMarkedVariable inA x)
    {l₀ l : List (G.variables ι).Point} (hl₀ : ∀ x ∈ l₀, markWeight inA x = 0)
    (h : 2 * (K * maxArity V) + (l.map (markWeight inA)).sum < ys.length) :
    PowerSeries.coeff K (markedSum oM oN V ys (l₀ ++ l)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := countP_marked hys
  have hw : ∀ (f : (G.variables ι).Point → ℕ), (∀ x, f x ≤ markWeight inA x) →
      (l₀.map f).sum = 0 := fun f hf =>
    List.sum_eq_zero fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact Nat.le_zero.1 ((hf x).trans (hl₀ x hx).le)
  have hc := hw compositeWeight fun x => Nat.le_add_right _ _
  have hs := hw (sideWeight (!inA)) fun x => Nat.le_add_left _ _
  have hl : (l.map (markWeight inA)).sum =
      (l.map compositeWeight).sum + (l.map (sideWeight (!inA))).sum := List.sum_map_add
  by_cases hr : K * maxArity V + (l.map compositeWeight).sum < ys.countP isResidualVariable
  · refine coeff_markedSum_eq_zero_of_residual ys _ ?_
    simpa [List.map_append, List.sum_append, h2, hc] using hr
  · refine coeff_markedSum_eq_zero_of_letter inA ys _ ?_
    simp only [List.map_append, List.sum_append, h3, hs, zero_add]
    omega

end Variables

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type} (V₁ : Interaction n P₁.M ι) (V₂ : Interaction n P₂.M ι)

/-- The sums over the graphs of the two pieces with marked variables can all be contracted along
the seam. -/
def MarkedContractible : Prop :=
  ∀ (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point),
    SeamContractible G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
      (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂)

variable [Fintype ι]

open Classical in
/-- The contraction of the sums with the marked variables `Y₁` and `Y₂`. -/
def contractionFamily (Y₁ : List (c₁.gaugeData.variables ι).Point)
    (Y₂ : List (c₂.gaugeData.variables ι).Point) (a : List (c₁.gaugeData.variables ι).Point)
    (b : List (c₂.gaugeData.variables ι).Point) : StateRing :=
  if h : ∃ w, IsCompositeSeamContraction G
      (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
      (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a b w then h.choose else 0

variable {G c₁ c₂ V₁ V₂} (hcon : MarkedContractible G c₁ c₂ V₁ V₂)
include hcon

/-- It is the contraction. -/
theorem isCompositeSeamContraction_contractionFamily
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point) :
    IsCompositeSeamContraction G (markedSum P₁.orientation P₁.boundaryOrientation V₁ Y₁)
      (markedSum P₂.orientation P₂.boundaryOrientation V₂ Y₂) a b
      (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a b) := by
  rw [contractionFamily, dif_pos (exists_isCompositeSeamContraction (hcon Y₁ Y₂) a b)]
  exact Exists.choose_spec _

/-- **With many marked variables the contraction vanishes at an order.** -/
theorem coeff_contractionFamily_eq_zero
    {Y₁ : List (c₁.gaugeData.variables ι).Point} {Y₂ : List (c₂.gaugeData.variables ι).Point}
    (h₁ : ∀ x ∈ Y₁, isMarkedVariable false x) (h₂ : ∀ x ∈ Y₂, isMarkedVariable true x) (K : ℕ)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point)
    (h : 2 * (maxArity V₁ + maxArity V₂) * K + (a.map (markWeight false)).sum +
      (b.map (markWeight true)).sum < Y₁.length + Y₂.length) :
    PowerSeries.coeff K (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a b) = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨m, hm⟩ := (hcon Y₁ Y₂).vanish a K
  rw [coeff_eq_contractionCoeff (hcon Y₁ Y₂)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a b) hm e]
  refine (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)).trans rfl
  have hK : K' ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')
  have hsplit : 2 * (K * maxArity V₁) + (a.map (markWeight false)).sum < Y₁.length ∨
      2 * (K * maxArity V₂) + (b.map (markWeight true)).sum < Y₂.length := by
    have : 2 * (maxArity V₁ + maxArity V₂) * K =
      2 * (K * maxArity V₁) + 2 * (K * maxArity V₂) := by ring
    omega
  rcases hsplit with hY | hY
  · refine seamTerm_eq_zero_left (hcon Y₁ Y₂) fun q β => ?_
    have hmul : K' * maxArity V₁ ≤ K * maxArity V₁ := Nat.mul_le_mul_right _ hK
    rw [coeff_markedSum_eq_zero_of_marked h₁ (fun x hx => ?_) (by omega)]
    · rfl
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
      rfl
  · refine seamTerm_eq_zero_right (hcon Y₁ Y₂) fun q α => ?_
    have hmul : (K - K') * maxArity V₂ ≤ K * maxArity V₂ :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [coeff_markedSum_eq_zero_of_marked h₂ (fun x hx => ?_) (by omega)]
    · rfl
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
      rfl

/-- **The cancelled contraction is bounded**, given what cancelling the pairs of the seam at a
residual coordinate does to the family. -/
theorem cancelledBounds_of_rules
    (hL : ∀ Y₁ Y₂ y, (∀ x ∈ Y₁, isMarkedVariable false x) → (∀ x ∈ Y₂, isMarkedVariable true x) →
      isResidualVariable y = true →
      IsReached (isMarkedVariable false) (isMarkedVariable true)
        (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
        (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
        (strippedLeft (seamCross G c₁ c₂) y (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)))
    (hR : ∀ Y₁ Y₂ z, (∀ x ∈ Y₁, isMarkedVariable false x) → (∀ x ∈ Y₂, isMarkedVariable true x) →
      isResidualVariable z = true →
      IsReached (isMarkedVariable false) (isMarkedVariable true)
        (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
        (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
        (strippedRight (seamCross G c₁ c₂) z (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂))) :
    (∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        (contractionFamily G c₁ c₂ V₁ V₂ [] []) [] []) = 0) ∧
    ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂))
            (contractionFamily G c₁ c₂ V₁ V₂ [] []) a b) = 0 := by
  have hres : ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ),
      ∀ x ∈ (res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂),
        Sum.elim (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
          x := by
    intro res x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨⟨⟨u, i, r | r⟩, v⟩, -, rfl⟩ := hx <;> rfl
  have key := fun res K a b => coeff_strippedAll_eq_zero (C := 2 * (maxArity V₁ + maxArity V₂))
    (f₁ := markWeight false) (f₂ := markWeight true) (isParityZero_seamCross G c₁ c₂) hL hR
    (fun Y₁ Y₂ h₁ h₂ => coeff_contractionFamily_eq_zero hcon h₁ h₂)
    ((List.map (residualEntry G c₁ c₂) res).map (residualSide G c₁ c₂)) (hres res) K a b
  exact ⟨fun y y' => key [y, y'] 0 [] [] (by simp),
    fun a b K => ⟨2 * (maxArity V₁ + maxArity V₂) * K + (a.map (markWeight false)).sum +
      a.length + ((b.map (markWeight true)).sum + b.length), fun res hlen =>
        key res K a b (by simpa using hlen)⟩⟩

variable (hf₁ : feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation ∈
    formalFunctionals (c₁.gaugeData.variables ι) StateRing)
  (hf₂ : feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation ∈
    formalFunctionals (c₂.gaugeData.variables ι) StateRing)
include hf₁ hf₂

/-- **The contraction of the states is formal in each list.** -/
theorem isBiformal_contractionFamily :
    IsBiformal (contractionFamily G c₁ c₂ V₁ V₂ [] []) := by
  have hw := isCompositeSeamContraction_contractionFamily hcon [] []
  refine ⟨fun b => mem_formalFunctionals_of_combination hf₁ fun a a' as r r' hd hd' h => ?_,
    fun a => mem_formalFunctionals_of_combination hf₂ fun b b' bs r r' _ _ h => ?_⟩
  · exact contraction_combination_left (hcon [] []) (hw a b) (hw a' b) (hw as b) hd hd' fun l => by
      rw [markedSum_nil_eq_feynmanState]
      exact h l
  · exact contraction_combination_right (hcon [] []) (hw a b) (hw a b') (hw a bs) fun l => by
      rw [markedSum_nil_eq_feynmanState]
      exact h l

end QuantisationTheory.BVBFV

end
