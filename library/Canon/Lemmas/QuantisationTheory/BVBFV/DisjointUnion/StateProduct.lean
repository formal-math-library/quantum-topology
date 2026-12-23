/-
The state of a disjoint union is the product of the states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.FeynmanProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.TorsionFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ValueProduct

/-!
# The states of a disjoint union

The residual action of a union space is the sum of those of the pieces, so with the sums over
graphs the whole series is the product of those of the pieces, and with the torsion factors so
are the normalised states.

## Main results

* `QuantisationTheory.BVBFV.Union.residualAction_union`: the action is the sum.
* `QuantisationTheory.BVBFV.Union.state_union`: the series is the product.
* `QuantisationTheory.BVBFV.Union.exists_isProductState_isNormalisedState`: **the product of two
  states is a state of the union.**
-/

open scoped Manifold ContDiff
open Set Function Module
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  [IsEmpty G.S] {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂} {W : ResidualSpace P}
  {r : W.Res ≃ W₁.Res ⊕ W₂.Res} (hW : IsUnionSpace G W₁ W₂ W r)

omit [IsEmpty G.S] in
include hW in
/-- The coefficient of the action on the coordinates of one piece or of two. -/
theorem actionCoefficient_union [DecidableEq ι] (x y : Bool × ι × W.Res) :
    W.actionCoefficient x y =
      match r x.2.2, r y.2.2 with
      | Sum.inl a, Sum.inl b => W₁.actionCoefficient (x.1, x.2.1, a) (y.1, y.2.1, b)
      | Sum.inr a, Sum.inr b => W₂.actionCoefficient (x.1, x.2.1, a) (y.1, y.2.1, b)
      | _, _ => 0 := by
  obtain ⟨c, i, s⟩ := x
  obtain ⟨c', j, s'⟩ := y
  have hs := hW.2.1 s
  have hs' := hW.2.1 s'
  have hd := hW.2.2.2.2.1 s s'
  have hd' := hW.2.2.2.2.1 s' s
  rcases hr : r s with a | a <;> rcases hr' : r s' with b | b <;>
    simp only [hr, hr', Sum.elim_inl, Sum.elim_inr] at hs hs' hd hd' <;>
    cases c <;> cases c' <;>
    simp only [ResidualSpace.actionCoefficient, hs, hs', hd, hd', mul_zero, ite_self]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
include hW in
/-- **The residual action of a union space is the sum.** -/
theorem residualAction_union :
    (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) =
      comap (leftMap ι hW) W₁.residualAction + comap (rightMap ι hW) W₂.residualAction := by
  funext l
  rw [Pi.add_apply]
  by_cases hl : l.length = 2
  swap
  · rw [residualAction_eq_zero W l hl, comap_eq_zero_of_length _ (residualAction_eq_zero W₁) l hl,
      comap_eq_zero_of_length _ (residualAction_eq_zero W₂) l hl, add_zero]
  obtain ⟨⟨y | a, u⟩, ⟨z | b, v⟩, rfl⟩ := List.length_eq_two.1 hl <;>
    rw [comap_pair, comap_pair]
  · refine (residualAction_pair W y z u v).trans ?_
    have h := actionCoefficient_union hW y z
    rcases hy : r y.2.2 with a | a <;> rcases hz : r z.2.2 with b | b <;>
      simp [GradedMap.apply, restrictionParts, hy, hz, h]
    all_goals exact (residualAction_pair _ _ _ _ _).symm
  · rw [(residualAction_inr W b v _).2]
    refine ((congrArg₂ (· + ·) (List.sum_eq_zero ?_) (List.sum_eq_zero ?_)).trans (add_zero 0)).symm
    all_goals
      intro t ht
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
      exact List.sum_singleton.trans (residualAction_inr _ _ _ x).2
  all_goals
    rw [(residualAction_inr W a u _).1]
    refine ((congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)).symm
    all_goals
      refine List.sum_singleton.trans (List.sum_eq_zero fun t ht => ?_)
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
      exact (residualAction_inr _ _ _ x).1

variable {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
  (h : IsBFOrSplitChernSimons V S Z)

include h hW in
/-- **The series of a union space is the product of those of the pieces.** -/
theorem state_union :
    W.state (V P) = mul (comap (leftMap ι hW) (W₁.state (V P₁)))
      (comap (rightMap ι hW) (W₂.state (V P₂))) := by
  have e₁ : ∀ b, twist b (comap (leftMap ι hW) (W₁.residualAction (ι := ι))) =
      comap (leftMap ι hW) W₁.residualAction := fun b => by
    rw [← comap_twist, twist_residualAction]
  have e₂ : ∀ b, twist b (comap (rightMap ι hW) (W₂.residualAction (ι := ι))) =
      comap (rightMap ι hW) W₂.residualAction := fun b => by
    rw [← comap_twist, twist_residualAction]
  simp only [ResidualSpace.state]
  rw [residualAction_union hW, exp_add e₁ e₂, feynmanState_union hW h, comap_mul, comap_mul,
    comap_exp _ (twist_residualAction W₁), comap_exp _ (twist_residualAction W₂)]
  set A := exp (comap (leftMap ι hW) (W₁.residualAction (ι := ι)))
  set B := exp (comap (rightMap ι hW) (W₂.residualAction (ι := ι)))
  set F := comap (leftMap ι hW)
    (feynmanState (V P₁) W₁.gaugeData P₁.orientation P₁.boundaryOrientation)
  rw [mul_assoc' A B, ← mul_assoc' B F, mul_comm_of_even (twist_exp e₂) F, mul_assoc' F B,
    ← mul_assoc' A F]

omit [Fintype ι] [DecidableEq ι] in
/-- A restriction keeps the weights. -/
theorem variableWeight_restrictionParts {Q : PolarisedManifold n} {W' : ResidualSpace Q}
    {g : Q.N → P.N} (hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g) (ha : Q.aPart = g ⁻¹' P.aPart)
    {res : W.Res → Option W'.Res} (hres : ∀ s s', res s = some s' → W'.deg s' = W.deg s) :
    ∀ x, ∀ y ∈ (restrictionParts (ι := ι) g hg ha res hres).apply x,
      variableWeight y ≤ variableWeight x := by
  rintro ⟨⟨b, i, s⟩ | c, v⟩ y hy <;>
    simp only [GradedMap.apply, restrictionParts, List.map_map, List.mem_map, List.map_cons,
      List.map_nil, List.mem_singleton] at hy
  · obtain ⟨s', -, rfl⟩ := hy
    exact le_rfl
  · subst hy
    exact le_rfl

include h hW in
/-- **The product of two normalised states is a normalised state of the union**, if the torsion
of the union exists in all bases. -/
theorem exists_isProductState_isNormalisedState
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    {ψ₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → LaurentSeries ℂ}
    {ψ₂ : List (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg).Point → LaurentSeries ℂ}
    (h₁ : IsNormalisedState (V P₁) W₁ ψ₁) (h₂ : IsNormalisedState (V P₂) W₂ ψ₂) :
    ∃ ψ, IsProductState G r ψ₁ ψ₂ ψ ∧ IsNormalisedState (V P) W ψ := by
  obtain ⟨κ₁, f₁, hκ₁, hf₁, rfl⟩ := h₁
  obtain ⟨κ₂, f₂, hκ₂, hf₂, rfl⟩ := h₂
  refine ⟨_, ⟨boundaryLeft G, boundaryRight G, contMDiff_boundaryLeft G, contMDiff_boundaryRight G,
      aPart_left G, aPart_right G, deg_left hW, deg_right hW, outer_boundaryLeft G,
      outer_boundaryRight G, rfl⟩,
    κ₁ * κ₂, mul (comap (leftMap ι hW) f₁) (comap (rightMap ι hW) f₂),
    isTorsionFactor_union htorsion hW hκ₁ hκ₂, ?_, ?_⟩
  · rw [state_union hW h]
    exact isValueAtOne_mul
      ((hasWeightBound_state (V P₁) (three_le_arity h P₁) W₁).comap _
        (variableWeight_restrictionParts _ _ _))
      ((hasWeightBound_state (V P₂) (three_le_arity h P₂) W₂).comap _
        (variableWeight_restrictionParts _ _ _))
      (isValueAtOne_comap _ hf₁) (isValueAtOne_comap _ hf₂)
  · simp only [comap_smul, BVBFV.smul_mul', BVBFV.mul_smul', smul_smul]
    rw [mul_comm κ₁ κ₂]

end QuantisationTheory.BVBFV.Union
