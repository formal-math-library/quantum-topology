/-
Existence of normalised states and of their pushforwards along reductions.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Order
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Torsion

/-!
# States and pushforwards with the vertex variable set to one

When every monomial of the interaction has at least three fields, a graph with `k` vertices has
at least `(3k - l) / 2` edges for `l` leaves, so its power of `ħ` bounds `k`.  The residual action
keeps such bounds, hence the Feynman series and its fibre integrals have values at one.

## Main results

* `QuantisationTheory.BVBFV.exists_isNormalisedState`: normalised states exist.
* `QuantisationTheory.BVBFV.exists_isPushforwardState`: pushforwards exist.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Graphs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

/-- The weight of a variable: one for a residual variable, the number of letters for a composite
field. -/
def variableWeight {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
    (x : (compositeSpace n N ι ρ aPart deg).Point) : ℕ :=
  x.1.elim (fun _ => 1) fun c => c.2.1.1.length

theorem sum_variableWeight {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    (l.map variableWeight).sum = l.countP (fun x => (CompositeIndex.block? x.1).isNone) +
      (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨_ | c, v⟩ := x <;>
      simp only [List.map_cons, List.sum_cons, ih, variableWeight, List.countP_cons,
        CompositeIndex.block?, Sum.elim_inl, Sum.elim_inr, Option.isNone_none, Option.isNone_some,
        Option.getD_none, Option.getD_some, if_true, Bool.false_eq_true, if_false,
        List.length_nil] <;> omega

variable {V : Interaction n M ι} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A graph has at most as many fields as twice its edges plus its residual variables and one. -/
theorem card_halfEdge_le_edgeCount {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    Fintype.card (HalfEdge V G τ l) ≤
      2 * edgeCount V G τ l P + l.countP (fun x => (CompositeIndex.block? x.1).isNone) + 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (HalfEdge V G τ l))) (fun h => (P h).isLeft)
  have hleaf : (Finset.univ.filter fun h => ¬(P h).isLeft).card ≤
      l.countP (fun x => (CompositeIndex.block? x.1).isNone) := by
    have hcount : (Finset.univ.filter fun a : Fin l.length => (CompositeIndex.block? (l.get a).1).isNone = true).card =
        l.countP (fun x => (CompositeIndex.block? x.1).isNone) := by
      rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
      simp only [Multiset.filter_coe, Multiset.coe_card]
      conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.countP_map]
      rw [← List.countP_eq_length_filter]
      exact List.countP_congr fun a _ => by simp
    refine le_of_le_of_eq ?_ ((Finset.card_map ⟨Sum.inr,
      Sum.inr_injective (α := HalfEdge V G τ l)⟩).trans hcount)
    refine Finset.card_le_card_of_injOn P (fun h hh => ?_) fun h hh h' hh' e => ?_
    · cases hPh : P h with
      | inl x => simp [hPh] at hh
      | inr a =>
        refine Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        obtain ⟨i, r, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := hP.2.1 h a hPh <;> rw [hr] <;> rfl
    · cases hPh : P h with
      | inl x => simp [hPh] at hh
      | inr a =>
        obtain ⟨i, r, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := hP.2.1 h a hPh
        all_goals exact (hP.2.2 a (by rw [hr]; rfl)).unique hPh (e.symm.trans hPh)
  rw [Finset.card_univ] at hsplit
  have he : 2 * edgeCount V G τ l P + 1 ≥ (Finset.univ.filter fun h => (P h).isLeft).card := by
    rw [edgeCount]; omega
  omega

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **The sum over graphs of an interaction of at least cubic monomials bounds the number of
vertices by the power of `ħ`.** -/
theorem hasWeightBound_feynmanState (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (hV : ∀ t, 3 ≤ V.arity t) :
    HasWeightBound variableWeight 1 (feynmanState V G oM oN) := by
  intro l K e he
  rw [feynmanState, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul he)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hτ
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  rw [graphWeight, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  have hE := (ite_ne_right_iff.1 hne).1
  have hc := card_halfEdge_le_edgeCount (Finset.mem_filter.1 hP).2
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  rw [← Nat.cast_sum] at hE
  have h3 : K * 3 ≤ ∑ v, V.arity (τ v) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun v => V.arity (τ v)) 3 fun v _ => hV _
  have hw : (l.map variableWeight).sum =
      l.countP (fun x => (CompositeIndex.block? x.1).isNone) + ∑ b, (blockAt G l b).2.length :=
    (sum_variableWeight l).trans (congrArg _ (sum_length_blockAt G l).symm)
  have hc' : (∑ v, V.arity (τ v)) + ∑ b, (blockAt G l b).2.length ≤ 2 * edgeCount V G τ l P +
      l.countP (fun x => (CompositeIndex.block? x.1).isNone) + 1 := hc
  omega

end Graphs

section Spaces

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The exponential of zero. -/
theorem exp_zero' {G : GradedSpace.{0}} : exp (0 : List G.Point → StateRing) = one := by
  refine (eq_exp (fun b => funext fun k => by simp [twist]) (by simp [one]) fun x l => ?_).symm
  rw [show insertion x (0 : List G.Point → StateRing) = 0 from rfl, zero_mul']
  simp [one]

/-- The residual action gains no vertices. -/
theorem hasWeightBound_residualAction [DecidableEq ι] (W : ResidualSpace P) :
    HasWeightBound variableWeight 0
      (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) := by
  intro l
  by_cases hl : l.length = 2
  swap
  · rw [residualAction_eq_zero W l hl]
    exact hasOrderBound_zero _
  obtain ⟨⟨y | a, u⟩, ⟨z | b, v⟩, rfl⟩ := List.length_eq_two.1 hl <;>
    simp only [ResidualSpace.residualAction]
  · exact (hasOrderBound_constantCoefficient _ _).mono (by
      show (-2 * (-1) : ℤ) ≤ ((1 + (1 + 0) : ℕ) : ℤ) + 0; norm_num)
  all_goals exact hasOrderBound_zero _

variable [Fintype ι] [hd : DecidableEq ι]

/-- **The Feynman series has the bound.** -/
theorem hasWeightBound_state (V : Interaction n P.M ι) (hV : ∀ t, 3 ≤ V.arity t)
    (W : ResidualSpace P) : HasWeightBound variableWeight 1 (W.state V) := by
  have h := (hasWeightBound_residualAction W).exp.mul
    (hasWeightBound_feynmanState P.orientation P.boundaryOrientation hV)
  rw [zero_add] at h
  exact h

/-- The weight of a variable or of a line: one for lines. -/
def lineWeight {ρ' : Type} {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ}
    (x : ((compositeSpace n P.N ι ρ' P.aPart deg').prod (lineSpace de)).Point) : ℕ :=
  x.1.elim (Sum.elim (fun _ => 1) fun c => c.2.1.1.length) fun _ => 1

omit [DecidableEq ι] in
/-- A restriction adds no weight. -/
theorem variableWeight_le_of_mem_apply {ρ ρ' : Type} [Fintype ρ] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × ρ → ℝ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} :
    ∀ x, ∀ y ∈ (fibreMap n P.aPart deg deg' de e M).apply x,
      variableWeight y ≤ lineWeight x := by
  rintro ⟨(x | a) | r, v⟩ y hy <;>
    simp only [GradedMap.apply, fibreMap, List.map_map, List.map_cons, List.map_nil,
      List.mem_singleton, List.mem_map, Function.comp] at hy
  · obtain ⟨z, -, rfl⟩ := hy; exact le_rfl
  · subst hy; exact le_rfl
  · obtain ⟨z, -, rfl⟩ := hy; exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The exponent of the lines gains no vertices. -/
theorem hasWeightBound_neg_seriesQuadratic {ρ' : Type} {deg' : ρ' → ℕ} {m : ℕ}
    {de : Fin m → ℤ} (q : Matrix (Fin m) (Fin m) ℝ) :
    HasWeightBound lineWeight 0
      (-seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg')) := fun l => by
  rw [show (-seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg')) l =
    (-1 : ℝ) • seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg') l from
    (neg_one_smul ℝ _).symm]
  refine HasOrderBound.smul _ ?_
  by_cases hl : l.length = 2
  swap
  · rw [seriesQuadratic_eq_zero de _ q l hl]
    exact hasOrderBound_zero _
  obtain ⟨⟨y | r, u⟩, ⟨z | s, v⟩, rfl⟩ := List.length_eq_two.1 hl <;>
    simp only [seriesQuadratic]
  rotate_right
  · exact (hasOrderBound_constantCoefficient _ _).mono (by
      show (-2 * (-1) : ℤ) ≤ ((1 + (1 + 0) : ℕ) : ℤ) + 0; norm_num)
  all_goals exact hasOrderBound_zero _

omit [DecidableEq ι] in
/-- **A fibre integral keeps the bound.** -/
theorem hasWeightBound_of_isFibreIntegral {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
    {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {c : ℤ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (hF : HasWeightBound variableWeight c F)
    (h : ∃ L, IsFibreIntegral n P.aPart deg deg' M L F Ψ₀ κ) :
    HasWeightBound variableWeight c Ψ₀ := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, hq, -, -, -, hFg, hΨ, -⟩ := h
  let Q := seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg')
  have hd := fun r s => (hq r s).2
  have hg : g = mul (exp (-Q)) (comap (fibreMap n P.aPart deg deg' de e M) F) := by
    have hneg : ∀ b, twist b (-Q) = -Q := fun b => funext fun k => by
      have h0 := congrFun (twist_seriesQuadratic de _ q hd b) k
      simp only [twist, Pi.neg_apply, mul_neg] at h0 ⊢
      exact congrArg Neg.neg h0
    rw [hFg, ← mul_assoc', ← exp_add hneg (twist_seriesQuadratic de _ q hd), neg_add_cancel,
      exp_zero', one_mul']
  have hb : HasWeightBound lineWeight c g := by
    rw [hg, ← zero_add c]
    exact (hasWeightBound_neg_seriesQuadratic q).exp.mul
      (hF.comap _ variableWeight_le_of_mem_apply)
  exact HasWeightBound.of_isSeriesExpectation (fun r => le_rfl) hb hΨ

/-- **Every space of residual fields has a normalised state**, for at least cubic interactions,
if the torsion exists in all bases. -/
theorem exists_isNormalisedState
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    (V : Interaction n P.M ι) (hV : ∀ t, 3 ≤ V.arity t)
    (W : ResidualSpace P) : ∃ ψ, IsNormalisedState V W ψ := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor htorsion W gf ι
  obtain ⟨f, hf⟩ := exists_isValueAtOne (hasWeightBound_state V hV W)
  exact ⟨_, κ, f, hκ, hf, rfl⟩

/-- **The pushforward along a reduction exists**, for at least cubic interactions, if the torsion
exists in all bases. -/
theorem exists_isPushforwardState
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    (V : Interaction n P.M ι) (hV : ∀ t, 3 ≤ V.arity t)
    {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M) :
    ∃ φ, IsPushforwardState V W W' M φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor htorsion W gf ι
  obtain ⟨Ψ₀, κ₀, hΨ⟩ := exists_isFibreIntegral_state (W' := W') V hM
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
  obtain ⟨f, hf⟩ := exists_isValueAtOne
    (hasWeightBound_of_isFibreIntegral (hasWeightBound_state V hV W) hΨ)
  exact ⟨_, κ, κ₀, Ψ₀, f, hM, hκ, hΨ, hf, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The monomials of the two models have three fields. -/
theorem three_le_arity [DecidableEq ι] {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
    {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons V S Z) (P : PolarisedManifold n) (t : (V P).Monomial) :
    3 ≤ (V P).arity t := by
  cases h <;> exact le_rfl

end Spaces

end QuantisationTheory.BVBFV
