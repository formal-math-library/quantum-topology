/-
The state on two residual coordinates in front as the variation of the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairLoop

/-!
# Coordinates of pairs of forms as a variation of the propagator

If a form `μ` of the degree of a propagator is a combination of products of pairs of
representatives, then the same combination of the values of the state with the coordinates of
these pairs in front, times `(-1)^d i ħ`, is the sum over graphs and edges of the graphs with `μ`
in place of the propagator on that edge, for a unimodular interaction.

## Main definitions

* `QuantisationTheory.BVBFV.edgeFormTerm`: a graph with another form on one edge.

## Main results

* `QuantisationTheory.BVBFV.graphWeight_pairGraph`: one pair at an edge.
* `QuantisationTheory.BVBFV.coeff_sum_feynmanState_pairList`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  (μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)

/-- The integrand of a graph with the form at the slot `i` exchanged for the one it has with `μ`
as propagator. -/
def edgeFormTerm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (i : Fin (graphSlots V G τ l P).length) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((graphSign P : ℤˣ) : ℤ) : ℂ) *
    (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
      (slotHom (G := G.withForms μ G.chi G.chiDual) P x y ((graphSlots V G τ l P).get i))) w : ℂ)

variable {μ} {S : Type} [Fintype S] {c : S → ℝ} {r r' : S → G.Res}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {g g' : HalfEdge V G τ l}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- At an edge the combination of the graphs with the pairs is the graph with the combination. -/
theorem sum_mul_pairTerm (hg : P g = Sum.inl g') (i : Fin (graphSlots V G τ l P).length)
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (hμ : ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      μ (g.point x y, g'.point x y) u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
        crossValue (G.chi (r s) (g.point x y)) (G.chiDual (r' s) (g'.point x y)) u)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ s, (c s : ℂ) * pairTerm P i g g' (r s) (r' s) x y w = edgeFormTerm μ P i x y w := by
  set A : S → ConfigurationVector n k (boundaryCount G l) [⋀^Fin n]→L[ℝ] ℝ :=
    fun s => wedgeForm n [cutFormA x y g (r s), cutFormB x y g' (r' s)]
  have hA : slotHom (G := G.withForms μ G.chi G.chiDual) P x y (Sum.inr g) =
      ⟨n, ∑ s, (c s * (-1 : ℝ) ^ (G.deg (r s) + 1)) • A s⟩ := by
    show (⟨insertionDegree (G := G.withForms μ G.chi G.chiDual) (P g),
      insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g (P g)⟩ : HomForm _) = _
    rw [hg]
    refine congrArg (Sigma.mk (β := fun q =>
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ) n)
        (ContinuousAlternatingMap.ext fun u => ?_)
    refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply
      (fun s => (c s * (-1 : ℝ) ^ (G.deg (r s) + 1)) • A s) u (s := Finset.univ)).symm
    refine Eq.trans ?_ (Finset.sum_congr rfl fun s _ =>
      congrArg (c s * (-1 : ℝ) ^ (G.deg (r s) + 1) * ·) ((crossValue_comp _ _ _ _ u).trans
        (wedgeForm_apply [cutFormA x y g (r s), cutFormB x y g' (r' s)] u).symm))
    rcases g with q | q <;> rcases g' with q' | q' <;> exact hμ _
  set pre := ((graphSlots V G τ l P).map (slotHom P x y)).take i.1
  set post := ((graphSlots V G τ l P).map (slotHom P x y)).drop (i.1 + 1)
  have hset : ∀ a : HomForm (ConfigurationVector n k (boundaryCount G l)),
      ((graphSlots V G τ l P).map (slotHom P x y)).set i.1 a = pre ++ a :: post := fun a =>
    List.set_eq_take_append_cons_drop.trans (if_pos (by simp))
  have hA' : slotHom (G := G.withForms μ G.chi G.chiDual) P x y
      ((graphSlots V G τ l P).get i) = ⟨n, ∑ s, (c s * (-1 : ℝ) ^ (G.deg (r s) + 1)) • A s⟩ :=
    (congrArg (slotHom (G := G.withForms μ G.chi G.chiDual) P x y) hi).trans hA
  refine Eq.trans ?_ (congrArg (fun T : List (HomForm
      (ConfigurationVector n k (boundaryCount G l))) =>
    (((graphSign P : ℤˣ) : ℤ) : ℂ) * (wedgeValue T w : ℂ))
      ((congrArg (((graphSlots V G τ l P).map (slotHom P x y)).set i.1) hA').trans (hset _))).symm
  refine Eq.trans ?_ ((congrArg (fun z : ℝ => (((graphSign P : ℤˣ) : ℤ) : ℂ) * (z : ℂ))
    (wedgeValue_sum Finset.univ pre post _ w)).trans
      (by rw [Complex.ofReal_sum, Finset.mul_sum])).symm
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairTerm, hset, wedgeValue_smul]
  have hpow : ((((G.deg (r s) : ℤ) + 1).negOnePow : ℤ) : ℂ) =
      ((-1 : ℝ) ^ (G.deg (r s) + 1) : ℝ) := by
    rw [show ((G.deg (r s) : ℤ) + 1) = ((G.deg (r s) + 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.cast_negOnePow_natCast]
    push_cast
    rfl
  simp only [Units.val_mul, Int.cast_mul, Complex.ofReal_mul, hpow, A]
  ring

omit [Fintype S] in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of a graph with an edge cut into two coordinates. -/
theorem edgeCount_pairGraph_add_one {j : ι} (hc : IsCuttable P g g' j) (r r' : G.Res) :
    edgeCount V G τ (pairList l j r r') (pairGraph P g g' j r r') + 1 = edgeCount V G τ l P := by
  rw [edgeCount_pairGraph]
  exact edgeCount_cutGraph hc r

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

omit [Fintype S] in
/-- **One pair at an edge of a graph.** -/
theorem graphWeight_pairGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) (hP : IsGraph V G τ l P) {j : ι}
    (hc : IsCuttable P g g' j) {i : Fin (graphSlots V G τ l P).length}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) {r r' : G.Res}
    (hr : G.deg r' = G.deg r + 1) :
    IsConfigurationIntegrable oM oN (pairTerm P i g g' r r') ∧
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 *
          graphWeight V G oM oN τ (pairList l j r r') (pairGraph P g g' j r r') =
        hbarMonomial (graphConstant P * configurationIntegral oM oN (pairTerm P i g g' r r'))
          (graphExponent P) := by
  set hb := boundaryCount_relabel
    (boundaryPositions_pairList (G := G) (l := l) (j := j) (r := r) (r' := r'))
  have hint := hconv k τ _ _ (isGraph_pairGraph (r := r) (r' := r') hc)
  have heq : graphIntegrand V G τ (pairList l j r r') (pairGraph P g g' j r r') = _ :=
    funext fun x => funext fun y => funext fun w =>
      graphIntegrand_pairGraph hP hc.forward hc.field_left hdeg hr i hi x y w
  rw [heq, isConfigurationIntegrable_cast oM oN hb] at hint
  refine ⟨hint, ?_⟩
  obtain ⟨hprod, hsum⟩ :=
    prod_blockConstant_relabel (boundaryPositions_pairList (j := j) (r := r) (r' := r'))
      (block_pairList (l := l) (j := j) (r := r) (r' := r'))
  rw [graphWeight_eq, heq, configurationIntegral_cast oM oN hb, hbarMonomial_mul, graphConstant,
    graphExponent, graphConstant, graphExponent, hprod, hsum, ← edgeCount_pairGraph_add_one hc r r',
    pow_succ]
  congr 1
  · ring
  · push_cast
    ring

open Classical in
/-- **The coordinates of pairs in front of the state**: the graphs with the combination of the
pairs in place of the propagator on one edge. -/
theorem coeff_sum_feynmanState_pairList [Fintype ι] [DecidableEq ι] (hV : V.IsUnimodular)
    (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) (hr : ∀ s, G.deg (r' s) = G.deg (r s) + 1)
    (hμ : ∀ p : M × M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
        μ p u = ∑ s, c s * (-1) ^ (G.deg (r s) + 1) *
          crossValue (G.chi (r s) p.1) (G.chiDual (r' s) p.2) u)
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        ∑ j, ∑ s, constantCoefficient (c s) 0 *
          feynmanState V G oM oN (pairList l j (r s) (r' s))) =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial (graphConstant P *
            ∑ i ∈ edgeSlotSet P, configurationIntegral oM oN (edgeFormTerm μ P i))
            (graphExponent P) := by
  set u : LaurentPolynomial ℂ := hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1
  set W : (τ : Fin K → V.Monomial) → ι → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ×
      HalfEdge V G τ l × HalfEdge V G τ l → S → LaurentPolynomial ℂ := fun τ j t s =>
    graphWeight V G oM oN τ (pairList l j (r s) (r' s))
      (pairGraph t.1 t.2.1 t.2.2 j (r s) (r' s))
  have hedge : ∀ τ : Fin K → V.Monomial,
      ∑ j, ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => IsGraph V G τ l t.1),
        ∑ s, hbarMonomial (c s) 0 * (u * W τ j t s) =
      ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial (graphConstant P *
          ∑ i ∈ edgeSlotSet P, configurationIntegral oM oN (edgeFormTerm μ P i))
          (graphExponent P) := fun τ => by
    rw [sum_edgeSlotSet (fun P i => hbarMonomial (graphConstant P *
        configurationIntegral oM oN (edgeFormTerm μ P i)) (graphExponent P)) _
      fun P i j g g' hP hc hi => ?_]
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [← hbarMonomial_sum, Finset.mul_sum]
    have hw := fun s => graphWeight_pairGraph (oM := oM) (oN := oN) hdeg hconv hP hc hi (hr s)
    have hsum := (configurationIntegral_finsetSum (oM := oM) (oN := oN) Finset.univ
      (fun s x y w => (c s : ℂ) * pairTerm P i g g' (r s) (r' s) x y w)
      fun s _ => (hw s).1.mul_left _).2
    rw [funext fun x => funext fun y => funext fun w =>
      sum_mul_pairTerm hc.forward i hi x y (fun v => hμ _ v) w] at hsum
    refine (Finset.sum_congr rfl fun s _ => (congrArg (hbarMonomial (c s : ℂ) 0 * ·) (hw s).2).trans
      ((hbarMonomial_mul _ _ _ _).trans (congrArg (hbarMonomial _) (zero_add _)))).trans ?_
    rw [← hbarMonomial_sum, hsum, Finset.mul_sum]
    refine congrArg (hbarMonomial · _) (Finset.sum_congr rfl fun s _ => ?_)
    rw [configurationIntegral_mul_left]
    ring
  have hloop : ∀ s, ∑ τ : Fin K → V.Monomial, ∑ j,
      ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => ¬IsGraph V G τ l t.1), W τ j t s = 0 :=
    fun s => pairLoopRemainder_eq_zero hV hdeg hconv K (r s) (r' s)
  rw [coeff_constantCoefficient_mul]
  simp only [map_sum, coeff_constantCoefficient_mul, coeff_feynmanState, sum_isGraph_pairList,
    mul_smul_comm, ← Finset.smul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun τ _ => hedge τ]
  calc u * ∑ j, ∑ s, hbarMonomial (c s : ℂ) 0 * ∑ τ : Fin K → V.Monomial,
        ∑ t ∈ cuttableEdges V τ l j, W τ j t s
      = ∑ s, hbarMonomial (c s : ℂ) 0 * (u * ∑ τ : Fin K → V.Monomial, ∑ j,
          ∑ t ∈ cuttableEdges V τ l j, W τ j t s) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
    _ = ∑ s, hbarMonomial (c s : ℂ) 0 * (u * ∑ τ : Fin K → V.Monomial, ∑ j,
          ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => IsGraph V G τ l t.1), W τ j t s) := by
        refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (congrArg (u * ·) ?_)
        simp only [← Finset.sum_filter_add_sum_filter_not (cuttableEdges V _ l _)
          (fun t => IsGraph V G _ l t.1), Finset.sum_add_distrib, hloop s, add_zero]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm

end QuantisationTheory.BVBFV
