/-
The state has degree zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphFront
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates

/-!
# The degree of the state

A graph contributes only when the degrees of its forms add up to the dimension of the
configurations.  A bulk vertex with its fields has the dimension of the manifold as degree and a
boundary vertex one less, so then the degrees of the variables add up to zero.

## Main results

* `QuantisationTheory.BVBFV.sum_graphSlots_degree`
* `QuantisationTheory.BVBFV.hasDegree_feynmanState`
* `QuantisationTheory.BVBFV.hasDegree_normalisedState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of the action have the dimension of the configurations as total degree. -/
theorem sum_actionSlots_degree :
    ((actionSlots V G τ l).map slotItemDegree).sum =
      ((k * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) := by
  rw [actionSlots, List.map_append, List.sum_append, List.map_flatMap, List.map_flatMap]
  simp only [List.flatMap, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (l := List.finRange k) (g := fun _ => (n : ℤ) + 1) fun v _ => ?_,
    List.map_congr_left (l := List.finRange (boundaryCount G l)) (g := fun _ => (n : ℤ)) fun b _ => ?_]
  · simp
  · refine Eq.trans ?_ (compositeDegree_add_sum_fieldDegree (V := V) (τ := τ) b)
    simp [slotItemDegree, boundaryInsertions, Fin.sum_univ_def, Function.comp_def]
  · simpa [degreeTotal, keyed, Function.comp_def] using
      degreeTotal_bulkItems (V := V) (G := G) (τ := τ) (l := l) (fun _ => (0 : ℕ)) v

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of a factor have its degree and that of its variable. -/
theorem sum_slotBlock_degree (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    {s : GraphSlot V G τ l} (hs : s ∈ graphSlots V G τ l P) :
    ((slotBlock P s).map slotItemDegree).sum =
      (slotDegree P s : ℤ) + parameterDegree l (slotPosition P s) := by
  rcases s with (v | b) | h
  · simp [slotBlock, slotItemDegree, slotDegree, slotPosition, parameterDegree]
  · have hb : blockAt G l b = ((CompositeIndex.block?
        (l.get ((boundaryPositions G l).get b)).1).getD (true, [])) := rfl
    simp only [slotBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotItemDegree,
      slotDegree, slotPosition, parameterDegree, hb, add_zero]
    have hsome := isSome_block_boundaryPositions (G := G) (l := l) b
    revert hsome
    rcases l.get ((boundaryPositions G l).get b) with ⟨(_ | ⟨inA, I, q⟩), v⟩ <;> intro hsome
    · simp [CompositeIndex.block?] at hsome
    · show compositeDegree n inA I.1.length = (q : ℤ) + (compositeDegree n inA I.1.length - q)
      ring
  · have hf : HalfEdge.hasFactor P h := by
      simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at hs
      exact hs.2
    rcases hPh : P h with h' | a
    · obtain ⟨-, hj, -⟩ := hP.1 h h' hPh
      rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · simp [slotBlock, hPh, slotItemDegree, slotDegree, insertionDegree, slotPosition,
          parameterDegree, fieldDegree, h1, h2]
      · simp [HalfEdge.hasFactor, hPh, h1] at hf
    · obtain ⟨i, r, hl⟩ := hP.2.1 h a hPh
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [slotBlock, hPh, Sum.getLeft?_inr, Option.map_none, Option.toList_none,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotItemDegree, slotDegree,
          insertionDegree, slotPosition, parameterDegree, h1, h2, fieldDegree, add_zero]
      · show (1 : ℤ) = (G.deg r : ℤ) + (1 - G.deg r)
        ring
      · show (n : ℤ) - 1 = ((n + 1 - G.deg r : ℕ) : ℤ) + ((G.deg r : ℤ) - 2)
        rw [Nat.cast_sub (hdeg r)]
        push_cast
        ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The forms and the variables of a graph** have the dimension of the configurations as total
degree. -/
theorem sum_graphSlots_degree (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) :
    (slotDegreeSum P (graphSlots V G τ l P) : ℤ) + (G.variables ι).listDegree l =
      ((k * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) := by
  have h : ((graphSlots V G τ l P).map fun s => ((slotBlock P s).map slotItemDegree).sum).sum =
      ((actionSlots V G τ l).map slotItemDegree).sum := by
    rw [← ((flatMap_slotBlock_perm hP).map slotItemDegree).sum_eq, List.map_flatMap, List.flatMap,
      List.sum_flatten, List.map_map]
    rfl
  rw [sum_actionSlots_degree] at h
  rw [← h, List.map_congr_left fun s hs => sum_slotBlock_degree hP hdeg hs, List.sum_map_add,
    slotDegreeSum, Nat.cast_list_sum, List.map_map, ← degreeTotal_dataItems_graphSlots hP]
  refine congrArg₂ (· + ·) rfl ?_
  rw [degreeTotal, dataItems, List.filterMap_map]
  induction graphSlots V G τ l P with
  | nil => rfl
  | cons s L ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    cases hsp : slotPosition P s <;> simp [slotData, hsp, parameterDegree]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- **The Feynman series has degree zero.** -/
theorem hasDegree_feynmanState (hdeg : ∀ r, G.deg r ≤ n + 1) :
    HasDegree 0 (feynmanState V G oM oN) := by
  classical
  intro l hl
  refine PowerSeries.ext fun k => ?_
  rw [feynmanState, PowerSeries.coeff_mk, map_zero]
  refine (congrArg _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)).trans
    (smul_zero _)
  have hΓ := (Finset.mem_filter.1 hΓ).2
  have hne : slotDegreeSum Γ (graphSlots V G τ l Γ) ≠ k * (n + 1) + boundaryCount G l * n :=
    fun h => hl (by have := sum_graphSlots_degree hΓ hdeg; rw [h] at this; linarith)
  have hzero : graphIntegrand V G τ l Γ = fun _ _ _ => 0 := by
    funext x y w
    rw [graphIntegrand, graphFactors_eq_map_slots Γ (block_eq_none_of_isGraph hΓ) x y,
      wedgeValue_of_degreeSum_ne, Complex.ofReal_zero, mul_zero]
    rw [List.map_map]
    refine fun h => hne (Eq.trans ?_ h)
    rw [slotDegreeSum]
    generalize graphSlots V G τ l Γ = L
    induction L with
    | nil => rfl
    | cons s L ih => simp [degreeSum, slotFactor, ← ih]
  rw [graphWeight, hzero]
  simp [configurationIntegral, configurationIntegrand, hbarMonomial]

/-- **Normalised states have degree zero.** -/
theorem hasDegree_normalisedState {P : PolarisedManifold n} [Fintype ι] [DecidableEq ι]
    {V' : Interaction n P.M ι} {W : ResidualSpace P}
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState V' W ψ) : HasDegree 0 ψ := by
  obtain ⟨κ, f, -, hf, rfl⟩ := hψ
  intro l hl
  have h : HasDegree 0 (W.state V') := by
    have h := (hasDegree_exp_residualAction (ι := ι) W).mul
      (hasDegree_feynmanState P.orientation P.boundaryOrientation (V := V') (G := W.gaugeData)
        W.deg_le)
    rwa [add_zero] at h
  have hfl : f l = 0 := by
    ext e
    rw [(hf l e).2, h l hl]
    simp
  rw [Pi.smul_apply, hfl, smul_zero]

end QuantisationTheory.BVBFV
