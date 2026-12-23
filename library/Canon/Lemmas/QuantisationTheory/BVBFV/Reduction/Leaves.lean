/-
The number of residual variables that the sum over graphs can carry.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Closure

/-!
# Residual variables of the sum over graphs

Every residual variable sits at a field of a vertex of its own, so at a given number of
interaction vertices the sum over graphs vanishes on long lists of residual variables.

## Main results

* `QuantisationTheory.BVBFV.card_halfEdge_le`: the number of fields at the vertices.
* `QuantisationTheory.BVBFV.exists_forall_coeff_feynmanState_eq_zero`: long lists of residual
  variables.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type}
  (V : Interaction n M ι) (G : GaugeData n M N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The letters of one variable. -/
theorem sum_length_blockAt (l : List (G.variables ι).Point) :
    ∑ b, (blockAt G l b).2.length =
      (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum := by
  let g : Fin l.length → ℕ := fun a =>
    ((CompositeIndex.block? (l.get a).1).getD (true, [])).2.length
  have h1 : ∑ b, (blockAt G l b).2.length = ((boundaryPositions G l).map g).sum := by
    conv_rhs => rw [← List.ofFn_get (boundaryPositions G l), List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1]
  conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.map_map]
  rw [boundaryPositions]
  induction List.finRange l.length with
  | nil => rfl
  | cons a as ih =>
    cases h : CompositeIndex.block? (l.get a).1 <;>
      simp only [List.get_eq_getElem] at h <;> simpa [List.filter_cons, g, h] using ih

/-- The fields at the vertices are bounded by the vertices and the letters. -/
theorem card_halfEdge_le (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point) :
    Fintype.card (HalfEdge V G τ l) ≤ k * ∑ t, V.arity t +
      (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_length_blockAt]
  refine Nat.add_le_add_right
    ((Finset.sum_le_card_nsmul _ _ (∑ t, V.arity t) fun v _ => ?_).trans_eq
    (by simp)) _
  exact Finset.single_le_sum (f := V.arity) (fun t _ => Nat.zero_le _) (Finset.mem_univ (τ v))

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- **The sum over graphs vanishes on long lists of residual variables**, order by order, from a
length that only the interaction fixes. -/
theorem coeff_feynmanState_eq_zero_of_lt (K : ℕ) (res : List ((Bool × ι × G.Res) × ℝ))
    (l : List (G.variables ι).Point)
    (hres : K * (∑ t, V.arity t) +
      (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum < res.length) :
    PowerSeries.coeff K (feynmanState V G oM oN
      (res.map (fun y => (⟨Sum.inl y.1, y.2⟩ : (G.variables ι).Point)) ++ l)) = 0 := by
  set L := res.map (fun y => (⟨Sum.inl y.1, y.2⟩ : (G.variables ι).Point)) ++ l with hL
  classical
  rw [feynmanState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  obtain ⟨-, -, hleaf⟩ := (Finset.mem_filter.1 hP).2
  have hlen : res.length ≤ L.length := by simp [hL]
  have hres' : ∀ a : Fin res.length,
      CompositeIndex.block? (L.get (Fin.castLE hlen a)).1 = none := fun a => by
    simp only [hL, List.get_eq_getElem, Fin.val_castLE]
    rw [List.getElem_append_left (by simp [a.2])]
    simp [CompositeIndex.block?]
  choose f hf using fun a => (hleaf _ (hres' a)).exists
  have hinj : Function.Injective f := fun a b e => by
    have := (hf a).symm.trans ((congrArg P e).trans (hf b))
    exact Fin.castLE_injective hlen (Sum.inr.inj this)
  have hle : res.length ≤ Fintype.card (HalfEdge V G τ L) := by
    simpa using Fintype.card_le_of_injective f hinj
  have hzero : ((res.map fun y => (⟨Sum.inl y.1, y.2⟩ : (G.variables ι).Point)).map fun x =>
      ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum = 0 :=
    List.sum_eq_zero (by simp [CompositeIndex.block?])
  have hbound := card_halfEdge_le V G K τ L
  rw [hL, List.map_append, List.sum_append, hzero, zero_add, ← hL] at hbound
  omega

/-- The sum over graphs vanishes on long lists of residual variables, order by order. -/
theorem exists_forall_coeff_feynmanState_eq_zero :
    ∃ A : ℕ, ∀ (K : ℕ) (res : List ((Bool × ι × G.Res) × ℝ)) (l : List (G.variables ι).Point),
      K * A + (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum <
          res.length →
        PowerSeries.coeff K (feynmanState V G oM oN
          (res.map (fun y => (⟨Sum.inl y.1, y.2⟩ : (G.variables ι).Point)) ++ l)) = 0 :=
  ⟨_, coeff_feynmanState_eq_zero_of_lt V G oM oN⟩

end QuantisationTheory.BVBFV
