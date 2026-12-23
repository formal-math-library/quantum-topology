/-
Bifolds in normal coordinates have smooth charts along the singular surface.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical

/-!
# Smooth charts along a surface

Where the local groups have order at most two, a bifold in normal coordinates has a chart that is
smooth at the singular point: across the singular stratum it is `w ↦ w²`.

## Main results

* `StatementNotions.ConicalBifold.exists_contMDiffAt_chart`: the chart.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- At a point with a stabiliser two of the axes of the local group vanish. -/
theorem two_le_card_of_not_isFree {J : Finset (Fin n)} {x : Coord n} (h : ¬ IsFree J x) :
    2 ≤ ({k ∈ J | x k = 0} : Finset (Fin n)).card := by
  simp only [IsFree, not_forall] at h
  obtain ⟨s, hs, hx, h1⟩ := h
  have hJ : ∀ k, s k ≠ 1 → k ∈ ({k ∈ J | x k = 0} : Finset (Fin n)) := fun k hk => by
    have hk' : s k = -1 := (Int.units_eq_one_or (s k)).resolve_left hk
    refine Finset.mem_filter.2 ⟨by_contra fun h => hk (hs.1 k h), ?_⟩
    have := congrArg (fun v : Coord n => v k) hx
    simp [signAct, hk'] at this
    linarith
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h1
  by_contra hc
  refine hk ((Finset.prod_eq_single k (fun l _ hl => by_contra fun h => hl ?_) (by simp)).symm.trans
    hs.2)
  exact Finset.card_le_one.1 (by omega) _ (hJ l h) _ (hJ k hk)

/-- At a singular point where it is in normal coordinates, a bifold has a smooth chart if at most
two axes of the local groups vanish there. -/
theorem exists_contMDiffAt_chart_of_card_le {p : M} (h : A.IsConicalAt p) (hp : p ∈ S)
    (hA : ∀ i, ∀ x ∈ A.domain i, A.chart i x = p →
      ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card ≤ 2) :
    ∃ i, ∃ x ∈ A.domain i, A.chart i x = p ∧ ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (A.chart i) x := by
  obtain ⟨i, φ, ψ, q, hd, rfl, hφ, hψ, hq, he⟩ := h
  refine ⟨i, φ 0, hd, rfl, ?_⟩
  have hc := two_le_card_of_not_isFree ((A.chart_mem_iff i _ hd).1 hp)
  have hs : ContDiff ℝ ∞ q := hq.2.2.2.1 (le_antisymm (hA i _ hd rfl) hc)
  have hz : stretch ({k ∈ A.axes i | φ 0 k = 0} : Finset (Fin n)) 0 0 = 0 := by
    ext k
    simp [stretch]
  have h0 : q 0 = 0 := by
    have h1 := hq.2.1 0 le_rfl 0
    rwa [hz, zero_pow two_ne_zero, hq.1, hz] at h1
  have hψ' : ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (ψ ∘ q) 0 :=
    ContMDiffAt.comp 0 (h0.symm ▸ hψ.contMDiffAt) hs.contMDiff.contMDiffAt
  have hl : hφ.localInverse (φ 0) = 0 := hφ.localInverse_left_inv hφ.localInverse_mem_target
  refine (ContMDiffAt.comp (φ 0) (hl.symm ▸ hψ') hφ.localInverse_contMDiffAt).congr_of_eventuallyEq
    ?_
  have ht := hφ.localInverse_contMDiffAt.continuousAt.tendsto
  rw [hl] at ht
  filter_upwards [ht.eventually he, hφ.localInverse_eventuallyEq_right] with x hx hx'
  exact (congrArg (A.chart i) hx').symm.trans hx

/-- **Smooth charts.**  At a singular point where it is in normal coordinates, a bifold whose local
groups have order at most two has a smooth chart. -/
theorem exists_contMDiffAt_chart {p : M} (h : A.IsConicalAt p) (hp : p ∈ S)
    (hA : ∀ i, (A.axes i).card ≤ 2) :
    ∃ i, ∃ x ∈ A.domain i, A.chart i x = p ∧ ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (A.chart i) x :=
  exists_contMDiffAt_chart_of_card_le h hp fun i _ _ _ =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (hA i)

end StatementNotions.ConicalBifold

end
