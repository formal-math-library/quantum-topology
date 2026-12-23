/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.TangencyIsolated

/-!
# Nondegenerate tangencies with a wall are finitely many

The cores of a family of germs of tangles are read in a wall chart.  If all the tangencies of
the cores with the wall lie over a compact disc of the chart, the set of the times and
parameters in the unit square at which one core is tangent to the wall is closed; a
nondegenerate tangency is isolated (`Skein.KRel.eventually_ne_not_tangent`).  Hence
nondegenerate tangencies over a compact disc are finitely many, up to the period of the closed
cores.

## Main results

* `Skein.KRel.IsWallChart.isClosed_setOf_isTangentAt`: the tangencies of one core with times and
  parameters in the unit square form a closed set, if they lie over a compact disc.
* `Skein.KRel.IsWallChart.eventually_not_isTangentAt`: a nondegenerate tangency is isolated.
* `Skein.KRel.exists_finset_isTangentAt`: the finite list of the tangencies.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The first coordinate, in a wall chart, of the shadows of the cores of a family of germs of
tangles is smooth in the time and the parameter. -/
theorem IsWallChart.contDiffAt_chart_core_family_zero (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L) (k : Fin n ⊕ Fin m) {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (K u) (L u) k s).1 ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e (core (K q.1) (L q.1) k q.2).1 0) (u, s) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (u, s) (hψ.contDiffAt_chart_core_family hG k hs hsrc)

/-- **The tangencies of one core form a closed set.**  If the tangencies of the cores of a
family of germs of tangles with the wall lie over the closed disc of radius `2` of a wall chart,
the times and parameters in the unit square at which the core of one component is tangent to the
wall form a closed set. -/
theorem IsWallChart.isClosed_setOf_isTangentAt [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L)
    (hcompact : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → (core (K u) (L u) k s).1 ∈ e.symm '' Metric.closedBall 0 2)
    (k : Fin n ⊕ Fin m) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      IsTangentAt e K L p.1 k p.2} := by
  set Z : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    IsTangentAt e K L p.1 k p.2} with hZ
  refine isClosed_of_closure_subset fun p₀ hp₀ => ?_
  -- the limit point lies in the square and over the disc
  have hD : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    ((isCompact_closedBall 0 2).image_of_continuousOn (e.continuousOn_symm.mono (by
      rw [hψ.isFibreChart.target_eq]
      exact subset_univ _))).isClosed
  have hF : ContinuousOn (fun q : ℝ × ℝ => (core (K q.1) (L q.1) k q.2).1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn ((hG.continuousOn_core k).mono fun q hq =>
      ⟨mem_univ _, Icc_subset_coreDom k hq.2⟩)
  have hcl := hF.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hD
  have hsub : Z ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
      (fun q : ℝ × ℝ => (core (K q.1) (L q.1) k q.2).1) ⁻¹'
        (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := fun q hq =>
    ⟨⟨hq.1, hq.2.1⟩, hcompact q.1 hq.1 k q.2 (Icc_subset_coreDom k hq.2.1) hq.2.2⟩
  obtain ⟨⟨hu₀, hs₀⟩, hp₀D⟩ := closure_minimal hsub hcl hp₀
  have hsrc : (core (K p₀.1) (L p₀.1) k p₀.2).1 ∈ e.source := by
    obtain ⟨y, -, hy⟩ := hp₀D
    have hy' : e.symm y = (core (K p₀.1) (L p₀.1) k p₀.2).1 := hy
    rw [← hy']
    exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
  have hint : p₀.2 ∈ interior (coreDom (n := n) (m := m) k) :=
    hψ.mem_interior_coreDom (hG.isTangleGerm hu₀) (Icc_subset_coreDom k hs₀) hsrc
  -- the two conditions of a tangency are closed conditions near the limit point
  have hfreq := mem_closure_iff_frequently.1 hp₀
  have hc0 : ContinuousAt (fun q : ℝ × ℝ => e (core (K q.1) (L q.1) k q.2).1 0) (p₀.1, p₀.2) :=
    (hψ.contDiffAt_chart_core_family_zero hG k hint hsrc).continuousAt
  have hc1 := hψ.continuousAt_deriv_chart_core_family hG k hint hsrc
  rw [Prod.mk.eta] at hc0 hc1
  refine ⟨hu₀, hs₀, hsrc, ?_, ?_⟩
  · by_contra hne
    obtain ⟨q, hq, hq'⟩ := (hfreq.and_eventually (hc0.eventually_ne hne)).exists
    exact hq' hq.2.2.2.1
  · by_contra hne
    obtain ⟨q, hq, hq'⟩ := (hfreq.and_eventually (hc1.eventually_ne hne)).exists
    exact hq' hq.2.2.2.2

/-- **A nondegenerate tangency is isolated.**  Near a time and a parameter at which a core of a
family of germs of tangles has a nondegenerate tangency with the wall, the core has no other
tangency with the wall. -/
theorem IsWallChart.eventually_not_isTangentAt (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L) {k : Fin n ⊕ Fin m} {u₀ s₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k)
    (ht : IsTangentAt e K L u₀ k s₀)
    (hss : deriv (deriv fun s' => e (core (K u₀) (L u₀) k s').1 0) s₀ ≠ 0)
    (hu : deriv (fun u' => e (core (K u') (L u') k s₀).1 0) u₀ ≠ 0) :
    ∀ᶠ p in 𝓝[≠] (u₀, s₀), ¬IsTangentAt e K L p.1 k p.2 := by
  have hint : s₀ ∈ interior (coreDom (n := n) (m := m) k) :=
    hψ.mem_interior_coreDom (hG.isTangleGerm hu₀) hs₀ ht.1
  have hsm := hψ.contDiffAt_chart_core_family_zero hG k hint ht.1
  exact (eventually_ne_not_tangent hsm ht.2.1 ht.2.2 hu hss).mono fun p hp htp =>
    hp ⟨htp.2.1, htp.2.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A closed core of a germ of a tangle which is tangent to the wall at a parameter is tangent
to it at the fractional part of the parameter. -/
theorem isTangentAt_fract {u : ℝ} (hg : IsTangleGerm I X (K u) (L u)) {i : Fin n} {s : ℝ}
    (ht : IsTangentAt e K L u (Sum.inl i) s) : IsTangentAt e K L u (Sum.inl i) (Int.fract s) := by
  have hper : ∀ t : ℝ, core (K u) (L u) (Sum.inl i) (t + ⌊s⌋) = core (K u) (L u) (Sum.inl i) t :=
    fun t => (SameParam.core_eq hg ⟨rfl, Or.inr ⟨rfl, ⌊s⌋, rfl⟩⟩).symm
  have hs : core (K u) (L u) (Sum.inl i) (Int.fract s) = core (K u) (L u) (Sum.inl i) s := by
    rw [← hper (Int.fract s), Int.fract_add_floor]
  have hfun : (fun t : ℝ => e (core (K u) (L u) (Sum.inl i) (t + ⌊s⌋)).1 0) =
      fun t => e (core (K u) (L u) (Sum.inl i) t).1 0 := funext fun t => by rw [hper t]
  have hd : deriv (fun t => e (core (K u) (L u) (Sum.inl i) t).1 0) (Int.fract s) =
      deriv (fun t => e (core (K u) (L u) (Sum.inl i) t).1 0) s := by
    have h1 := deriv_comp_add_const (f := fun t => e (core (K u) (L u) (Sum.inl i) t).1 0)
      (x := Int.fract s) (a := (⌊s⌋ : ℝ))
    rw [Int.fract_add_floor] at h1
    rw [← h1, hfun]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    exact ht.1
  · rw [hs]
    exact ht.2.1
  · rw [hd]
    exact ht.2.2

/-- **Nondegenerate tangencies over a compact disc are finitely many.**  If every tangency of
the family with the wall (chart `e`, times in `[0, 1]`) lies over the closed disc of radius `2`,
at a time strictly between `0` and `1`, and is nondegenerate, there are finitely many, up to
the period of the closed cores; the list has its parameters in `[0, 1)`. -/
theorem exists_finset_isTangentAt [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L)
    (hcompact : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → (core (K u) (L u) k s).1 ∈ e.symm '' Metric.closedBall 0 2)
    (hnondeg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → u ∈ Ioo (0 : ℝ) 1 ∧
        deriv (deriv fun s' => e (core (K u) (L u) k s').1 0) s ≠ 0 ∧
        deriv (fun u' => e (core (K u') (L u') k s).1 0) u ≠ 0) :
    ∃ T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ),
      (∀ p ∈ T, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Ico (0 : ℝ) 1 ∧
        p.2.2 ∈ coreDom (n := n) (m := m) p.2.1 ∧ IsTangentAt e K L p.1 p.2.1 p.2.2) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, IsTangentAt e K L u k s →
        ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s := by
  -- the tangencies of one core in the unit square are finitely many
  have hfin : ∀ k : Fin n ⊕ Fin m, {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      IsTangentAt e K L p.1 k p.2}.Finite := by
    intro k
    have hc : IsCompact {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        IsTangentAt e K L p.1 k p.2} :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hψ.isClosed_setOf_isTangentAt hG hcompact k) fun p hp => ⟨hp.1, hp.2.1⟩
    refine hc.finite (isDiscrete_iff_nhdsNE.2 fun p hp => inf_principal_eq_bot.2 ?_)
    obtain ⟨-, h2, h3⟩ := hnondeg p.1 hp.1 k p.2 (Icc_subset_coreDom k hp.2.1) hp.2.2
    have h4 := hψ.eventually_not_isTangentAt hG hp.1 (Icc_subset_coreDom k hp.2.1) hp.2.2 h2 h3
    rw [Prod.mk.eta] at h4
    exact h4.mono fun q hq hqZ => hq hqZ.2.2
  have hTfin : {p : ℝ × (Fin n ⊕ Fin m) × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Ico (0 : ℝ) 1 ∧
      IsTangentAt e K L p.1 p.2.1 p.2.2}.Finite := by
    refine (finite_iUnion fun k : Fin n ⊕ Fin m =>
      (hfin k).image fun q : ℝ × ℝ => (q.1, k, q.2)).subset fun p hp => ?_
    exact mem_iUnion.2 ⟨p.2.1, (p.1, p.2.2), ⟨hp.1, Ico_subset_Icc_self hp.2.1, hp.2.2⟩, rfl⟩
  refine ⟨hTfin.toFinset, fun p hp => ?_, fun u hu k s hs ht => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hTfin.mem_toFinset.1 hp
    exact ⟨h1, h2, Icc_subset_coreDom p.2.1 (Ico_subset_Icc_self h2), h3⟩
  · rcases k with i | j
    · refine ⟨(u, Sum.inl i, Int.fract s), hTfin.mem_toFinset.2
        ⟨hu, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, isTangentAt_fract (hG.isTangleGerm hu) ht⟩,
        rfl, rfl, Or.inr ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
    · have h1 : s ∈ Ioo (0 : ℝ) 1 := hψ.mem_Ioo_of_arc_mem_source (hG.isTangleGerm hu) hs ht.1
      exact ⟨(u, Sum.inr j, s), hTfin.mem_toFinset.2 ⟨hu, ⟨h1.1.le, h1.2⟩, ht⟩, rfl,
        SameParam.rfl⟩

end Skein.KRel
