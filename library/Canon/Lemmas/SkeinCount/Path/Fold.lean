/-
Lemmas only: continuous functions of a line which are strictly monotone on both sides of zero.
-/
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Functions which are strictly monotone on both sides of zero

Such a function takes each value near the one at zero once near zero, or it has an extremum there
and takes the values on one side of it twice and those on the other side never.
-/

open Set Filter Topology

namespace SkeinsOnBranes

/-- A continuous strictly monotone function takes the values near the one at zero near zero, each
once. -/
theorem eventually_existsUnique_of_strictMono {p : ℝ → ℝ} (hp : Continuous p)
    (h : StrictMono p ∨ StrictAnti p) {N : Set ℝ} (hN : N ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ t in 𝓝 (p 0), ∃ x ∈ N, ∀ x', p x' = t ↔ x' = x := by
  have hinj : Function.Injective p := h.elim StrictMono.injective StrictAnti.injective
  have him : p '' N ∈ 𝓝 (p 0) := by
    obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hrN
    refine mem_of_superset ?_ (image_mono hrN)
    rcases h with h | h
    · exact mem_of_superset (Ioo_mem_nhds (h (by linarith)) (h hr)) <|
        Ioo_subset_Icc_self.trans (intermediate_value_Icc (by linarith) hp.continuousOn)
    · exact mem_of_superset (Ioo_mem_nhds (h hr) (h (by linarith))) <|
        Ioo_subset_Icc_self.trans (intermediate_value_Icc' (by linarith) hp.continuousOn)
  filter_upwards [him]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, fun x' => hinj.eq_iff⟩

/-- A continuous function with a strict minimum at zero, strictly monotone on each side, takes the
other values near that one near zero, once on each side or not at all. -/
theorem eventually_pair_of_strictMin {p : ℝ → ℝ} (hp : Continuous p)
    (h₁ : StrictAntiOn p (Iic 0)) (h₂ : StrictMonoOn p (Ici 0)) {N : Set ℝ} (hN : N ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ t in 𝓝[≠] (p 0), (∀ x', p x' ≠ t) ∨
      ∃ x ∈ N, ∃ y ∈ N, x < 0 ∧ 0 < y ∧ ∀ x', p x' = t ↔ x' = x ∨ x' = y := by
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hrN
  have hr₁ : p 0 < p (-r) := h₁ (mem_Iic.2 (by linarith)) self_mem_Iic (by linarith)
  have hr₂ : p 0 < p r := h₂ self_mem_Ici (mem_Ici.2 hr.le) hr
  have hmin : ∀ x, p 0 ≤ p x := fun x => (le_total x 0).elim
    (fun hx => h₁.antitoneOn hx self_mem_Iic hx) fun hx => h₂.monotoneOn self_mem_Ici hx hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₁),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₂), self_mem_nhdsWithin] with t ht₁ ht₂ ht
  rcases lt_or_gt_of_ne ht with ht | ht
  · exact Or.inl fun x hx => (hmin x).not_gt (hx ▸ ht)
  · obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' (by linarith) hp.continuousOn
      (show t ∈ Icc (p 0) (p (-r)) from ⟨ht.le, ht₁.le⟩)
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hr.le hp.continuousOn
      (show p x ∈ Icc (p 0) (p r) from ⟨ht.le, ht₂.le⟩)
    refine Or.inr ⟨x, hrN ⟨hx.1, hx.2.trans hr.le⟩, y, hrN ⟨by linarith [hy.1], hy.2⟩,
      hx.2.lt_of_ne fun h => (h ▸ ht).ne rfl, hy.1.lt_of_ne fun h => (h ▸ hyx ▸ ht).ne rfl,
      fun x' => ⟨fun h => ?_, ?_⟩⟩
    · rcases le_total x' 0 with h' | h'
      · exact Or.inl (h₁.injOn h' hx.2 h)
      · exact Or.inr (h₂.injOn h' hy.1 (h.trans hyx.symm))
    · rintro (rfl | rfl)
      exacts [rfl, hyx]

/-- A continuous function with a strict extremum at zero, strictly monotone on each side, takes the
other values near that one near zero, once on each side or not at all. -/
theorem eventually_pair_of_fold {p : ℝ → ℝ} (hp : Continuous p)
    (h : StrictAntiOn p (Iic 0) ∧ StrictMonoOn p (Ici 0) ∨
      StrictMonoOn p (Iic 0) ∧ StrictAntiOn p (Ici 0)) {N : Set ℝ} (hN : N ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ t in 𝓝[≠] (p 0), (∀ x', p x' ≠ t) ∨
      ∃ x ∈ N, ∃ y ∈ N, x < 0 ∧ 0 < y ∧ ∀ x', p x' = t ↔ x' = x ∨ x' = y := by
  rcases h with h | h
  · exact eventually_pair_of_strictMin hp h.1 h.2 hN
  · have := eventually_pair_of_strictMin hp.neg h.1.neg h.2.neg hN
    have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] (p 0)) (𝓝[≠] (-p 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => neg_injective.ne ht)
    filter_upwards [ht.eventually this] with t ht
    simpa only [Pi.neg_apply, neg_inj, ne_eq] using ht

end SkeinsOnBranes
