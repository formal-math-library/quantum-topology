/-
Definiteness along a connected family of quadratic forms on varying subspaces.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

/-!
# Definiteness along connected families

* `HodgeRiemann.semidefinite_of_preconnected`: if semidefiniteness on the subspace of a parameter
  implies definiteness there, it spreads from one parameter to all parameters of a preconnected
  space.
* `HodgeRiemann.tendsto_zero_of_injOn`: a sequence of vectors whose images under nearly injective
  maps tend to zero tends to zero.
-/

open Filter Topology

namespace HodgeRiemann

variable {S V W : Type*} [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- If maps injective on `N` at the limit parameter send a sequence in `N` to a sequence tending
to zero, the sequence tends to zero. -/
theorem tendsto_zero_of_injOn (N : Submodule ℝ V) {g : S → V → W}
    (hg : Continuous fun p : S × V => g p.1 p.2)
    (hg_smul : ∀ s (a : ℝ) v, g s (a • v) = a • g s v) {s : S}
    (hinj : ∀ v ∈ N, g s v = 0 → v = 0) {u : ℕ → S} (hu : Tendsto u atTop (𝓝 s)) {z : ℕ → V}
    (hz : ∀ n, z n ∈ N) (h : Tendsto (fun n => g (u n) (z n)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  by_contra hne
  rw [Metric.tendsto_atTop] at hne
  push Not at hne
  obtain ⟨ε, hε, hfreq⟩ := hne
  simp only [dist_zero_right] at hfreq
  choose m hm hmε using hfreq
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hpos : ∀ n, 0 < ‖z (m n)‖ := fun n => hε.trans_le (hmε n)
  have hmem : ∀ n, ‖z (m n)‖⁻¹ • z (m n) ∈ Metric.sphere (0 : V) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hmem
  have hvN : v ∈ N := N.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun n => N.smul_mem _ (hz _))
  have h₁ := ((hm'.comp hφ.tendsto_atTop))
  have h₂ : Tendsto (fun n => g (u (m (φ n))) (‖z (m (φ n))‖⁻¹ • z (m (φ n)))) atTop (𝓝 (g s v)) :=
    (hg.tendsto (s, v)).comp ((hu.comp h₁).prodMk_nhds hlim)
  have h₃ : Tendsto (fun n => g (u (m (φ n))) (‖z (m (φ n))‖⁻¹ • z (m (φ n)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ε⁻¹ * ‖g (u (m (φ n))) (z (m (φ n)))‖) (fun n => ?_) ?_
    · rw [hg_smul, norm_smul, norm_inv, norm_norm]
      gcongr
      exact hmε _
    · simpa using ((tendsto_norm_zero.comp (h.comp h₁)).const_mul ε⁻¹)
  have hv0 := hinj v hvN (tendsto_nhds_unique h₂ h₃)
  rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv
  exact zero_ne_one hv

/-- Semidefiniteness of a continuous family of quadratic forms on a continuously varying family
of subspaces spreads over a preconnected space of parameters, provided that it implies
definiteness at each parameter. -/
theorem semidefinite_of_preconnected [FirstCountableTopology S] [PreconnectedSpace S]
    (P : S → Submodule ℝ V) (q : S → V → ℝ) (hq : Continuous fun p : S × V => q p.1 p.2)
    (hq_smul : ∀ s (a : ℝ) v, q s (a • v) = a ^ 2 * q s v)
    (hclosed : IsClosed {p : S × V | p.2 ∈ P p.1})
    (hlim : ∀ s, ∀ x ∈ P s, ∀ u : ℕ → S, Tendsto u atTop (𝓝 s) →
      ∃ y : ℕ → V, (∀ n, y n ∈ P (u n)) ∧ Tendsto y atTop (𝓝 x))
    (hdef : ∀ s, (∀ x ∈ P s, 0 ≤ q s x) → ∀ x ∈ P s, q s x = 0 → x = 0)
    {s₀ : S} (h₀ : ∀ x ∈ P s₀, 0 ≤ q s₀ x) : ∀ s, ∀ x ∈ P s, 0 ≤ q s x := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let T : Set S := {s | ∀ x ∈ P s, 0 ≤ q s x}
  suffices T = Set.univ from fun s => this.symm.subset (Set.mem_univ s)
  refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨s₀, h₀⟩
  · refine IsSeqClosed.isClosed fun u s hu hus x hx => ?_
    obtain ⟨y, hy, hyx⟩ := hlim s x hx u hus
    exact ge_of_tendsto ((hq.tendsto (s, x)).comp (hus.prodMk_nhds hyx))
      (Eventually.of_forall fun n => hu n (y n) (hy n))
  · rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun u s hu hus hs => ?_
    have hx : ∀ n, ∃ x ∈ P (u n), q (u n) x < 0 := fun n => by
      by_contra hc
      push Not at hc
      exact hu n hc
    choose x hxP hxq using hx
    have hx0 : ∀ n, x n ≠ 0 := fun n hn => by
      have hzero := hq_smul (u n) 0 0
      rw [zero_smul, zero_pow two_ne_zero, zero_mul] at hzero
      exact absurd (hxq n) (by rw [hn, hzero]; exact lt_irrefl 0)
    have hmem : ∀ n, ‖x n‖⁻¹ • x n ∈ Metric.sphere (0 : V) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 n))]
    obtain ⟨v, hv, φ, hφ, hlimv⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hmem
    have hpair := (hus.comp hφ.tendsto_atTop).prodMk_nhds hlimv
    have hvP : v ∈ P s := hclosed.mem_of_tendsto hpair
      (Eventually.of_forall fun n => (P _).smul_mem _ (hxP _))
    have hle : q s v ≤ 0 := le_of_tendsto ((hq.tendsto (s, v)).comp hpair)
      (Eventually.of_forall fun n => by
        simp only [Function.comp_apply, hq_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hxq _).le)
    have hv0 := hdef s hs v hvP (le_antisymm hle (hs v hvP))
    rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv
    exact zero_ne_one hv

end HodgeRiemann
