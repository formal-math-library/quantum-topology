/-
Integral curves followed until they leave an open set.
-/
import Canon.Lemmas.Manifold.CurveReach

/-!
# First exit of an integral curve

On a compact manifold with boundary, a smooth field that has short forward integral curves at the
points of an open set has, through each of them, an integral curve that either stays in the set
for ever or reaches a first point outside it.

## Main results

* `Manifold.exists_endless_or_exit`: the alternative.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ x : M, TangentSpace I x}

/-- **First exit.**  From a point of an open set with short forward curves an integral curve
stays in the set for ever or reaches a first point outside it. -/
theorem exists_endless_or_exit
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {U : Set M}
    (hU : IsOpen U) (hstep : ∀ y ∈ U, ∃ ε > 0, ∃ z, CurveReaches u y ε z) {x : M} (hx : x ∈ U) :
    (∃ c : ℝ → M, IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = x ∧ ∀ r, 0 ≤ r → c r ∈ U) ∨
      ∃ (c : ℝ → M) (τ : ℝ), 0 < τ ∧ IsMIntegralCurveOn c u (Icc 0 τ) ∧ c 0 = x ∧
        (∀ r ∈ Ico 0 τ, c r ∈ U) ∧ c τ ∉ U := by
  classical
  have : Nonempty M := ⟨x⟩
  obtain ⟨n, e, Φ, he, hΦc, hΦ0, hadd, hfw, hbw⟩ := exists_ambientFlow hu
  have hΦx : Continuous fun r => Φ r (e x) :=
    hΦc.comp (continuous_id.prodMk continuous_const)
  let c : ℝ → M := fun r => invFun e (Φ r (e x))
  have hc : ∀ r, Φ r (e x) ∈ range e → e (c r) = Φ r (e x) := fun r hr => invFun_eq hr
  have hc0 : c 0 = x := he.injective ((hc 0 (by rw [hΦ0]; exact mem_range_self x)).trans (hΦ0 _))
  set good : Set ℝ := {τ | 0 ≤ τ ∧ ∀ r ∈ Icc 0 τ, Φ r (e x) ∈ e '' U}
  have hcU : ∀ τ ∈ good, ∀ r ∈ Icc 0 τ, c r ∈ U := fun τ hτ r hr => by
    obtain ⟨y, hy, hye⟩ := hτ.2 r hr
    rwa [show c r = y from he.injective ((hc r ⟨y, hye⟩).trans hye.symm)]
  by_cases hb : BddAbove good
  swap
  · refine Or.inl ⟨c, hbw c _ (e x) fun r hr => ?_, hc0, fun r hr => ?_⟩
    all_goals obtain ⟨τ, hτ, hrτ⟩ := not_bddAbove_iff.1 hb r
    · exact hc r (image_subset_range _ _ (hτ.2 r ⟨hr, hrτ.le⟩))
    · exact hcU τ hτ r ⟨hr, hrτ.le⟩
  have h0 : (0 : ℝ) ∈ good := ⟨le_rfl, fun r hr => by
    rw [show r = 0 from le_antisymm hr.2 hr.1, hΦ0]
    exact mem_image_of_mem e hx⟩
  set τ := sSup good
  have hτ0 : 0 ≤ τ := le_csSup hb h0
  have hin : ∀ r ∈ Ico 0 τ, c r ∈ U ∧ Φ r (e x) ∈ range e := fun r hr => by
    obtain ⟨σ, hσ, hrσ⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hr.2
    exact ⟨hcU σ hσ r ⟨hr.1, hrσ.le⟩, image_subset_range _ _ (hσ.2 r ⟨hr.1, hrσ.le⟩)⟩
  have hran : ∀ r ∈ Icc 0 τ, Φ r (e x) ∈ range e := fun r hr => by
    rcases hτ0.eq_or_lt with h | h
    · rw [show r = 0 by linarith [hr.1, hr.2], hΦ0]
      exact mem_range_self x
    · exact (closure_minimal (fun s hs => (hin s hs).2) (he.isClosed_range.preimage hΦx) :
        closure (Ico 0 τ) ⊆ (fun r => Φ r (e x)) ⁻¹' range e) (by rwa [closure_Ico h.ne])
  have hcurve : IsMIntegralCurveOn c u (Icc 0 τ) := hbw c _ (e x) fun r hr => hc r (hran r hr)
  have hout : c τ ∉ U := fun hτU => by
    obtain ⟨ε, hε, z, d, hd, hd0, -⟩ := hstep (c τ) hτU
    rw [uIcc_of_le hε.le] at hd
    have hev : ∀ᶠ r in 𝓝[Icc 0 ε] 0, d r ∈ U := (hd.continuousOn 0 (left_mem_Icc.2 hε.le))
      |>.preimage_mem_nhdsWithin (hU.mem_nhds (hd0 ▸ hτU))
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set ε' := min ε (η / 2)
    have hε' : 0 < ε' := lt_min hε (half_pos hη)
    have hmem : τ + ε' ∈ good := by
      refine ⟨by linarith, fun r hr => ?_⟩
      rcases lt_trichotomy r τ with h | rfl | h
      · exact ⟨c r, (hin r ⟨hr.1, h⟩).1, hc r (hin r ⟨hr.1, h⟩).2⟩
      · exact ⟨c _, hτU, hc _ (hran _ ⟨hτ0, le_rfl⟩)⟩
      · have hmem' : r - τ ∈ Icc 0 ε :=
          ⟨by linarith, by linarith [hr.2, min_le_left ε (η / 2)]⟩
        refine ⟨d (r - τ), hηU ⟨?_, hmem'⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hmem'.1]
          linarith [hr.2, min_le_right ε (η / 2)]
        · rw [hfw d ε (by rwa [uIcc_of_le hε.le]) (r - τ) (by rwa [uIcc_of_le hε.le]), hd0,
            hc τ (hran τ ⟨hτ0, le_rfl⟩), ← hadd, sub_add_cancel]
    linarith [le_csSup hb hmem]
  refine Or.inr ⟨c, τ, hτ0.lt_of_ne fun h => ?_, hcurve, hc0, fun r hr => (hin r hr).1, hout⟩
  rw [← h, hc0] at hout
  exact hout hx

end Manifold
