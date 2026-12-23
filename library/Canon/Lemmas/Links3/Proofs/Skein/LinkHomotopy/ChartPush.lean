/-
A push of the points near one point off the boundary of a marked surface.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.PushProfile

/-!
# Pushing points off the boundary in a chart

The points near a point `q` of a marked surface are moved inwards, in the chart at `q`, by a small
function. The marked points stay. Smooth families of regular multicurves go to such families.

## Main definitions and results

* `Published3.Links.MarkedLink.chartPush`: the motion.
* `Published3.Links.MarkedLink.IsPushProfile.isRegularFamily`: the images of multicurves.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ}

open Classical in
/-- The points in the chart at `q` are moved inwards by `τ` times the function `h`. -/
def chartPush (q : S.carrier) (h : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : ℝ) (x : S.carrier) :
    S.carrier :=
  if x ∈ (extChartAt (𝓡∂ 2) q).source then (extChartAt (𝓡∂ 2) q).symm
    (extChartAt (𝓡∂ 2) q x + (τ * h (extChartAt (𝓡∂ 2) q x)) • inwardUnit)
  else x

/-- Interior points are recognised in a chart. -/
theorem isInteriorPoint_iff_chart {q x : S.carrier} (hx : x ∈ (extChartAt (𝓡∂ 2) q).source) :
    (𝓡∂ 2).IsInteriorPoint x ↔ 0 < extChartAt (𝓡∂ 2) q x 0 :=
  Manifold.BoundaryChartChange.mem_interior_iff_chart_pos (x := q)
    (by rwa [extChartAt_source] at hx)

namespace IsPushProfile

variable {q : S.carrier} {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : IsPushProfile q h) {τ : ℝ}
  {x : S.carrier}

omit hh in
theorem chartPush_of_notMem (hx : x ∉ (extChartAt (𝓡∂ 2) q).source) : chartPush q h τ x = x :=
  if_neg hx

omit hh in
theorem chartPush_of_eq_zero (hx : x ∈ (extChartAt (𝓡∂ 2) q).source →
    h (extChartAt (𝓡∂ 2) q x) = 0) : chartPush q h τ x = x := by
  by_cases hxs : x ∈ (extChartAt (𝓡∂ 2) q).source
  · rw [chartPush, if_pos hxs, hx hxs, mul_zero, zero_smul, add_zero,
      (extChartAt (𝓡∂ 2) q).left_inv hxs]
  · exact chartPush_of_notMem hxs

omit hh in
@[simp] theorem chartPush_zero : chartPush q h 0 x = x := by
  by_cases hxs : x ∈ (extChartAt (𝓡∂ 2) q).source
  · rw [chartPush, if_pos hxs, zero_mul, zero_smul, add_zero, (extChartAt (𝓡∂ 2) q).left_inv hxs]
  · exact chartPush_of_notMem hxs

include hh

theorem chartPush_mem_source (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : x ∈ (extChartAt (𝓡∂ 2) q).source) :
    chartPush q h τ x ∈ (extChartAt (𝓡∂ 2) q).source := by
  rw [chartPush, if_pos hx]
  exact (extChartAt (𝓡∂ 2) q).map_target
    (hh.mem_target _ ((extChartAt (𝓡∂ 2) q).map_source hx) τ hτ)

theorem extChartAt_chartPush (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ (extChartAt (𝓡∂ 2) q).source) :
    extChartAt (𝓡∂ 2) q (chartPush q h τ x) =
      extChartAt (𝓡∂ 2) q x + (τ * h (extChartAt (𝓡∂ 2) q x)) • inwardUnit := by
  rw [chartPush, if_pos hx]
  exact (extChartAt (𝓡∂ 2) q).right_inv
    (hh.mem_target _ ((extChartAt (𝓡∂ 2) q).map_source hx) τ hτ)

/-- The push spreads the points of the chart. -/
theorem norm_sub_le (hτ : τ ∈ Icc (0 : ℝ) 1) {x y : S.carrier}
    (hx : x ∈ (extChartAt (𝓡∂ 2) q).source) (hy : y ∈ (extChartAt (𝓡∂ 2) q).source) :
    1 / 2 * ‖extChartAt (𝓡∂ 2) q x - extChartAt (𝓡∂ 2) q y‖ ≤
      ‖extChartAt (𝓡∂ 2) q (chartPush q h τ x) - extChartAt (𝓡∂ 2) q (chartPush q h τ y)‖ := by
  rw [hh.extChartAt_chartPush hτ hx, hh.extChartAt_chartPush hτ hy]
  set a := extChartAt (𝓡∂ 2) q x
  set b := extChartAt (𝓡∂ 2) q y
  have h1 : a + (τ * h a) • inwardUnit - (b + (τ * h b) • inwardUnit) =
      (a - b) - (-(τ * (h a - h b))) • inwardUnit := by
    rw [neg_smul, mul_sub, sub_smul]; abel
  have h2 : ‖(-(τ * (h a - h b))) • inwardUnit‖ ≤ ‖a - b‖ / 2 := by
    rw [norm_smul, norm_inwardUnit, mul_one, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hh.abs_sub_le a b)
  rw [h1]
  have := norm_sub_norm_le (a - b) ((-(τ * (h a - h b))) • inwardUnit)
  linarith

theorem injective_chartPush (hτ : τ ∈ Icc (0 : ℝ) 1) : Function.Injective (chartPush q h τ) := by
  intro x y hxy
  by_cases hx : x ∈ (extChartAt (𝓡∂ 2) q).source <;>
    by_cases hy : y ∈ (extChartAt (𝓡∂ 2) q).source
  · have h1 := hh.norm_sub_le hτ hx hy
    rw [hxy, sub_self, norm_zero] at h1
    exact (extChartAt (𝓡∂ 2) q).injOn hx hy
      (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))))
  · rw [chartPush_of_notMem hy] at hxy
    exact absurd (hxy ▸ hh.chartPush_mem_source hτ hx) hy
  · rw [chartPush_of_notMem hx] at hxy
    exact absurd (hxy ▸ hh.chartPush_mem_source hτ hy) hx
  · rwa [chartPush_of_notMem hx, chartPush_of_notMem hy] at hxy

/-- Near a point outside the chart nothing moves. -/
theorem eventually_chartPush_eq (hx : x ∉ (extChartAt (𝓡∂ 2) q).source) :
    ∀ᶠ y in 𝓝 x, ∀ τ, chartPush q h τ y = y := by
  obtain ⟨K, hK, hKs, h0⟩ := hh.eq_zero
  filter_upwards [hK.isOpen_compl.mem_nhds fun hxK => hx (hKs hxK)] with y hy τ
  exact chartPush_of_eq_zero fun hys => h0 y hys hy

theorem isSpreadingAt_chartPush (hτ : τ ∈ Icc (0 : ℝ) 1) (x : S.carrier) :
    IsSpreadingAt (chartPush q h τ) x := by
  by_cases hx : x ∈ (extChartAt (𝓡∂ 2) q).source
  · refine ⟨q, by rwa [← extChartAt_source (𝓡∂ 2)], ?_, 1 / 2, by norm_num, ?_⟩
    · rw [← extChartAt_source (𝓡∂ 2)]
      exact hh.chartPush_mem_source hτ hx
    · have hN := (isOpen_extChartAt_source (I := 𝓡∂ 2) q).mem_nhds hx
      filter_upwards [prod_mem_nhds hN hN] with p hp
      exact hh.norm_sub_le hτ hp.1 hp.2
  · have h1 := hh.eventually_chartPush_eq hx
    refine ⟨x, mem_chart_source _ x, ?_, 1, one_pos, ?_⟩
    · rw [h1.self_of_nhds]
      exact mem_chart_source _ x
    · filter_upwards [prod_mem_nhds h1 h1] with p hp
      rw [hp.1, hp.2, one_mul]

theorem chartPush_marked {p : S.carrier} (hp : p ∈ S.marked) : chartPush q h τ p = p := by
  refine chartPush_of_eq_zero fun hps => ?_
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨k, -, hk⟩ := hh.cone hp
    simpa using hk.self_of_nhds
  · exact (hh.marked p hp hpq hps).self_of_nhds

/-- The images of a smooth family of regular multicurves are smooth. -/
theorem contMDiffOn_chartPush {isArc : Fin n → Bool} {c : Fin n → ℝ → ℝ → S.carrier}
    (hc : IsRegularFamily S isArc c) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => chartPush q h (σ p.1) (c i p.1 p.2)) (univ ×ˢ paramDomain (isArc i)) := by
  rintro ⟨s₀, t₀⟩ hp
  have hci := hc.contMDiffOn i
  set A := (univ : Set ℝ) ×ˢ paramDomain (isArc i) with hA
  have hcont := hci.continuousOn (s₀, t₀) hp
  set e := extChartAt (𝓡∂ 2) q with he
  by_cases hx : c i s₀ t₀ ∈ e.source
  · -- the family near the point, in the chart
    set B := A ∩ (fun p : ℝ × ℝ => c i p.1 p.2) ⁻¹' e.source with hB
    have hBA : B ∈ 𝓝[A] (s₀, t₀) := inter_mem self_mem_nhdsWithin
      (hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓡∂ 2) q).mem_nhds hx))
    have hpB : (s₀, t₀) ∈ B := ⟨hp, hx⟩
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => e (c i p.1 p.2)) B := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun p : ℝ × ℝ => e (c i p.1 p.2)) B :=
        (contMDiffOn_extChartAt (x := q)).comp (hci.mono inter_subset_left) fun p hp => by
          have := hp.2
          rwa [he, mem_preimage, extChartAt_source] at this
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
      exact contMDiffOn_iff_contDiffOn.1 h1
    have h2 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => h (e (c i p.1 p.2))) B (s₀, t₀) := by
      by_cases hq : q ∈ S.marked → e (c i s₀ t₀) ≠ e q
      · exact (hh.contDiffAt _ hq).comp_contDiffWithinAt (s₀, t₀) (h1 _ hpB)
      · simp only [Classical.not_imp, ne_eq, not_not] at hq
        have hcq : c i s₀ t₀ = q := e.injOn hx (mem_extChartAt_source q) hq.2
        obtain ⟨hi, b, rfl⟩ := (mem_innerDomain_or_eq_endParam hp.2).resolve_left fun ht =>
          (hc.isRegular s₀).notMem i t₀ ht (hcq.symm ▸ hq.1)
        obtain ⟨k, -, hk⟩ := hh.cone hq.1
        have h3 := (contDiffWithinAt_const (c := k)).mul
          ((hc.contDiffWithinAt_norm hi b s₀ hcq).mono inter_subset_left : ContDiffWithinAt ℝ ∞
            (fun p : ℝ × ℝ => ‖e (c i p.1 p.2) - e q‖) B (s₀, endParam b))
        refine h3.congr_of_eventuallyEq ?_ ?_
        · have h4 := (h1.continuousOn _ hpB).tendsto
          dsimp only at h4
          rw [hq.2] at h4
          exact h4.eventually hk
        · dsimp only
          rw [hq.2]
          exact hk.self_of_nhds
    have h3 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ =>
        e (c i p.1 p.2) + (σ p.1 * h (e (c i p.1 p.2))) • inwardUnit) B (s₀, t₀) :=
      (h1 _ hpB).add (((hσ.comp contDiff_fst).contDiffWithinAt.mul h2).smul
        contDiffWithinAt_const)
    have h4 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × ℝ => e (c i p.1 p.2) + (σ p.1 * h (e (c i p.1 p.2))) • inwardUnit) B
        (s₀, t₀) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact h3.contMDiffWithinAt
    have hmaps : MapsTo (fun p : ℝ × ℝ =>
        e (c i p.1 p.2) + (σ p.1 * h (e (c i p.1 p.2))) • inwardUnit) B e.target := fun p hp =>
      hh.mem_target _ (e.map_source hp.2) _ (hσ' _)
    have h5 := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (n := ∞) q _ (hmaps hpB)).comp (s₀, t₀) h4
      hmaps
    exact (h5.congr (fun p hp => if_pos hp.2) (if_pos hx)).mono_of_mem_nhdsWithin hBA
  · have h1 := hh.eventually_chartPush_eq hx
    refine (hci _ hp).congr_of_eventuallyEq ?_ (h1.self_of_nhds _)
    filter_upwards [hcont.tendsto.eventually h1] with p hp using hp _

/-- **The push preserves smooth families of regular multicurves.** -/
theorem isRegularFamily {isArc : Fin n → Bool} {c : Fin n → ℝ → ℝ → S.carrier}
    (hc : IsRegularFamily S isArc c) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) :
    IsRegularFamily S isArc fun i s t => chartPush q h (σ s) (c i s t) := by
  have h1 := hh.contMDiffOn_chartPush hc hσ hσ'
  refine ⟨h1, fun s => (hc.isRegular s).map (hh.injective_chartPush (hσ' s))
    (fun p hp => hh.chartPush_marked hp) (hh.isSpreadingAt_chartPush (hσ' s)) fun i => ?_⟩
  exact (h1 i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun t ht => ⟨trivial, ht⟩

end IsPushProfile

end Published3.Links.MarkedLink
