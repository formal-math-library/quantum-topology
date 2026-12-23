/-
Systems of tails close to a system that is clear for all narrower bands.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Width

/-!
# Systems of tails near a clear system

Let `τ` be a system of tails that is clear for all narrower bands, and let a row `a c` below
the bottom base be given for every coupon, with a second row `b c` between it and the base. A
system of tails `σ` whose bands and fans lie in those of `τ` and whose charts are the charts of
`τ` from the rows `a c` on is again clear for all narrower bands, provided that below these rows
its charts stay close enough to the middle columns of `τ` and are injective on the parts of the
bands below the rows `b c`. How close is close enough depends on `τ` and on the rows only.

## Main results

* `RibbonGraphB.Diagram.TailSystem.legCurveAt_fanColumn_mem_unitSquare`: the continuations of
  the legs towards the columns of the fan stay in the unit square until they reach its bottom
  base.
* `RibbonGraphB.Diagram.TailSystem.mem_fan_column`: below the bottom base, the fan of a coupon
  contains the points of the middle column at the heights of its points.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_isFanClear_of_close`: the criterion.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem}

/-- Until the continuation of a leg towards a column of the fan reaches the bottom base of the
square, it lies in the unit square. -/
theorem legCurveAt_fanColumn_mem_unitSquare (τ : D.TailSystem) (ℓ : D.graph.Leg) {θ s : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc 0 (D.legTimeAt ℓ)) :
    D.legCurveAt ℓ (τ.fanColumn ℓ θ) s ∈ unitSquare := by
  have hcm := τ.legColumn_mem ℓ
  have hp : |τ.fanColumn ℓ θ - (τ ℓ.coupon).column| < (τ ℓ.coupon).halfWidth := by
    rw [fanColumn, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hθ.2)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hp' := abs_lt.1 hp
  refine D.legCurveAt_mem_unitSquare ℓ ⟨?_, ?_⟩ (fun htop => ?_) hs
  · linarith [(τ ℓ.coupon).column_pos]
  · linarith [(τ ℓ.coupon).column_lt]
  · have hx := D.legX_mem_legPos ℓ
    rw [htop] at hx
    linarith [(τ ℓ.coupon).lt_column _ hx]

/-- A point of the fan of a coupon below the bottom base lies in the band. -/
theorem mem_band_of_mem_fan {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ τ.fan c)
    (h0 : q.2 < 0) : q ∈ (τ c).band := by
  rcases τ.fan_subset c hq with h | h
  · exact absurd h.1.2.1 (not_le.2 h0)
  · exact h

/-- Below the bottom base, the fan of a coupon contains the point of the middle column at the
height of each of its points. -/
theorem mem_fan_column {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ τ.fan c)
    (h0 : q.2 < 0) : ((τ c).column, q.2) ∈ τ.fan c := by
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, ⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := mem_iUnion.1 hq
  simp only at hθ hs h0 ⊢
  rcases le_or_gt s (D.legTimeAt ℓ) with hle | hgt
  · exact absurd (τ.legCurveAt_fanColumn_mem_unitSquare ℓ hθ ⟨hs.1, hle⟩).2.1 (not_le.2 h0)
  · rw [D.legCurveAt_of_ge ℓ _ hgt.le]
    refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, (0, s), ⟨⟨le_rfl, zero_le_one⟩, hs⟩, ?_⟩⟩
    simp only [fanColumn_zero]
    rw [D.legCurveAt_of_ge ℓ _ hgt.le]

/-- A compact set and a closed set that are disjoint have disjoint `ρ`-thickenings for all small
enough `ρ > 0`. -/
private theorem eventually_disjoint_thickening {X : Type*} [PseudoMetricSpace X] {s t : Set X}
    (hs : IsCompact s) (ht : IsClosed t) (h : Disjoint s t) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Disjoint (Metric.thickening ρ s) (Metric.thickening ρ t) := by
  obtain ⟨δ, hδ, hd⟩ := h.exists_thickenings hs ht
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  exact hd.mono (Metric.thickening_mono hρ.2.le _) (Metric.thickening_mono hρ.2.le _)

/-- **A system of tails close to a clear one is clear.** Let `τ` be clear for all narrower
bands, and for every coupon `c` let `a c < b c < 0` be two rows. There is `ρ > 0` such that
every system of tails `σ` with the following properties is clear for all narrower bands: its
fans and bands lie in those of `τ`; its charts are the charts of `τ` from the row `a c` on;
below this row the chart of `c` carries every point of the band to within `ρ` of the point of
the middle column of `τ` in the same row; and the chart of `c` does not identify a point of the
band below the row `a c` with another point of the band below the row `b c`. -/
theorem IsFanClear.exists_forall_isFanClear_of_close (hτ : τ.IsFanClear)
    {a b : Fin D.graph.coupons → ℝ} (hab : ∀ c, a c < b c) (hb : ∀ c, b c < 0) :
    ∃ ρ > 0, ∀ σ : D.TailSystem, (∀ c, σ.fan c ⊆ τ.fan c) → (∀ c, (σ c).band ⊆ (τ c).band) →
      (∀ c q, a c ≤ q.2 → (σ c).chart q = (τ c).chart q) →
      (∀ c, ∀ q ∈ (σ c).band, q.2 ≤ a c →
        dist ((σ c).chart q) ((τ c).chart ((τ c).column, q.2)) < ρ) →
      (∀ c, ∀ q ∈ (σ c).band, ∀ q' ∈ (σ c).band, q.2 ≤ a c → q'.2 ≤ b c →
        (σ c).chart q = (σ c).chart q' → q = q') →
      σ.IsFanClear := by
  have hcont : ∀ c, Continuous (τ c).chart := fun c => (τ c).chart_contDiff.continuous
  have hband : ∀ c, IsCompact ((τ c).chart '' (τ c).band) := fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (hcont c)
  have hfan : ∀ c, IsCompact ((τ c).chart '' τ.fan c) := fun c =>
    (τ.isCompact_fan c).image (hcont c)
  have hcolmem : ∀ c, ∀ q ∈ (τ c).band, (((τ c).column, q.2) : ℝ × ℝ) ∈ (τ c).band :=
    fun c q hq => ⟨⟨by simp only; linarith [(τ c).halfWidth_pos],
      by simp only; linarith [(τ c).halfWidth_pos]⟩, hq.2⟩
  -- the ribbons stay away from the bands
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c r, Disjoint
      (Metric.thickening ρ (D.strand r '' Icc (0 : ℝ) 1))
      (Metric.thickening ρ ((τ c).chart '' (τ c).band)) := by
    refine eventually_all.2 fun c => eventually_all.2 fun r => ?_
    refine eventually_disjoint_thickening
      (isCompact_Icc.image (D.strand_contDiff r).continuous) (hband c).isClosed ?_
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hmem
    exact hτ.strand_notMem c r s hs hmem
  -- the bands stay away from the fans of the other coupons
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c c', c ≠ c' → Disjoint
      (Metric.thickening ρ ((τ c).chart '' (τ c).band))
      (Metric.thickening ρ ((τ c').chart '' τ.fan c')) := by
    refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    by_cases hne : c = c'
    · exact Eventually.of_forall fun ρ h => absurd hne h
    · filter_upwards [eventually_disjoint_thickening (hband c) (hfan c').isClosed
        (hτ.disjoint c c' hne)] with ρ hρ _
      exact hρ
  -- the lower part of the middle column stays away from the upper parts of the fan and band
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c, Disjoint
      (Metric.thickening ρ ((τ c).chart '' ((τ.fan c ∪ (τ c).band) ∩ {p | b c ≤ p.2})))
      (Metric.thickening ρ ((τ c).chart '' (({(τ c).column} : Set ℝ) ×ˢ
        Icc (-(τ c).depth) (a c)))) := by
    refine eventually_all.2 fun c => ?_
    refine eventually_disjoint_thickening ?_ ?_ ?_
    · exact ((((τ.isCompact_fan c).union (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_le continuous_const continuous_snd))).image (hcont c)
    · exact ((isCompact_singleton.prod isCompact_Icc).image (hcont c)).isClosed
    · rw [Set.disjoint_left]
      rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩ ⟨⟨x, t⟩, ⟨hx, ht⟩, e⟩
      have hx' : x = (τ c).column := hx
      subst hx'
      have hmem : (((τ c).column, t) : ℝ × ℝ) ∈ τ.fan c ∪ (τ c).band :=
        Or.inr ⟨⟨by simp only; linarith [(τ c).halfWidth_pos],
          by simp only; linarith [(τ c).halfWidth_pos]⟩, ht.1,
          by simp only; linarith [ht.2, hab c, hb c]⟩
      have e' := hτ.injOn c hmem hp e
      have hpb' : b c ≤ p.2 := hpb
      rw [← e'] at hpb'
      simp only at hpb'
      linarith [ht.2, hab c]
  obtain ⟨ρ, ⟨hρ1, hρ2, hρ3⟩, hρ⟩ :=
    ((h1.and (h2.and h3)).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hρ0 : 0 < ρ := hρ
  refine ⟨ρ, hρ0, fun σ hfanσ hbandσ htop hclose hinj => ?_⟩
  -- the image of a point of a band of `σ` is close to the band of `τ`
  have hnearband : ∀ c, ∀ q ∈ (σ c).band,
      (σ c).chart q ∈ Metric.thickening ρ ((τ c).chart '' (τ c).band) := by
    intro c q hq
    rcases le_or_gt (a c) q.2 with h | h
    · rw [htop c q h]
      exact Metric.self_subset_thickening hρ0 _ ⟨q, hbandσ c hq, rfl⟩
    · rw [Metric.mem_thickening_iff]
      exact ⟨_, ⟨_, hcolmem c q (hbandσ c hq), rfl⟩, hclose c q hq h.le⟩
  -- the image of a point of a fan of `σ` is close to the image of the fan of `τ`
  have hnearfan : ∀ c, ∀ q ∈ σ.fan c,
      (σ c).chart q ∈ Metric.thickening ρ ((τ c).chart '' τ.fan c) := by
    intro c q hq
    rcases le_or_gt (a c) q.2 with h | h
    · rw [htop c q h]
      exact Metric.self_subset_thickening hρ0 _ ⟨q, hfanσ c hq, rfl⟩
    · have h0 : q.2 < 0 := by linarith [hab c, hb c]
      rw [Metric.mem_thickening_iff]
      exact ⟨_, ⟨_, mem_fan_column (hfanσ c hq) h0, rfl⟩,
        hclose c q (mem_band_of_mem_fan hq h0) h.le⟩
  -- a point below the row `a c` is not identified with a point above the row `b c`
  have hmixed : ∀ c, ∀ q ∈ σ.fan c ∪ (σ c).band, ∀ q' ∈ σ.fan c ∪ (σ c).band, q.2 ≤ a c →
      (σ c).chart q = (σ c).chart q' → q = q' := by
    intro c q hq q' hq' hqa e
    have h0 : q.2 < 0 := by linarith [hab c, hb c]
    have hqband : q ∈ (σ c).band := hq.elim (fun h => mem_band_of_mem_fan h h0) id
    rcases le_or_gt q'.2 (b c) with h | h
    · have hq'band : q' ∈ (σ c).band :=
        hq'.elim (fun h' => mem_band_of_mem_fan h' (by linarith [hb c])) id
      exact hinj c q hqband q' hq'band hqa h e
    · exfalso
      have hq'τ : q' ∈ τ.fan c ∪ (τ c).band := hq'.imp (fun h' => hfanσ c h') fun h' => hbandσ c h'
      have hY : (σ c).chart q' ∈ Metric.thickening ρ
          ((τ c).chart '' ((τ.fan c ∪ (τ c).band) ∩ {p | b c ≤ p.2})) := by
        rw [htop c q' (by linarith [hab c])]
        exact Metric.self_subset_thickening hρ0 _ ⟨q', ⟨hq'τ, h.le⟩, rfl⟩
      have hZ : (σ c).chart q ∈ Metric.thickening ρ ((τ c).chart '' (({(τ c).column} : Set ℝ) ×ˢ
          Icc (-(τ c).depth) (a c))) := by
        rw [Metric.mem_thickening_iff]
        exact ⟨_, ⟨((τ c).column, q.2), ⟨rfl, (hbandσ c hqband).2.1, hqa⟩, rfl⟩,
          hclose c q hqband hqa⟩
      rw [e] at hZ
      exact Set.disjoint_left.1 (hρ3 c) hY hZ
  refine ⟨fun c r s hs => ?_, fun c c' hne => ?_, fun c => ?_⟩
  · rintro ⟨q, hq, e⟩
    refine Set.disjoint_left.1 (hρ1 c r) (Metric.self_subset_thickening hρ0 _ ⟨s, hs, rfl⟩) ?_
    rw [← e]
    exact hnearband c q hq
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    refine Set.disjoint_left.1 (hρ2 c c' hne) (hnearband c q hq) ?_
    rw [← e]
    exact hnearfan c' q' hq'
  · intro q hq q' hq' e
    rcases le_or_gt q.2 (a c) with h | h
    · exact hmixed c q hq q' hq' h e
    · rcases le_or_gt q'.2 (a c) with h' | h'
      · exact (hmixed c q' hq' q hq h' e.symm).symm
      · rw [htop c q h.le, htop c q' h'.le] at e
        exact hτ.injOn c (hq.imp (fun h' => hfanσ c h') fun h' => hbandσ c h')
          (hq'.imp (fun h' => hfanσ c h') fun h' => hbandσ c h') e

end TailSystem

end Diagram

end RibbonGraphB

end
