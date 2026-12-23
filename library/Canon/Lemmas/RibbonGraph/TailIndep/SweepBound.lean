/-
Linear lower bounds for the distance between the moving core of a generic sweep and a family of
curves.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem
import Canon.Lemmas.Analysis.ZeroLowerBound
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Lower bounds for the gap of a generic sweep

For a sweep that is generic with respect to a finite family of smooth curves of space, the
position `S.gap (ρ i) (s, t)` of the point of parameter `t` of the curve `ρ i` relative to the
core of the time `s` vanishes exactly at the events, and its derivative is invertible there.
Hence its norm is bounded below by a multiple of the distance to the events.

## Main results

* `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_pos_mul_min_le_norm_gap`: the bound
  `lam * min d 1 ≤ ‖S.gap (ρ i) p‖` for the times between `-1` and `2`, where `d` is at most the
  distance from `p` to every event of the curve.
* `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_near_event`: near the time of an
  event, a point with a small gap lies on the curve of the event, and its gap is at least a
  multiple of its distance to the event.
* `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_pos_mul_min_le_norm_gap_of_time`: the
  bound for all times, where `d` is at most the distance from the time of `p` to the time of
  every event of the curve.
* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_pos_mul_le_norm_gap`: at the times at distance at
  least `d` from the times of all events, the gaps are at least `lam * d`, for all small `d`.
* `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_isolated`: within `kap * μ₀` of the
  time of an event, a point with a gap of at most `M * μ₀` lies on the curve of the event, and
  its parameter is within `Lam * M * μ₀` of the parameter of the event, for all small `μ₀`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {S : τ.Sweep c} {ι : Type*}
  {ρ : ι → ℝ → ℝ × ℝ × ℝ} {e : ι → ℝ}

/-- Before the time `0` the gap is the gap of the time `0`. -/
theorem gap_of_nonpos (ρ : ℝ → ℝ × ℝ × ℝ) {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    S.gap ρ p = S.gap ρ (0, p.2) := by
  change _ - S.A (p.1, (ρ p.2).2.2) = _ - S.A (0, (ρ p.2).2.2)
  rw [S.eq_of_nonpos (p.1, (ρ p.2).2.2) hp, S.eq_of_nonpos (0, (ρ p.2).2.2) le_rfl]

/-- After the time `1` the gap is the gap of the time `1`. -/
theorem gap_of_one_le (ρ : ℝ → ℝ × ℝ × ℝ) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    S.gap ρ p = S.gap ρ (1, p.2) := by
  change _ - S.A (p.1, (ρ p.2).2.2) = _ - S.A (1, (ρ p.2).2.2)
  rw [S.eq_of_one_le (p.1, (ρ p.2).2.2) hp, S.eq_of_one_le (1, (ρ p.2).2.2) le_rfl]

namespace IsGeneric

/-- **The gap is bounded below by the distance to the events.** For a sweep that is generic
with respect to a finite family of smooth curves there is `lam > 0` such that, at the times
between `-1` and `2`, the gap between a point of a curve at a height at which the cores move
and the core is at least `lam * min d 1`, whenever every event of the curve is at distance at
least `d` from the time and the parameter of the point. -/
theorem exists_pos_mul_min_le_norm_gap [Finite ι] (hgen : S.IsGeneric ρ e)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) :
    ∃ lam > 0, ∀ i, ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1 : ℝ) 2 → p.2 ∈ Icc 0 (e i) →
      (ρ i p.2).2.2 ∈ Icc S.b S.z₀ → ∀ d : ℝ, (∀ q, S.IsEvent ρ e i q → d ≤ dist p q) →
        lam * min d 1 ≤ ‖S.gap (ρ i) p‖ := by
  have key : ∀ i, ∃ lam > 0, ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1 : ℝ) 2 → p.2 ∈ Icc 0 (e i) →
      (ρ i p.2).2.2 ∈ Icc S.b S.z₀ → ∀ d : ℝ, (∀ q, S.IsEvent ρ e i q → d ≤ dist p q) →
        lam * min d 1 ≤ ‖S.gap (ρ i) p‖ := by
    intro i
    have hcont : Continuous fun t => (ρ i t).2.2 :=
      continuous_snd.comp (continuous_snd.comp (hρ i).continuous)
    have hR : IsCompact
        (Icc (-1 : ℝ) 2 ×ˢ (Icc 0 (e i) ∩ (fun t => (ρ i t).2.2) ⁻¹' Icc S.b S.z₀)) :=
      isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_Icc.preimage hcont))
    obtain ⟨lam, hlam, h⟩ := hR.exists_pos_mul_min_le_norm_of_det_ne_zero isOpen_univ
      (subset_univ _) ((S.contDiff_gap (hρ i)).contDiffOn.of_le (by norm_num))
      fun q hq h0 => hgen.det_ne_zero i q ⟨hq.2.1, hq.2.2, h0⟩
    exact ⟨lam, hlam, fun p h1 h2 h3 d hd =>
      h p ⟨h1, h2, h3⟩ d fun q hq h0 => hd q ⟨hq.2.1, hq.2.2, h0⟩⟩
  choose lam hlam h using key
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min lam
    refine ⟨lam i₀, hlam i₀, fun i p h1 h2 h3 d hd => ?_⟩
    rcases le_or_gt d 0 with hd0 | hd0
    · exact (mul_nonpos_of_nonneg_of_nonpos (hlam i₀).le ((min_le_left _ _).trans hd0)).trans
        (norm_nonneg _)
    · exact (mul_le_mul_of_nonneg_right (hi₀ i) (le_min hd0.le zero_le_one)).trans
        (h i p h1 h2 h3 d hd)

/-- **Near an event a small gap belongs to the event.** For a sweep that is generic with respect
to a finite family of smooth curves there are `lam > 0` and `δ > 0` such that, within `δ` of the
time of an event, a point of a curve of the family, at a height at which the cores move, whose
gap to the core is at most `lam * δ` lies on the curve of the event, and its gap is at least
`lam` times its distance to the event. -/
theorem exists_near_event [Finite ι] (hgen : S.IsGeneric ρ e) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) :
    ∃ lam > 0, ∃ δ > 0, ∀ i₀ p₀, S.IsEvent ρ e i₀ p₀ → ∀ i, ∀ p : ℝ × ℝ, |p.1 - p₀.1| ≤ δ →
      p.2 ∈ Icc 0 (e i) → (ρ i p.2).2.2 ∈ Icc S.b S.z₀ → ‖S.gap (ρ i) p‖ ≤ lam * δ →
        i = i₀ ∧ lam * dist p p₀ ≤ ‖S.gap (ρ i) p‖ := by
  obtain ⟨lam, hlam, hb⟩ := hgen.exists_pos_mul_min_le_norm_gap hρ
  -- the times of the events are finitely many: they are separated
  have hT : ((fun x : ι × ℝ × ℝ => x.2.1) '' {x | S.IsEvent ρ e x.1 x.2}).Finite :=
    hgen.finite.image _
  obtain ⟨σ, hσ, hsep⟩ : ∃ σ > 0, ∀ i q j q', S.IsEvent ρ e i q → S.IsEvent ρ e j q' →
      q.1 ≠ q'.1 → σ ≤ |q.1 - q'.1| := by
    by_cases hnt : ((fun x : ι × ℝ × ℝ => x.2.1) '' {x | S.IsEvent ρ e x.1 x.2}).Nontrivial
    · refine ⟨_, hT.infsep_pos_iff_nontrivial.2 hnt, fun i q j q' hq hq' hne => ?_⟩
      rw [← Real.dist_eq]
      exact Set.infsep_le_dist_of_mem ⟨(i, q), hq, rfl⟩ ⟨(j, q'), hq', rfl⟩ hne
    · exact ⟨1, one_pos, fun i q j q' hq hq' hne =>
        absurd ⟨q.1, ⟨(i, q), hq, rfl⟩, q'.1, ⟨(j, q'), hq', rfl⟩, hne⟩ hnt⟩
  have hδ4 : min (1 / 4 : ℝ) (σ / 4) ≤ 1 / 4 := min_le_left _ _
  have hδσ : min (1 / 4 : ℝ) (σ / 4) ≤ σ / 4 := min_le_right _ _
  have hδ0 : 0 < min (1 / 4 : ℝ) (σ / 4) := lt_min (by norm_num) (by positivity)
  refine ⟨lam, hlam, min (1 / 4) (σ / 4), hδ0, fun i₀ p₀ h₀ i p hp1 hp2 hp3 hgap => ?_⟩
  have ht₀ := hgen.time_mem i₀ p₀ h₀
  have hp1' : p.1 ∈ Icc (-1 : ℝ) 2 := by
    have h := abs_le.1 hp1
    constructor <;> linarith [ht₀.1, ht₀.2]
  have hfin : {q | S.IsEvent ρ e i q}.Finite :=
    (hgen.finite.image Prod.snd).subset fun q hq => ⟨(i, q), hq, rfl⟩
  rcases {q | S.IsEvent ρ e i q}.eq_empty_or_nonempty with hemp | hne
  · -- a curve without events has a gap of at least `lam`
    have h1 := hb i p hp1' hp2 hp3 1 fun q hq =>
      absurd (show q ∈ {q | S.IsEvent ρ e i q} from hq) (by rw [hemp]; exact notMem_empty q)
    rw [min_self, mul_one] at h1
    nlinarith
  · -- the nearest event of the curve
    obtain ⟨q₁, hq₁, hmin⟩ := Set.exists_min_image _ (fun q => dist p q) hfin hne
    have h1 := hb i p hp1' hp2 hp3 (dist p q₁) fun q hq => hmin q hq
    have h2 : min (dist p q₁) 1 ≤ min (1 / 4 : ℝ) (σ / 4) :=
      le_of_mul_le_mul_left (h1.trans hgap) hlam
    have h3 : dist p q₁ ≤ min (1 / 4 : ℝ) (σ / 4) := by
      rcases min_le_iff.1 h2 with h | h
      · exact h
      · linarith
    have h4 : |p.1 - q₁.1| ≤ min (1 / 4 : ℝ) (σ / 4) := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans (Prod.dist_eq (x := p) (y := q₁) ▸ h3)
    have h5 : q₁.1 = p₀.1 := by
      by_contra hne'
      have h6 := hsep i q₁ i₀ p₀ hq₁ h₀ hne'
      have h7 : |q₁.1 - p₀.1| ≤ |q₁.1 - p.1| + |p.1 - p₀.1| := abs_sub_le _ _ _
      rw [abs_sub_comm q₁.1 p.1] at h7
      linarith
    obtain ⟨hi, hq⟩ := hgen.time_injective i q₁ i₀ p₀ hq₁ h₀ h5
    refine ⟨hi, ?_⟩
    rw [← hq]
    calc lam * dist p q₁ = lam * min (dist p q₁) 1 := by rw [min_eq_left (by linarith)]
      _ ≤ ‖S.gap (ρ i) p‖ := h1

/-- **The gap is bounded below by the distance to the times of the events, at all times.** For a
sweep that is generic with respect to a finite family of smooth curves there is `lam > 0` such
that the gap between a point of a curve at a height at which the cores move and the core of any
time is at least `lam * min d 1`, whenever the time of every event of the curve is at distance
at least `d` from the time. -/
theorem exists_pos_mul_min_le_norm_gap_of_time [Finite ι] (hgen : S.IsGeneric ρ e)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) :
    ∃ lam > 0, ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 (e i) → (ρ i p.2).2.2 ∈ Icc S.b S.z₀ →
      ∀ d : ℝ, (∀ q, S.IsEvent ρ e i q → d ≤ |p.1 - q.1|) →
        lam * min d 1 ≤ ‖S.gap (ρ i) p‖ := by
  obtain ⟨lam, hlam, hb⟩ := hgen.exists_pos_mul_min_le_norm_gap hρ
  -- the times of the events keep a distance from the ends `0` and `1`
  obtain ⟨θ, hθ, hθ1, hθe⟩ : ∃ θ > 0, θ ≤ 1 ∧
      ∀ i q, S.IsEvent ρ e i q → θ ≤ q.1 ∧ θ ≤ 1 - q.1 := by
    rcases {x : ι × ℝ × ℝ | S.IsEvent ρ e x.1 x.2}.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, le_rfl, fun i q hq =>
        absurd (show (i, q) ∈ {x : ι × ℝ × ℝ | S.IsEvent ρ e x.1 x.2} from hq)
          (by rw [hemp]; exact notMem_empty _)⟩
    · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image _
        (fun x : ι × ℝ × ℝ => min x.2.1 (1 - x.2.1)) hgen.finite hne
      have hx' := hgen.time_mem x.1 x.2 hx
      refine ⟨min x.2.1 (1 - x.2.1), lt_min hx'.1 (sub_pos.2 hx'.2),
        (min_le_left _ _).trans hx'.2.le, fun i q hq => ?_⟩
      have h := hmin (i, q) hq
      exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hfst : ∀ p q : ℝ × ℝ, |p.1 - q.1| ≤ dist p q := fun p q => by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  refine ⟨lam * θ, mul_pos hlam hθ, fun i p hp2 hp3 d hd => ?_⟩
  have hle : lam * θ * min d 1 ≤ lam * θ :=
    mul_le_of_le_one_right (mul_pos hlam hθ).le (min_le_right _ _)
  rcases le_or_gt p.1 0 with h0 | h0
  · -- before the time `0`
    rw [gap_of_nonpos _ h0]
    have h1 := hb i (0, p.2) ⟨by norm_num, by norm_num⟩ hp2 hp3 θ fun q hq => by
      refine le_trans ?_ (hfst (0, p.2) q)
      have h2 := (hθe i q hq).1
      rw [zero_sub, abs_neg, abs_of_nonneg (hθ.le.trans h2)]
      exact h2
    rw [min_eq_left hθ1] at h1
    exact hle.trans h1
  rcases le_or_gt 1 p.1 with h1 | h1
  · -- after the time `1`
    rw [gap_of_one_le _ h1]
    have h2 := hb i (1, p.2) ⟨by norm_num, by norm_num⟩ hp2 hp3 θ fun q hq => by
      refine le_trans ?_ (hfst (1, p.2) q)
      have h3 := (hθe i q hq).2
      rw [abs_of_nonneg (hθ.le.trans h3)]
      exact h3
    rw [min_eq_left hθ1] at h2
    exact hle.trans h2
  · -- between the times `0` and `1`
    have h2 := hb i p ⟨by linarith, by linarith⟩ hp2 hp3 d fun q hq =>
      (hd q hq).trans (hfst p q)
    rcases le_or_gt d 0 with hd0 | hd0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos hlam hθ).le
        ((min_le_left _ _).trans hd0)).trans (norm_nonneg _)
    · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlam.le hθ1)
        (le_min hd0.le zero_le_one)).trans h2

/-- **Near an event, points with a small gap are isolated on the curve of the event.** For an
event `p` of the curve `i₀` of a sweep that is generic with respect to a finite family of smooth
curves there is `Lam > 0` such that, for all `M` and `kap`, and all small `μ₀`: within
`kap * μ₀` of the time of the event, a point of a curve of the family at a height at which the
cores move whose gap to the core is at most `M * μ₀` lies on the curve `i₀`, and its parameter
is within `Lam * M * μ₀` of the parameter of the event. -/
theorem exists_isolated [Finite ι] (hgen : S.IsGeneric ρ e) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    {i₀ : ι} {p : ℝ × ℝ} (hp : S.IsEvent ρ e i₀ p) :
    ∃ Lam > 0, ∀ M kap : ℝ, 0 ≤ M → 0 ≤ kap → ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ,
      |s - p.1| ≤ kap * μ₀ → ∀ i, ∀ t ∈ Icc 0 (e i), (ρ i t).2.2 ∈ Icc S.b S.z₀ →
        ‖S.gap (ρ i) (s, t)‖ ≤ M * μ₀ → i = i₀ ∧ |t - p.2| ≤ Lam * M * μ₀ := by
  obtain ⟨lam, hlam, δ, hδ, h⟩ := hgen.exists_near_event hρ
  refine ⟨lam⁻¹, inv_pos.2 hlam, fun M kap hM hkap => ?_⟩
  refine ⟨min (δ / (kap + 1)) (lam * δ / (M + 1)), lt_min (by positivity) (by positivity),
    fun μ₀ hμ₀ s hs i t ht hh hg => ?_⟩
  have h1 : kap * μ₀ ≤ δ := by
    have h2 : μ₀ ≤ δ / (kap + 1) := hμ₀.2.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [hμ₀.1]
  have h3 : M * μ₀ ≤ lam * δ := by
    have h2 : μ₀ ≤ lam * δ / (M + 1) := hμ₀.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [hμ₀.1]
  obtain ⟨hi, hd⟩ := h i₀ p hp i (s, t) (hs.trans h1) ht hh (hg.trans h3)
  refine ⟨hi, ?_⟩
  have h4 : |t - p.2| ≤ dist (s, t) p := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h5 : lam * |t - p.2| ≤ M * μ₀ :=
    (mul_le_mul_of_nonneg_left h4 hlam.le).trans (hd.trans hg)
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
  exact h5

end IsGeneric

variable (S) (ρ) (e)

/-- **Away from the times of the events the gaps are not small.** For a sweep that is generic
with respect to a finite family of smooth curves there are `lam > 0` and `ε₀ > 0` such that, for
`d ≤ ε₀`, at a time at distance at least `d` from the times of all the events, the gap between
every point of a curve of the family at a height at which the cores move and the core of the
time is at least `lam * d`. -/
theorem exists_pos_mul_le_norm_gap [Finite ι] (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (hgen : S.IsGeneric ρ e) :
    ∃ lam > 0, ∃ ε₀ > 0, ∀ d ≤ ε₀, ∀ s : ℝ, (∀ i q, S.IsEvent ρ e i q → d ≤ |s - q.1|) →
      ∀ i, ∀ t ∈ Icc 0 (e i), (ρ i t).2.2 ∈ Icc S.b S.z₀ → lam * d ≤ ‖S.gap (ρ i) (s, t)‖ := by
  obtain ⟨lam, hlam, h⟩ := hgen.exists_pos_mul_min_le_norm_gap_of_time hρ
  refine ⟨lam, hlam, 1, one_pos, fun d hd s hev i t ht hh => ?_⟩
  have h1 := h i (s, t) ht hh d fun q hq => hev i q hq
  rwa [min_eq_left hd] at h1

end Sweep

end TailSystem

end Diagram

end RibbonGraphB
