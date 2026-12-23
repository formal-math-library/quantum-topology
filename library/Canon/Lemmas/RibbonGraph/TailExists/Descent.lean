/-
Arcs that descend in the complement of a closed set of space, for the existence of tails of the
coupons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Descending arcs off a closed set

Points of space are triples `(x, y, t)` with the height `t` last. An arc that descends is the
graph `t ↦ (α t, t)` of a map `α` from heights to horizontal positions.

* `RibbonGraphB.TailExists.Descends K p p'`: there is a smooth descending arc from `p` down to
  `p'` that misses `K`, whose horizontal position is constant above `p` and below `p'`.
* `Descends.refl`, `Descends.trans`: descending arcs can be put end to end.
* `Descends.of_vertical`, `Descends.of_convex`: vertical segments, and two points of a vertical
  cylinder over a convex set that misses `K`.
* `Descends.of_continuousOn`: a continuous path off a closed set whose height decreases strictly
  can be replaced by a descending arc with the same ends.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

/-- `Descends K p p'`: the point `p'` is not higher than `p`, and there is a smooth arc from `p`
down to `p'` that is a graph over the height and misses `K`. The arc is given by the horizontal
position `α t` of its point at the height `t`; the map `α` is smooth on the whole line, constant
above the height of `p` and constant below the height of `p'`. -/
def Descends (K : Set (ℝ × ℝ × ℝ)) (p p' : ℝ × ℝ × ℝ) : Prop :=
  p'.2.2 ≤ p.2.2 ∧ ∃ α : ℝ → ℝ × ℝ, ContDiff ℝ ∞ α ∧ (∀ t, p.2.2 ≤ t → α t = (p.1, p.2.1)) ∧
    (∀ t, t ≤ p'.2.2 → α t = (p'.1, p'.2.1)) ∧
    ∀ t ∈ Icc p'.2.2 p.2.2, ((α t).1, (α t).2, t) ∉ K

namespace Descends

variable {K : Set (ℝ × ℝ × ℝ)} {p p' p'' : ℝ × ℝ × ℝ}

/-- The lower end of a descending arc is off the set. -/
theorem right_notMem (h : Descends K p p') : p' ∉ K := by
  obtain ⟨hle, α, -, -, hα, hK⟩ := h
  have := hK p'.2.2 ⟨le_rfl, hle⟩
  rwa [hα _ le_rfl] at this

/-- A point off the set descends to itself. -/
protected theorem refl (hp : p ∉ K) : Descends K p p := by
  refine ⟨le_rfl, fun _ => (p.1, p.2.1), contDiff_const, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro t ⟨h1, h2⟩
  obtain rfl : t = p.2.2 := le_antisymm h2 h1
  exact hp

/-- Descending arcs can be put end to end. -/
protected theorem trans (h : Descends K p p') (h' : Descends K p' p'') : Descends K p p'' := by
  obtain ⟨hle, α, hα, hα1, hα2, hαK⟩ := h
  obtain ⟨hle', β, hβ, hβ1, hβ2, hβK⟩ := h'
  refine ⟨hle'.trans hle, fun t => α t + β t - (p'.1, p'.2.1),
    (hα.add hβ).sub contDiff_const, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hα1 t ht, hβ1 t (hle.trans ht), add_sub_cancel_right]
  · intro t ht
    dsimp only
    rw [hα2 t (ht.trans hle'), hβ2 t ht, add_sub_cancel_left]
  · intro t ht
    dsimp only
    rcases le_total p'.2.2 t with h1 | h1
    · have : α t + β t - (p'.1, p'.2.1) = α t := by rw [hβ1 t h1, add_sub_cancel_right]
      rw [this]
      exact hαK t ⟨h1, ht.2⟩
    · have : α t + β t - (p'.1, p'.2.1) = β t := by rw [hα2 t h1, add_sub_cancel_left]
      rw [this]
      exact hβK t ⟨ht.1, h1⟩

/-- A vertical segment off the set is a descending arc. -/
theorem of_vertical {z : ℝ} (hz : z ≤ p.2.2) (h : ∀ t ∈ Icc z p.2.2, (p.1, p.2.1, t) ∉ K) :
    Descends K p (p.1, p.2.1, z) :=
  ⟨hz, fun _ => (p.1, p.2.1), contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun t ht => h t ht⟩

/-- Two points at different heights over a convex set of the plane are joined by a descending arc
if the set misses the part of the cylinder over the convex set between the two heights. -/
theorem of_convex {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) (hp : (p.1, p.2.1) ∈ U)
    (hp' : (p'.1, p'.2.1) ∈ U) (hlt : p'.2.2 < p.2.2)
    (hK : ∀ x ∈ U, ∀ t ∈ Icc p'.2.2 p.2.2, (x.1, x.2, t) ∉ K) : Descends K p p' := by
  refine ⟨hlt.le, fun t => (p'.1, p'.2.1) +
    smoothStep p'.2.2 p.2.2 t • ((p.1, p.2.1) - (p'.1, p'.2.1)), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add ((contDiff_smoothStep _ _).smul contDiff_const)
  · intro t ht
    dsimp only
    rw [smoothStep_of_ge hlt ht, one_smul, add_sub_cancel]
  · intro t ht
    dsimp only
    rw [smoothStep_of_le hlt ht, zero_smul, add_zero]
  · intro t ht
    refine hK _ ?_ t ht
    have := hU hp' hp (sub_nonneg.2 (smoothStep_le_one p'.2.2 p.2.2 t))
      (smoothStep_nonneg p'.2.2 p.2.2 t) (sub_add_cancel _ _)
    convert this using 1
    dsimp only
    rw [smul_sub, sub_smul, one_smul]
    abel

/-- A continuous path off a closed set whose height decreases strictly gives a descending arc
between its ends. -/
theorem of_continuousOn (hK : IsClosed K) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ K)
    (hanti : StrictAntiOn (fun s => (γ s).2.2) (Icc 0 1)) : Descends K (γ 0) (γ 1) := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image_of_continuousOn hγ).exists_thickening_subset_open
    hK.isOpen_compl (by rintro _ ⟨s, hs, rfl⟩; exact hoff s hs)
  obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) δ hδ
  -- a short step of the path is a descending arc
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → s' - s < δ' →
      Descends K (γ s) (γ s') := by
    intro s hs s' hs' hlt hclose
    have hd : dist (γ s') (γ s) < δ := by
      refine huc s' hs' s hs ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]
      exact hclose
    have hd' := hd
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hd'
    have hheight : (γ s').2.2 < (γ s).2.2 := hanti hs hs' hlt
    refine of_convex (convex_ball ((γ s).1, (γ s).2.1) δ) (Metric.mem_ball_self hδ) ?_ hheight ?_
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hd'.1, hd'.2.1⟩
    · intro x hx t ht
      have hmem : (x.1, x.2, t) ∈ Metric.thickening δ (γ '' Icc 0 1) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨γ s, mem_image_of_mem γ hs, ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
        refine ⟨hx.1, hx.2, ?_⟩
        have h3 := hd'.2.2
        rw [Real.dist_eq, abs_lt] at h3 ⊢
        exact ⟨h3.1.trans_le (sub_le_sub ht.1 le_rfl), by linarith [ht.2]⟩
      exact hthick hmem
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ'
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hchain : ∀ i : ℕ, i ≤ N + 1 → Descends K (γ 0) (γ ((i : ℝ) / ((N : ℝ) + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_div]
      exact Descends.refl (hoff 0 ⟨le_rfl, zero_le_one⟩)
    | succ i ih =>
      intro hi
      have hi' : ((i : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      refine (ih (by omega)).trans (hstep _ ⟨by positivity, ?_⟩ _ ⟨by positivity, ?_⟩ ?_ ?_)
      · rw [div_le_one hN0]
        exact (le_add_of_nonneg_right zero_le_one).trans hi'
      · rw [Nat.cast_succ, div_le_one hN0]
        exact hi'
      · rw [Nat.cast_succ]
        exact div_lt_div_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hN0
      · rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
        exact hN
  have := hchain (N + 1) le_rfl
  rwa [Nat.cast_succ, div_self hN0.ne'] at this

end Descends

end RibbonGraphB.TailExists

end
