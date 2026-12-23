/-
The systems of a generic sweep are separated away from the times of its events.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSqueeze
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.SweepBound

/-!
# The systems of a sweep away from its events

The continuations of the legs of the moving tail of a system of a sweep run, at the heights at
which the cores move, in the tube around the core of the time whose radius is half the width of
the band times the length of the shortened rows. The system is separated as soon as this tube
misses the static set of the tail: the ribbons of the diagram, the continuations of the other
coupons and the upper parts of the continuations of the coupon. For a generic sweep the
distance from the core to the static set is bounded below by a multiple of the distance of the
time from the times of the events, so that the systems with a small squeeze factor `μ₀` are
separated at all times farther than a multiple of `μ₀` from the times of the events.

## Main results

* `RibbonGraphB.Diagram.TailSystem.Sweep.isSeparated_system_of_lt_norm`: the system of a sweep
  of a clear system of tails is separated if the points of the static set at the heights at
  which the cores move are farther from the core than half the width of the shortened band.
* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_isSeparated_system`: the systems of a
  generic sweep of a clear system of tails are separated away from the times of the events.
* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_isSeparated_system_staticCurve`: the
  same for the events with the static curves of the system of tails.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The system of a sweep is separated if the tube of its cable misses the static set.** Let
the system of tails be clear. The system of a sweep with the squeeze factor `μ₀` at the time
`s` is separated if every point of the static set of the tail at a height `z` at which the
cores move is farther from the point of the core of the time `s` at this height than half the
width of the band times the length of the row shortened by `μ₀`. -/
theorem isSeparated_system_of_lt_norm (hτ : τ.IsClear) {μ₀ : ℝ} (h0 : 0 < μ₀)
    (h1 : μ₀ ≤ S.bound) (s : ℝ)
    (hfar : ∀ x ∈ τ.staticSet c S.z₁, x.2.2 ∈ Icc S.b S.z₀ →
      (τ c).halfWidth * (μ₀ * rowLength S.w x.2.2) < ‖(x.1, x.2.1) - S.A (s, x.2.2)‖) :
    (S.system μ₀ s).IsSeparated := by
  rw [S.system_eq h0 h1]
  refine hτ.update_rule_of_tube S.isRuled _ _ S.z₁_lt _ S.a_pos _ _ _ (m' := S.b) (z₀ := S.z₀)
    (ρ := fun z => μ₀ * rowLength S.w z) (fun z _ hn => ?_) (fun z _ hin => ?_)
    fun z _ hin v hv hmem => ?_
  · refine ⟨S.eq_of_notMem (s, z) fun h => hn ⟨h.1.le, h.2.le⟩,
      squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z, abs_le.2 ⟨?_, ?_⟩, rfl⟩
    · linarith [squeezeProfile_pos (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) h0
        (h1.trans S.bound_le) z]
    · exact squeezeProfile_le_one (h1.trans S.bound_le) z
  · rw [S.rows_of_mem μ₀ (p := (s, z)) hin, sqrt_smul_sq_add_sq, abs_of_pos h0]
    rfl
  · have key := hfar _ hmem hin
    simp only [atHeight_fst, atHeight_snd_fst, atHeight_snd_snd, Prod.mk.eta,
      add_sub_cancel_left] at key
    exact absurd ((norm_le_sqrt_sq_add_sq v).trans hv) (not_le.2 key)

variable {ι : Type*} {ρ : ι → ℝ → ℝ × ℝ × ℝ} {e : ι → ℝ}

/-- **The systems of a generic sweep are separated away from the times of its events.** Let
the system of tails be clear and let the sweep be generic with respect to a finite family of
smooth curves that cover the static set of the tail. Then there is a constant `cO` such that,
for all small squeeze factors `μ₀`, the system of the sweep is separated at every time at
distance at least `cO * μ₀` from the times of all the events. -/
theorem exists_forall_isSeparated_system [Finite ι] (hτ : τ.IsClear)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hsub : τ.staticSet c S.z₁ ⊆ ⋃ i, ρ i '' Icc 0 (e i))
    (hgen : S.IsGeneric ρ e) :
    ∃ cO > 0, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ,
      (∀ i p, S.IsEvent ρ e i p → cO * μ₀ ≤ |s - p.1|) → (S.system μ₀ s).IsSeparated := by
  obtain ⟨lam, hlam, hgap⟩ := hgen.exists_pos_mul_min_le_norm_gap_of_time hρ
  -- a bound of the lengths of the rows at the heights at which the cores move
  have hlc : Continuous (rowLength S.w) :=
    (((continuous_fst.comp S.isRuled.contDiff_row.continuous).pow 2).add
      ((continuous_snd.comp S.isRuled.contDiff_row.continuous).pow 2)).sqrt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := S.b) (b := S.z₀)).exists_bound_of_continuousOn
    hlc.continuousOn
  have hw := (τ c).halfWidth_pos
  have hM0 : 0 < |M| + 1 := by positivity
  have hcO : 0 < ((τ c).halfWidth * (|M| + 1) + 1) / lam := by positivity
  refine ⟨((τ c).halfWidth * (|M| + 1) + 1) / lam, hcO,
    min (1 / (((τ c).halfWidth * (|M| + 1) + 1) / lam)) S.bound,
    lt_min (div_pos one_pos hcO) S.bound_pos, fun μ₀ hμ s hs => ?_⟩
  have h0 : 0 < μ₀ := hμ.1
  have hd : ((τ c).halfWidth * (|M| + 1) + 1) / lam * μ₀ ≤ 1 := by
    have := hμ.2.trans (min_le_left _ _)
    rwa [le_div_iff₀ hcO, mul_comm] at this
  refine S.isSeparated_system_of_lt_norm hτ h0 (hμ.2.trans (min_le_right _ _)) s
    fun x hx hxz => ?_
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hsub hx)
  have key := hgap i (s, t) ht hxz _ fun q hq => hs i q hq
  have e1 : lam * (((τ c).halfWidth * (|M| + 1) + 1) / lam * μ₀) =
      ((τ c).halfWidth * (|M| + 1) + 1) * μ₀ := by field_simp
  rw [min_eq_left hd, e1] at key
  have hrow : rowLength S.w (ρ i t).2.2 ≤ |M| + 1 := by
    have := hM _ hxz
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (rowLength S.w (ρ i t).2.2), le_abs_self M]
  calc (τ c).halfWidth * (μ₀ * rowLength S.w (ρ i t).2.2)
      ≤ (τ c).halfWidth * (μ₀ * (|M| + 1)) := by gcongr
    _ < ((τ c).halfWidth * (|M| + 1) + 1) * μ₀ := by nlinarith
    _ ≤ ‖((ρ i t).1, (ρ i t).2.1) - S.A (s, (ρ i t).2.2)‖ := key

/-- **The systems of a sweep that is generic with respect to the static curves are separated
away from the times of its events.** Let the system of tails be clear and let the sweep be
generic with respect to the static curves of the tail: the ribbons of the diagram, the
continuations of the legs of the other coupons and the upper parts of the continuations of the
legs of the coupon. Then there is a constant `cO` such that, for all small squeeze factors
`μ₀`, the system of the sweep is separated at every time at distance at least `cO * μ₀` from
the times of all the events. -/
theorem exists_forall_isSeparated_system_staticCurve (hτ : τ.IsClear)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁)) :
    ∃ cO > 0, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ,
      (∀ i p, S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i p → cO * μ₀ ≤ |s - p.1|) →
        (S.system μ₀ s).IsSeparated :=
  S.exists_forall_isSeparated_system hτ τ.contDiff_staticCurve
    (τ.staticSet_eq_iUnion (by linarith [S.a_pos, S.a_lt, S.b_lt, S.z₀_lt])
      (by linarith [S.z₁_lt, S.isRuled.lt_zero])).subset hgen

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
