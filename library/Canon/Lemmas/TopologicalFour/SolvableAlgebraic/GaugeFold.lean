/-
Folding the corner of a region cut out by a homogeneous gauge.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The fold of a region times a half-line

Let a space `N` carry a non-negative continuous gauge `γ` and an action of the positive reals
that multiplies it.  The region `Y = {γ ≤ 1}` times `[0, ∞)` has a corner along the rim times
`{0}`.  The map `(t, x) ↦ (t (1 - γ x), (1 + t) • x)` straightens it: it is a homeomorphism
onto `[0, ∞) × N` that takes `0 × Y` to itself and the side over the rim to the rest of
`0 × N`.  For the norm of `ℂ` it folds `D² × [0, ∞)` onto `[0, ∞) × ℂ`.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.GaugeScale`: a gauge with its scaling action.
* `TopologicalFour.SolvableAlgebraic.GaugeScale.fold`: the homeomorphism.
* `TopologicalFour.SolvableAlgebraic.GaugeScale.fold_zero`,
  `TopologicalFour.SolvableAlgebraic.GaugeScale.fold_fst_eq_zero_iff`: its values on the boundary.
-/

open Set Function Topology
open scoped NNReal

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- A continuous non-negative gauge with an action of the positive reals multiplying it. -/
structure GaugeScale (N : Type*) [TopologicalSpace N] where
  /-- The gauge. -/
  gauge : C(N, ℝ)
  /-- The action of the positive reals; its values at the others do not matter. -/
  scale : ℝ → N → N
  /-- The gauge is non-negative. -/
  gauge_nonneg : ∀ x, 0 ≤ gauge x
  /-- The action is jointly continuous. -/
  continuousOn_scale : ContinuousOn (fun p : ℝ × N => scale p.1 p.2) (Ioi 0 ×ˢ univ)
  /-- The unit acts trivially. -/
  scale_one : ∀ x, scale 1 x = x
  /-- It is an action. -/
  scale_scale : ∀ r s : ℝ, 0 < r → 0 < s → ∀ x, scale r (scale s x) = scale (r * s) x
  /-- The gauge is multiplied. -/
  gauge_scale : ∀ r : ℝ, 0 < r → ∀ x, gauge (scale r x) = r * gauge x

namespace GaugeScale

variable {N : Type*} [TopologicalSpace N] (Γ : GaugeScale N)

/-- The region of gauge at most one. -/
def region : Set N := {x | Γ.gauge x ≤ 1}

/-- The region of gauge less than one. -/
def core : Set N := {x | Γ.gauge x < 1}

/-- The region is closed. -/
theorem isClosed_region : IsClosed Γ.region := isClosed_le Γ.gauge.continuous continuous_const

/-- The core is open. -/
theorem isOpen_core : IsOpen Γ.core := isOpen_lt Γ.gauge.continuous continuous_const

/-- The core lies in the region. -/
theorem core_subset_region : Γ.core ⊆ Γ.region := fun _ h => le_of_lt (show Γ.gauge _ < 1 from h)

/-- Scaling by a positive continuous factor is continuous. -/
theorem continuous_scale_comp {X : Type*} [TopologicalSpace X] {r : X → ℝ} {f : X → N}
    (hr : Continuous r) (hf : Continuous f) (h0 : ∀ x, 0 < r x) :
    Continuous fun x => Γ.scale (r x) (f x) :=
  Γ.continuousOn_scale.comp_continuous (hr.prodMk hf) fun x => ⟨h0 x, trivial⟩

/-- The parameter `t` with `t (1 + t - c) = s (1 + t)`: the larger root of
`t² - (c + s - 1) t - s`. -/
def unfoldTime (s c : ℝ) : ℝ := (c + s - 1 + √((c + s - 1) ^ 2 + 4 * s)) / 2

/-- The parameter is non-negative and at least `c + s - 1`. -/
theorem unfoldTime_bounds {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    0 ≤ unfoldTime s c ∧ c + s - 1 ≤ unfoldTime s c := by
  have h : |c + s - 1| ≤ √((c + s - 1) ^ 2 + 4 * s) :=
    Real.abs_le_sqrt (by linarith)
  constructor <;> unfold unfoldTime <;>
    nlinarith [neg_abs_le (c + s - 1), le_abs_self (c + s - 1)]

/-- The parameter solves its equation. -/
theorem unfoldTime_eq {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    unfoldTime s c * (1 + unfoldTime s c - c) = s * (1 + unfoldTime s c) := by
  have h := Real.sq_sqrt (show 0 ≤ (c + s - 1) ^ 2 + 4 * s by positivity)
  unfold unfoldTime
  nlinarith

/-- The parameter of a folded point is its height. -/
theorem unfoldTime_fold {t c : ℝ} (ht : 0 ≤ t) (hc : c ≤ 1) :
    unfoldTime (t * (1 - c)) ((1 + t) * c) = t := by
  unfold unfoldTime
  rw [show ((1 + t) * c + t * (1 - c) - 1) ^ 2 + 4 * (t * (1 - c)) = (t + 1 - c) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- The gauge of an unfolded point is at most one. -/
theorem scale_unfold_mem_region (q : ℝ≥0 × N) :
    Γ.scale (1 + unfoldTime q.1 (Γ.gauge q.2))⁻¹ q.2 ∈ Γ.region := by
  obtain ⟨h0, h1⟩ := unfoldTime_bounds q.1.coe_nonneg (Γ.gauge q.2)
  have hpos : 0 < 1 + unfoldTime q.1 (Γ.gauge q.2) := by linarith
  show Γ.gauge _ ≤ 1
  rw [Γ.gauge_scale _ (inv_pos.2 hpos), inv_mul_le_one₀ hpos]
  have he := unfoldTime_eq q.1.coe_nonneg (Γ.gauge q.2)
  by_contra h
  nlinarith [mul_nonneg q.1.coe_nonneg hpos.le, show 0 ≤ (q.1 : ℝ) from q.1.coe_nonneg]

/-- **The fold**: `(t, x) ↦ (t (1 - γ x), (1 + t) • x)`, from `[0, ∞) × Y` onto `[0, ∞) × N`. -/
def fold : ℝ≥0 × Γ.region ≃ₜ ℝ≥0 × N where
  toFun p := (⟨p.1 * (1 - Γ.gauge p.2), mul_nonneg p.1.coe_nonneg (sub_nonneg.2 p.2.2)⟩,
    Γ.scale (1 + p.1) p.2)
  invFun q := (⟨unfoldTime q.1 (Γ.gauge q.2), (unfoldTime_bounds q.1.coe_nonneg _).1⟩,
    ⟨Γ.scale (1 + unfoldTime q.1 (Γ.gauge q.2))⁻¹ q.2, Γ.scale_unfold_mem_region q⟩)
  left_inv p := by
    obtain ⟨t, x, hx⟩ := p
    have hpos : (0 : ℝ) < 1 + t := by linarith [t.coe_nonneg]
    have e : unfoldTime ((t : ℝ) * (1 - Γ.gauge x)) (Γ.gauge (Γ.scale (1 + t) x)) = t := by
      rw [Γ.gauge_scale _ hpos]
      exact unfoldTime_fold t.coe_nonneg hx
    refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
    show Γ.scale (1 + unfoldTime ((t : ℝ) * (1 - Γ.gauge x)) _)⁻¹ (Γ.scale (1 + (t : ℝ)) x) = x
    rw [e, Γ.scale_scale _ _ (inv_pos.2 hpos) hpos, inv_mul_cancel₀ hpos.ne',
      Γ.scale_one]
  right_inv q := by
    obtain ⟨s, z⟩ := q
    obtain ⟨h0, -⟩ := unfoldTime_bounds s.coe_nonneg (Γ.gauge z)
    have hpos : 0 < 1 + unfoldTime s (Γ.gauge z) := by linarith
    refine Prod.ext (Subtype.ext ?_) ?_
    · show unfoldTime _ _ * (1 - Γ.gauge (Γ.scale _ z)) = (s : ℝ)
      have he := unfoldTime_eq s.coe_nonneg (Γ.gauge z)
      rw [Γ.gauge_scale _ (inv_pos.2 hpos)]
      field_simp
      linarith
    · show Γ.scale (1 + unfoldTime _ _) (Γ.scale _ z) = z
      rw [Γ.scale_scale _ _ hpos (inv_pos.2 hpos), mul_inv_cancel₀ hpos.ne', Γ.scale_one]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Γ.continuous_scale_comp (by fun_prop) (by fun_prop)
      fun p => by have := p.1.coe_nonneg; linarith)
    exact ((NNReal.continuous_coe.comp continuous_fst).mul (continuous_const.sub
      (Γ.gauge.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun q : ℝ≥0 × N => unfoldTime q.1 (Γ.gauge q.2) := by
      have := Γ.gauge.continuous
      unfold unfoldTime
      fun_prop
    have hpos : ∀ q : ℝ≥0 × N, 0 < 1 + unfoldTime q.1 (Γ.gauge q.2) := fun q => by
      have := (unfoldTime_bounds q.1.coe_nonneg (Γ.gauge q.2)).1
      linarith
    exact (hc.subtype_mk _).prodMk ((Γ.continuous_scale_comp
      ((continuous_const.add hc).inv₀ fun q => (hpos q).ne') continuous_snd
      fun q => inv_pos.2 (hpos q)).subtype_mk _)

/-- The fold does not move the bottom. -/
@[simp] theorem fold_zero (x : Γ.region) : Γ.fold (0, x) = (0, (x : N)) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (0 : ℝ) * _ = 0
    rw [zero_mul]
  · show Γ.scale (1 + 0) x = x
    rw [add_zero, Γ.scale_one]

/-- The fold takes the bottom and the side over the rim, and nothing else, to the bottom. -/
theorem fold_fst_eq_zero_iff (p : ℝ≥0 × Γ.region) :
    (Γ.fold p).1 = 0 ↔ p.1 = 0 ∨ Γ.gauge p.2 = 1 := by
  rw [← NNReal.coe_eq_zero]
  show (p.1 : ℝ) * (1 - Γ.gauge p.2) = 0 ↔ _
  rw [mul_eq_zero, NNReal.coe_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

end GaugeScale

end TopologicalFour.SolvableAlgebraic
