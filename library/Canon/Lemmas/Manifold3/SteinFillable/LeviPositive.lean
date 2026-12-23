/-
Bilinear forms whose Levi form is positive on a complex tangent line.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Positive Levi forms on complex tangent lines

The level of a real function on the complex plane `ℂ²` is strictly pseudoconvex at a point where
the Levi form of the function, the sum of the second derivatives on `v` and `i v`, is positive on
the complex tangent line of the level.

## Main definition

* `Manifold3.SteinFillable.IsLeviPositive φ B`: the Levi form of the bilinear form `B` is positive
  on the complex kernel of the functional `φ`.

## Main results

* `Manifold3.SteinFillable.IsLeviPositive.eventually`: the condition is open in `φ` and `B`.
* `Manifold3.SteinFillable.IsLeviPositive.eventually_add`: a large multiple of the square of `φ`
  makes the Levi form positive on all complex lines.
-/

open scoped Topology ContDiff
open Set Filter Asymptotics

namespace Manifold3.SteinFillable

/-- The bilinear form `B` has a positive sum on `v` and `i v` for every non-zero vector `v` of the
complex line on which the functional `φ` vanishes. -/
def IsLeviPositive (φ : ℂ × ℂ →L[ℝ] ℝ) (B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) : Prop :=
  ∀ v : ℂ × ℂ, v ≠ 0 → φ v = 0 → φ (Complex.I • v) = 0 →
    0 < B v v + B (Complex.I • v) (Complex.I • v)

/-- A real functional is the real part of a complex one. -/
theorem exists_re_eq (φ : ℂ × ℂ →L[ℝ] ℝ) : ∃ L : ℂ × ℂ →L[ℂ] ℂ, ‖L‖ = ‖φ‖ ∧
    (∀ w, (L w).re = φ w) ∧ ∀ w, (L w).im = -φ (Complex.I • w) := by
  refine ⟨StrongDual.extendRCLike (𝕜 := ℂ) φ, StrongDual.norm_extendRCLike φ, fun w => ?_,
    fun w => ?_⟩ <;> simp [StrongDual.extendRCLike_apply]

variable {X : Type*} {l : Filter X}

/-- A condition that is homogeneous in a vector and holds near every unit vector holds for all
vectors. -/
theorem eventually_forall_ne_zero {P : X → ℂ × ℂ → Prop}
    (hP : ∀ x v, ∀ r : ℝ, 0 < r → P x v → P x (r • v))
    (h : ∀ v : ℂ × ℂ, v ≠ 0 → ∀ᶠ q in l ×ˢ 𝓝 v, P q.1 q.2) :
    ∀ᶠ x in l, ∀ v : ℂ × ℂ, v ≠ 0 → P x v := by
  have h1 : {q : X × (ℂ × ℂ) | P q.1 q.2} ∈ l ×ˢ 𝓝ˢ (Metric.sphere (0 : ℂ × ℂ) 1) :=
    (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall fun v hv =>
      h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h1
  filter_upwards [hs] with x hx v hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h2 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    simp [norm_smul, hv]
  have h3 : P x (‖v‖⁻¹ • v) := hst (mk_mem_prod hx (subset_of_mem_nhdsSet ht h2))
  simpa [smul_smul, hv'.ne'] using hP x _ ‖v‖ hv' h3

/-- Positivity on complex tangent lines may be proved near every vector. -/
theorem eventually_isLeviPositive {φ : X → ℂ × ℂ →L[ℝ] ℝ} {B : X → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ}
    (h : ∀ v : ℂ × ℂ, v ≠ 0 → ∀ᶠ q in l ×ˢ 𝓝 v, φ q.1 q.2 = 0 → φ q.1 (Complex.I • q.2) = 0 →
      0 < B q.1 q.2 q.2 + B q.1 (Complex.I • q.2) (Complex.I • q.2)) :
    ∀ᶠ x in l, IsLeviPositive (φ x) (B x) := by
  refine eventually_forall_ne_zero (fun p v r hr hv h1 h2 => ?_) h
  rw [smul_comm] at h2 ⊢
  simp only [map_smul, smul_apply, smul_eq_mul, mul_eq_zero, hr.ne', false_or, ← mul_add]
    at h1 h2 ⊢
  exact mul_pos hr (mul_pos hr (hv h1 h2))

/-- Positivity on a complex tangent line is an open condition. -/
theorem IsLeviPositive.eventually {φ : ℂ × ℂ →L[ℝ] ℝ} {B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ}
    (h : IsLeviPositive φ B) : ∀ᶠ p in 𝓝 (φ, B), IsLeviPositive p.1 p.2 := by
  refine eventually_isLeviPositive fun v hv => ?_
  rw [← nhds_prod_eq]
  have hc1 : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) =>
      q.1.1 q.2 := by fun_prop
  have hc2 : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) =>
      q.1.1 (Complex.I • q.2) := by fun_prop
  have hc3 : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) =>
      q.1.2 q.2 q.2 + q.1.2 (Complex.I • q.2) (Complex.I • q.2) := by fun_prop
  by_cases h1 : φ v = 0
  · by_cases h2 : φ (Complex.I • v) = 0
    · exact (hc3.continuousAt.eventually (lt_mem_nhds (h v hv h1 h2))).mono fun q hq _ _ => hq
    · exact (hc2.continuousAt.eventually_ne h2).mono fun q hq _ h3 => absurd h3 hq
  · exact (hc1.continuousAt.eventually_ne h1).mono fun q hq h3 => absurd h3 hq

/-- A large multiple of the squares of the values of `φ` makes the Levi form positive. -/
theorem IsLeviPositive.eventually_add {φ : ℂ × ℂ →L[ℝ] ℝ} {B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ}
    (h : IsLeviPositive φ B) : ∀ᶠ q : ℝ × _ in atTop ×ˢ 𝓝 (φ, B), ∀ v : ℂ × ℂ, v ≠ 0 →
      0 < q.2.2 v v + q.2.2 (Complex.I • v) (Complex.I • v) +
        q.1 * (q.2.1 v ^ 2 + q.2.1 (Complex.I • v) ^ 2) := by
  refine eventually_forall_ne_zero (fun p v r hr hv => ?_) fun v hv => ?_
  · rw [smul_comm]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h1 : r * (r * p.2.2 v v) + r * (r * p.2.2 (Complex.I • v) (Complex.I • v)) +
        p.1 * ((r * p.2.1 v) ^ 2 + (r * p.2.1 (Complex.I • v)) ^ 2) =
      r ^ 2 * (p.2.2 v v + p.2.2 (Complex.I • v) (Complex.I • v) +
        p.1 * (p.2.1 v ^ 2 + p.2.1 (Complex.I • v) ^ 2)) := by ring
    rw [h1]
    positivity
  · have hL : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) =>
        q.1.2 q.2 q.2 + q.1.2 (Complex.I • q.2) (Complex.I • q.2) := by fun_prop
    have hS : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) =>
        q.1.1 q.2 ^ 2 + q.1.1 (Complex.I • q.2) ^ 2 := by fun_prop
    have hprod : ∀ {p : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)) × (ℂ × ℂ) → Prop},
        (∀ᶠ q in 𝓝 ((φ, B), v), p q) →
          ∀ᶠ q : (ℝ × _) × _ in (atTop ×ˢ 𝓝 (φ, B)) ×ˢ 𝓝 v, p (q.1.2, q.2) := fun hp => by
      rw [nhds_prod_eq] at hp
      exact (tendsto_snd.prodMap tendsto_id).eventually hp
    have hK : ∀ c : ℝ, ∀ᶠ q : (ℝ × _) × _ in (atTop ×ˢ 𝓝 (φ, B)) ×ˢ 𝓝 v, c < q.1.1 :=
      fun c => (tendsto_fst.comp tendsto_fst).eventually (eventually_gt_atTop c)
    obtain ⟨L, hLdef⟩ : ∃ L, L = B v v + B (Complex.I • v) (Complex.I • v) := ⟨_, rfl⟩
    obtain ⟨S, hSdef⟩ : ∃ S, S = φ v ^ 2 + φ (Complex.I • v) ^ 2 := ⟨_, rfl⟩
    rcases lt_or_ge 0 L with hpos | hneg
    · filter_upwards [hprod (hL.continuousAt.eventually (lt_mem_nhds (hLdef ▸ hpos))), hK 0]
        with q h1 h2
      exact add_pos_of_pos_of_nonneg h1 (mul_nonneg h2.le (by positivity))
    · have hS0 : 0 < S := by
        refine lt_of_le_of_ne (hSdef ▸ by positivity) fun h0 => hneg.not_gt (hLdef ▸ h v hv ?_ ?_)
        · nlinarith [sq_nonneg (φ v), sq_nonneg (φ (Complex.I • v))]
        · nlinarith [sq_nonneg (φ v), sq_nonneg (φ (Complex.I • v))]
      filter_upwards [hprod (hL.continuousAt.eventually (lt_mem_nhds (hLdef ▸ sub_one_lt L))),
        hprod (hS.continuousAt.eventually (lt_mem_nhds (hSdef ▸ half_lt_self hS0))), hK 0,
        hK ((1 - L) / (S / 2))] with q h1 h2 h3 h4
      rw [div_lt_iff₀ (half_pos hS0)] at h4
      rw [← hLdef] at h1
      rw [← hSdef] at h2
      have h5 := mul_le_mul_of_nonneg_left h2.le h3.le
      linarith

end Manifold3.SteinFillable
