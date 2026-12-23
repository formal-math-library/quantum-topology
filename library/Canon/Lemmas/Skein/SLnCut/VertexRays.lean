import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Directions at a vertex modulo a framing

The velocities at a vertex with the framing `F` are in general position when each is independent
of `F` and, modulo `F`, no two lie on one ray.  This is an open condition.  Curves leaving a point
with velocities on different rays stay apart, also when one of them is displaced by an amount
proportional to the time.

## Main definitions

* `Skein.SLnCut.IsVertexConfig Y F v`: general position of the velocities `v y` for `y ∈ Y`.

## Main results

* `Skein.SLnCut.isOpen_setOf_isVertexConfig`: general position is open.
* `Skein.SLnCut.eventually_displaced_rays_disjoint`: curves on different rays stay apart.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type*}

/-- For each `y ∈ Y` the vectors `v y` and `F` are independent, and for two of them no
combination `θ • v z - (1 - θ) • v y`, `θ ∈ [0, 1]`, is a multiple of `F`. -/
def IsVertexConfig (Y : Set κ) (F : X) (v : κ → X) : Prop :=
  ∀ y ∈ Y, LinearIndependent ℝ ![v y, F] ∧ ∀ z ∈ Y, z ≠ y → ∀ θ ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![θ • v z - (1 - θ) • v y, F]

variable {Y : Set κ} {F : X} {v w : κ → X}

/-- In general position no velocity is a positive multiple of another plus a multiple of `F`. -/
theorem IsVertexConfig.ne_smul_add (h : IsVertexConfig Y F v) {y z : κ} (hy : y ∈ Y) (hz : z ∈ Y)
    (hzy : z ≠ y) {a r : ℝ} (ha : 0 < a) : v z ≠ a • v y + r • F := fun heq => by
  refine one_ne_zero (LinearIndependent.pair_iff.1 ((h y hy).2 z hz hzy (1 / (1 + a))
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩) 1 (-(r / (1 + a))) ?_).1
  rw [heq, show 1 - 1 / (1 + a) = a / (1 + a) by field_simp; ring]
  module

/-- General position only depends on the velocities at `Y`. -/
theorem IsVertexConfig.congr (h : IsVertexConfig Y F v) (hvw : ∀ y ∈ Y, v y = w y) :
    IsVertexConfig Y F w := fun y hy => by
  refine ⟨hvw y hy ▸ (h y hy).1, fun z hz hzy θ hθ => ?_⟩
  rw [← hvw y hy, ← hvw z hz]
  exact (h y hy).2 z hz hzy θ hθ

/-- A positive common factor keeps general position. -/
theorem IsVertexConfig.smul (h : IsVertexConfig Y F v) {a : ℝ} (ha : a ≠ 0) :
    IsVertexConfig Y F fun y => a • v y := by
  have key : ∀ u : X, LinearIndependent ℝ ![u, F] → LinearIndependent ℝ ![a • u, F] := fun u hu =>
    LinearIndependent.pair_iff.2 fun s t hst => by
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hu (s * a) t (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right ha, h2⟩
  refine fun y hy => ⟨key _ (h y hy).1, fun z hz hzy θ hθ => ?_⟩
  have := key _ ((h y hy).2 z hz hzy θ hθ)
  rwa [smul_sub, smul_comm a θ, smul_comm a (1 - θ)] at this

/-- Velocities in general position are nonzero. -/
theorem IsVertexConfig.ne_zero (h : IsVertexConfig Y F v) {y : κ} (hy : y ∈ Y) : v y ≠ 0 :=
  (h y hy).1.ne_zero 0

/-- **General position is open.** -/
theorem isOpen_setOf_isVertexConfig [Finite κ] :
    IsOpen {p : X × (κ → X) | IsVertexConfig Y p.1 p.2} := by
  refine isOpen_iff_eventually.2 fun p hp => ?_
  have hI : IsOpen {f : Fin 2 → X | LinearIndependent ℝ f} :=
    isOpen_setOfPred_linearIndependent
  simp only [mem_ofPred_eq, IsVertexConfig] at hp ⊢
  refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => .and ?_ ?_
  · have hc : Continuous fun q : X × (κ → X) => ![q.2 y, q.1] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      exacts [(continuous_apply y).comp continuous_snd, continuous_fst]
    exact hc.continuousAt.eventually (hI.mem_nhds (hp y hy).1)
  refine eventually_all.2 fun z => eventually_imp_distrib_left.2 fun hz =>
    eventually_imp_distrib_left.2 fun hzy => ?_
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
  have hc : Continuous fun q : (X × (κ → X)) × ℝ =>
      ![q.2 • q.1.2 z - (1 - q.2) • q.1.2 y, q.1.1] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_snd.smul ((continuous_apply z).comp (continuous_snd.comp
        continuous_fst))).sub ((continuous_const.sub continuous_snd).smul
        ((continuous_apply y).comp (continuous_snd.comp continuous_fst)))
    · exact continuous_fst.comp continuous_fst
  filter_upwards [hc.continuousAt.eventually (hI.mem_nhds ((hp y hy).2 z hz hzy θ hθ))] with q hq
  exact hq

/-- Two curves on one side of the time `b`, the first displaced by a multiple of `(t - b) • D`
with a bounded factor, meet near `(b, b)` only at this pair of times, if all the velocities so
obtained are on rays different from that of the second. -/
theorem eventually_displaced_rays_disjoint {f g : ℝ → X} {v w D : X} {b R : ℝ} {s : Set ℝ}
    (hs : s ⊆ Ici b ∨ s ⊆ Iic b) (hf : HasDerivWithinAt f v s b)
    (hg : HasDerivWithinAt g w s b) (hfg : f b = g b) (hR : 0 ≤ R)
    (hrays : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-R) R, θ • (v + r • D) - (1 - θ) • w ≠ 0) :
    ∀ᶠ z in (𝓝[s] b) ×ˢ (𝓝[s] b), ∀ r ∈ Icc (-R) R,
      f z.1 + (r * (z.1 - b)) • D = g z.2 → z.1 = b ∧ z.2 = b := by
  -- a lower bound on the combinations of the velocities
  obtain ⟨⟨θ, r₀⟩, hmem, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, by simpa using hR, hR⟩ :
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R).Nonempty)
    (f := fun z : ℝ × ℝ => ‖z.1 • (v + z.2 • D) - (1 - z.1) • w‖) (by fun_prop)
  set m := ‖θ • (v + r₀ • D) - (1 - θ) • w‖
  have hm0 : 0 < m := norm_pos_iff.2 (hrays θ hmem.1 r₀ hmem.2)
  have hbound : ∀ r ∈ Icc (-R) R, ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' →
      m * (a + a') ≤ ‖a • (v + r • D) - a' • w‖ := by
    intro r hr a a' ha ha'
    rcases eq_or_lt_of_le (add_nonneg ha ha') with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    have h1 : a' / (a + a') = 1 - a / (a + a') := by field_simp; ring
    have h2 : m ≤ ‖(a / (a + a')) • (v + r • D) - (1 - a / (a + a')) • w‖ :=
      hmin (show (a / (a + a'), r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R from
        ⟨⟨div_nonneg ha h.le, (div_le_one h).2 (le_add_of_nonneg_right ha')⟩, hr⟩)
    rw [← h1, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_eq_div, le_div_iff₀ h] at h2
    exact h2
  have hdf := hasDerivWithinAt_iff_isLittleO.1 hf
  have hdg := hasDerivWithinAt_iff_isLittleO.1 hg
  filter_upwards [((hdf.def (half_pos hm0)).and self_mem_nhdsWithin).prod_mk
    ((hdg.def (half_pos hm0)).and self_mem_nhdsWithin)] with z hz r hr hfz
  obtain ⟨⟨hz1, hs1⟩, hz2, hs2⟩ := hz
  rw [Real.norm_eq_abs] at hz1 hz2
  have hkey : ‖(z.1 - b) • (v + r • D) - (z.2 - b) • w‖ ≤
      m / 2 * (|z.1 - b| + |z.2 - b|) := by
    have h : (z.1 - b) • (v + r • D) - (z.2 - b) • w =
        (g z.2 - g b - (z.2 - b) • w) - (f z.1 - f b - (z.1 - b) • v) := by
      rw [← hfz, hfg]; module
    rw [h, mul_add, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add hz2 hz1)
  have hlow : m * (|z.1 - b| + |z.2 - b|) ≤ ‖(z.1 - b) • (v + r • D) - (z.2 - b) • w‖ := by
    rcases hs with h | h
    · have h1 : 0 ≤ z.1 - b := sub_nonneg.2 (h hs1)
      have h2 : 0 ≤ z.2 - b := sub_nonneg.2 (h hs2)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      exact hbound r hr _ _ h1 h2
    · have h1 : z.1 - b ≤ 0 := sub_nonpos.2 (h hs1)
      have h2 : z.2 - b ≤ 0 := sub_nonpos.2 (h hs2)
      rw [abs_of_nonpos h1, abs_of_nonpos h2,
        show (z.1 - b) • (v + r • D) - (z.2 - b) • w =
          -((-(z.1 - b)) • (v + r • D) - (-(z.2 - b)) • w) by module, norm_neg]
      exact hbound r hr _ _ (neg_nonneg.2 h1) (neg_nonneg.2 h2)
  have h0 : |z.1 - b| + |z.2 - b| ≤ 0 := by nlinarith
  constructor
  · exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (z.2 - b)])
      (abs_nonneg _)))
  · exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (z.1 - b)])
      (abs_nonneg _)))

end Skein.SLnCut
