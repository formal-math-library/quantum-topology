/-
Maps of a punctured disc which are affine near each of its points.
-/
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maps affine near each point of a punctured disc

A map of the plane which near each point of a punctured disc agrees with an affine map is affine
there, and on the whole disc if it is continuous at the centre: the punctured disc is connected
and an affine map is determined by its germ.

## Main definitions

* `Surface.diagMap a b`: the map `x + i y ↦ a x + i b y` of the plane.

## Main results

* `Surface.isPreconnected_ball_sdiff_zero`: a punctured disc is preconnected.
* `Surface.exists_forall_eq_of_locally_affine`: the globalisation.
-/

open Complex Filter Set Metric
open scoped Topology

noncomputable section

namespace Surface

/-- The map `x + i y ↦ a x + i b y` of the plane. -/
def diagMap (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  (a • reCLM).smulRight (1 : ℂ) + (b • imCLM).smulRight Complex.I

theorem re_diagMap (a b : ℝ) (z : ℂ) : (diagMap a b z).re = a * z.re := by
  simp [diagMap]

theorem im_diagMap (a b : ℝ) (z : ℂ) : (diagMap a b z).im = b * z.im := by
  simp [diagMap]

/-- Two of these maps compose to a third. -/
theorem diagMap_diagMap (a b a' b' : ℝ) (z : ℂ) :
    diagMap a b (diagMap a' b' z) = diagMap (a * a') (b * b') z :=
  Complex.ext (by simp only [re_diagMap]; ring) (by simp only [im_diagMap]; ring)

/-- A real multiple of the identity is one of these maps. -/
theorem diagMap_self (a : ℝ) (z : ℂ) : diagMap a a z = (a : ℂ) * z :=
  Complex.ext (by simp [re_diagMap]) (by simp [im_diagMap])

/-- The map `x + i y ↦ a x + i b y` with inverse `x + i y ↦ x / a + i y / b`. -/
def diagHomeomorph (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := diagMap a b
  invFun := diagMap a⁻¹ b⁻¹
  left_inv z := by
    rw [diagMap_diagMap, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, diagMap_self, ofReal_one, one_mul]
  right_inv z := by
    rw [diagMap_diagMap, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, diagMap_self, ofReal_one, one_mul]
  continuous_toFun := (diagMap a b).continuous
  continuous_invFun := (diagMap a⁻¹ b⁻¹).continuous

/-- A punctured disc of the plane is preconnected. -/
theorem isPreconnected_ball_sdiff_zero (r : ℝ) :
    IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0 : ℂ) 1) := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      have hz0' : z ≠ 0 := hz0
      exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨norm_pos_iff.2 hz0', mem_ball_zero_iff.1 hz⟩,
        mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0')])⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.2 hz0') z⟩
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      refine ⟨?_, smul_ne_zero ht.1.ne' (norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero))⟩
      rw [mem_ball_zero_iff, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
  rw [h]
  refine (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ 0 1)).image _ (by fun_prop)
  rw [rank_real_complex]
  norm_num

/-- An affine map is determined by its germ at a point. -/
theorem eq_of_eventually_affine {L L' : ℂ →L[ℝ] ℂ} {b b' z : ℂ}
    (h : ∀ᶠ v in 𝓝 z, L v + b = L' v + b') : L = L' ∧ b = b' := by
  have hL : L = L' := by
    refine (L.hasFDerivAt (x := z) |>.add_const b).unique ?_
    exact (L'.hasFDerivAt (x := z) |>.add_const b').congr_of_eventuallyEq h
  refine ⟨hL, ?_⟩
  have h' := h.self_of_nhds
  rw [hL] at h'
  exact add_left_cancel h'

/-- A map which is continuous at the centre of a disc and agrees with an affine map near every
other point of it, with linear part in a given set, is affine on the disc. -/
theorem exists_forall_eq_of_locally_affine {k : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hk : ContinuousAt k 0) (s : Set (ℂ →L[ℝ] ℂ))
    (h : ∀ z ∈ ball (0 : ℂ) r \ {0}, ∃ L ∈ s, ∃ b, ∀ᶠ v in 𝓝 z, k v = L v + b) :
    ∃ L ∈ s, ∀ v ∈ ball (0 : ℂ) r, k v = L v + k 0 := by
  have hne : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, by simp [hr.ne']⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨L, hL, b, hb⟩ := h _ hne
  -- the affine map at one point is the one at every point
  have hall : ∀ z ∈ ball (0 : ℂ) r \ {0}, ∀ᶠ v in 𝓝 z, k v = L v + b := by
    intro z hz
    refine ((isPreconnected_ball_sdiff_zero r).induction₂
      (fun u w => ∀ (M : ℂ →L[ℝ] ℂ) (c : ℂ),
        (∀ᶠ v in 𝓝 u, k v = M v + c) ↔ ∀ᶠ v in 𝓝 w, k v = M v + c)
      (fun u hu => ?_) (fun u v w _ _ _ h₁ h₂ M c => (h₁ M c).trans (h₂ M c))
      (fun u v _ _ h₁ M c => (h₁ M c).symm) hne hz L b).1 hb
    obtain ⟨M₀, -, c₀, h₀⟩ := h u hu
    refine mem_nhdsWithin_of_mem_nhds (h₀.eventually_nhds.mono fun w hw M c => ?_)
    constructor <;> intro hM
    · obtain ⟨rfl, rfl⟩ := eq_of_eventually_affine
        ((h₀.and hM).mono fun v hv => hv.1.symm.trans hv.2)
      exact hw
    · obtain ⟨rfl, rfl⟩ := eq_of_eventually_affine
        ((hw.and hM).mono fun v hv => hv.1.symm.trans hv.2)
      exact h₀
  -- the constant is the value at the centre
  have h0 : k 0 = L 0 + b := by
    have : NeBot (𝓝[≠] (0 : ℂ)) := inferInstance
    refine tendsto_nhds_unique (hk.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    refine Tendsto.congr' ?_ (((L.continuous.tendsto 0).add_const b).mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with v hv hv0
    exact (hall v ⟨hv, hv0⟩).self_of_nhds.symm
  rw [map_zero, zero_add] at h0
  refine ⟨L, hL, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [map_zero, zero_add]
  · rw [h0]
    exact (hall v ⟨hv, hv0⟩).self_of_nhds

end Surface

end
