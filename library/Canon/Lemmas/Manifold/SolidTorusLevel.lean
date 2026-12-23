/-
A level function for an embedded solid torus.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A level function for an embedded solid torus

An embedding of the circle times the plane carries the function `‖w‖ ^ 2 - 1` near the unit discs,
changed to a constant outside, to a smooth function on the whole manifold.  It is negative on the
open solid torus and positive outside the closed one, and the boundary torus is regular.

## Main results

* `Manifold.exists_solidTorusLevel`
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M] [T2Space M]

/-- The boundary of an embedded solid torus is the regular zero set of a smooth function which is
negative exactly on the open solid torus. -/
theorem exists_solidTorusLevel {f : Circle × ℂ → M} (hf : IsOpenEmbedding f)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ f) :
    ∃ H : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ H ∧ (∀ y, H y = 0 → mfderiv I 𝓘(ℝ, ℝ) H y ≠ 0) ∧
      (∀ y, H y = 0 ↔ ∃ p, ‖p.2‖ = 1 ∧ f p = y) ∧ ∀ y, H y < 0 ↔ ∃ p, ‖p.2‖ < 1 ∧ f p = y := by
  let χ : ContDiffBump (0 : ℂ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let h : ℂ → ℝ := fun w => 1 + χ w * (‖w‖ ^ 2 - 2)
  have hin : ∀ w, ‖w‖ ≤ 3 / 2 → h w = ‖w‖ ^ 2 - 1 := fun w hw => by
    have : χ w = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
    simp only [h, this]
    ring
  have hpos : ∀ w, 3 / 2 ≤ ‖w‖ → 0 < h w := fun w hw => by
    have := mul_nonneg (χ.nonneg (x := w)) (show 0 ≤ ‖w‖ ^ 2 - 2 by nlinarith)
    exact add_pos_of_pos_of_nonneg one_pos this
  have hout : ∀ w, 2 ≤ ‖w‖ → h w = 1 := fun w hw => by
    have : χ w = 0 := χ.zero_of_le_dist (by simpa using hw)
    simp [h, this]
  have hzero : ∀ w, h w = 0 ↔ ‖w‖ = 1 := fun w => by
    rcases le_or_gt ‖w‖ (3 / 2) with hw | hw
    · rw [hin w hw, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
    · exact iff_of_false (hpos w hw.le).ne' (by linarith)
  have hneg : ∀ w, h w < 0 ↔ ‖w‖ < 1 := fun w => by
    rcases le_or_gt ‖w‖ (3 / 2) with hw | hw
    · rw [hin w hw, sub_neg, sq_lt_one_iff₀ (norm_nonneg w)]
    · exact iff_of_false (hpos w hw.le).not_gt (by linarith)
  have hs : ContDiff ℝ ∞ h :=
    contDiff_const.add (χ.contDiff.mul ((contDiff_norm_sq ℝ).sub contDiff_const))
  let H : M → ℝ := extend f (fun p => h p.2) 1
  have hH : ∀ p, H (f p) = h p.2 := hf.injective.extend_apply _ _
  have hH' : ∀ y ∉ range f, H y = 1 := fun y hy => extend_apply' _ _ _ hy
  have hlevel : ∀ {P : ℝ → Prop} {Q : ℂ → Prop}, ¬P 1 → (∀ w, P (h w) ↔ Q w) →
      ∀ y, P (H y) ↔ ∃ p, Q p.2 ∧ f p = y := by
    intro P Q h1 hPQ y
    by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      rw [hH, hPQ]
      exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, e⟩ => hf.injective e ▸ hq⟩
    · rw [hH' y hy]
      exact iff_of_false h1 fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
  have hz := hlevel (P := fun r => r = 0) one_ne_zero hzero
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ H := by
    intro y
    by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨Φ, hp, hΦ⟩ := hl p
      have hy : f p ∈ Φ.target := hΦ hp ▸ Φ.map_source hp
      refine (((hs.contMDiff.comp contMDiff_snd).contMDiffAt.comp (f p)
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)))).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds hy] with z hz
      exact (congrArg H ((hΦ (Φ.map_target hz)).trans (Φ.right_inv hz))).symm.trans (hH _)
    · have hK : IsClosed (f '' {p | ‖p.2‖ ≤ 2}) := by
        rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 2} = univ ×ˢ closedBall 0 2 by ext; simp]
        exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases hzr : z ∈ range f
      · obtain ⟨q, rfl⟩ := hzr
        exact (hH q).trans (hout _ (not_le.1 fun h => hz ⟨q, h, rfl⟩).le)
      · exact hH' z hzr
  refine ⟨H, hsmooth, fun y hy h0 => ?_, hz, hlevel (P := fun r => r < 0) (by norm_num) hneg⟩
  -- the function grows along the ray through a point of the boundary
  obtain ⟨p, hp, rfl⟩ := (hz y).1 hy
  let c : ℝ → Circle × ℂ := fun s => (p.1, s • p.2)
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c :=
    contMDiff_const.prodMk (contDiff_id.smul contDiff_const).contMDiff
  have hfc : f p = f (c 1) := by simp [c]
  rw [hfc] at h0
  have hd := ((hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt (x := f (c 1))).comp 1
    ((hl.contMDiff.comp hc).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h0, ContinuousLinearMap.zero_comp] at hd
  have hray : (fun s : ℝ => s ^ 2 - 1) =ᶠ[𝓝 1] fun s => H (f (c s)) := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3 / 2 by norm_num)]
      with s hs
    have : ‖s • p.2‖ = s := by rw [norm_smul, hp, mul_one, Real.norm_of_nonneg hs.1]
    rw [hH, hin _ (this.trans_le hs.2), this]
  have hd' : HasFDerivAt (fun s => H (f (c s))) (0 : ℝ →L[ℝ] ℝ) 1 := hd.hasFDerivAt
  have h2 := (hd'.hasDerivAt.congr_of_eventuallyEq hray).unique
    (((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1)
  norm_num at h2

end Manifold
