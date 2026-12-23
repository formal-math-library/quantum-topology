/-
The straightening of a framed curve of space near a height, in coordinates.
-/
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straightening a framed curve of space near a height

A smooth curve of `ℝ × ℝ × ℝ` that crosses a height `l` at a non-zero vertical speed, with a
horizontal vector along it which is not zero there, is made vertical, with a constant horizontal
vector, by a motion of the horizontal planes which is affine in each plane: a translation
followed by a complex multiplication. Cut off near the crossing, this affine motion differs from
the identity by a map which is contracting in each plane, so that it stays injective.

## Main statements

* `RibbonGraphB.exists_affine_straightening`: the affine motion of each plane.
* `RibbonGraphB.exists_horizontal_motion`: the motion cut off near a point.
* `RibbonGraphB.add_smul_injective`, `RibbonGraphB.det_id_add_smul_pos`: adding a contracting map
  to the identity of the plane.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The quarter turn of the plane. -/
private def turn : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Near a height which a curve of the plane over the line crosses with a non-zero vertical
speed there is, in each plane, an affine map `x ↦ x + (a + B (x - γ s))` which moves the curve
to the point of the crossing and a vector field along it to its value there, and which is the
identity at that height. -/
theorem exists_affine_straightening {φ : ℝ → ℝ} {γ N : ℝ → ℝ × ℝ} {s : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hφ : ContDiff ℝ ∞ φ) (hd : deriv φ s ≠ 0)
    (hγ : ContDiffOn ℝ ∞ γ I) (hN : ContDiffOn ℝ ∞ N I) (hNs : N s ≠ 0) :
    ∃ (J : Set ℝ) (a : ℝ → ℝ × ℝ) (B : ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ), IsOpen J ∧ φ s ∈ J ∧
      ContDiffOn ℝ ∞ a J ∧ ContDiffOn ℝ ∞ B J ∧ a (φ s) = 0 ∧ B (φ s) = 0 ∧
      ∀ᶠ y in 𝓝 s, γ y + (a (φ y) + B (φ y) (γ y - γ s)) = γ s ∧ N y + B (φ y) (N y) = N s := by
  have hst := (((hφ.differentiable (by simp)) s).hasDerivAt).hasFDerivAt_equiv hd
  set h := hφ.contDiffAt.toOpenPartialHomeomorph φ hst (n := ∞) (by simp) with hh
  have hsrc : s ∈ h.source := hφ.contDiffAt.mem_toOpenPartialHomeomorph_source hst (n := ∞) (by simp)
  have hhφ : ∀ y, h y = φ y := fun y => by simp [hh]
  -- the parameters at which the construction makes sense
  set I' : Set ℝ := (I ∩ N ⁻¹' {0}ᶜ) ∩ deriv φ ⁻¹' {0}ᶜ with hI'
  have hI'o : IsOpen I' :=
    (hN.continuousOn.isOpen_inter_preimage hI isOpen_compl_singleton).inter
      (isOpen_compl_singleton.preimage (hφ.continuous_deriv (by simp)))
  set J := h.target ∩ h.symm ⁻¹' I' with hJ
  have hJo : IsOpen J := h.isOpen_inter_preimage_symm hI'o
  have hsl : h.symm (φ s) = s := by rw [← hhφ]; exact h.left_inv hsrc
  have hlJ : φ s ∈ J := ⟨hhφ s ▸ h.map_source hsrc, by
    show h.symm (φ s) ∈ I'
    rw [hsl]
    exact ⟨⟨hs, hNs⟩, hd⟩⟩
  have hσ : ContDiffOn ℝ ∞ h.symm J := by
    intro x hx
    refine (h.contDiffAt_symm (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ hx.2.2)) hx.1 ?_ ?_).contDiffWithinAt
    · exact (((hφ.differentiable (by simp)) _).hasDerivAt.hasFDerivAt_equiv _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hhφ)
    · exact hφ.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hhφ)
  have hn : ContDiffOn ℝ ∞ (fun x => N (h.symm x)) J := hN.comp hσ fun x hx => hx.2.1.1
  have hu : ContDiffOn ℝ ∞ (fun x => γ (h.symm x) - γ s) J :=
    (hγ.comp hσ fun x hx => hx.2.1.1).sub contDiffOn_const
  have hpos : ∀ x ∈ J, (N (h.symm x)).1 ^ 2 + (N (h.symm x)).2 ^ 2 ≠ 0 := by
    intro x hx h0
    obtain ⟨h1, h2⟩ :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    exact hx.2.1.2 (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
      (pow_eq_zero_iff two_ne_zero |>.1 h2))
  -- the complex quotient of the vector at the crossing by the vector at a height
  set p : ℝ → ℝ := fun x => ((N s).1 * (N (h.symm x)).1 + (N s).2 * (N (h.symm x)).2) /
    ((N (h.symm x)).1 ^ 2 + (N (h.symm x)).2 ^ 2) with hp
  set q : ℝ → ℝ := fun x => ((N s).2 * (N (h.symm x)).1 - (N s).1 * (N (h.symm x)).2) /
    ((N (h.symm x)).1 ^ 2 + (N (h.symm x)).2 ^ 2) with hq
  set B : ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun x =>
    (p x - 1) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + q x • turn with hB
  have hden : ContDiffOn ℝ ∞
      (fun x => (N (h.symm x)).1 ^ 2 + (N (h.symm x)).2 ^ 2) J :=
    (hn.fst.pow 2).add (hn.snd.pow 2)
  have hBs : ContDiffOn ℝ ∞ B J := by
    have hps : ContDiffOn ℝ ∞ p J :=
      ((contDiffOn_const.mul hn.fst).add (contDiffOn_const.mul hn.snd)).div hden hpos
    have hqs : ContDiffOn ℝ ∞ q J :=
      ((contDiffOn_const.mul hn.fst).sub (contDiffOn_const.mul hn.snd)).div hden hpos
    exact ((hps.sub contDiffOn_const).smul contDiffOn_const).add (hqs.smul contDiffOn_const)
  have hBn : ∀ x ∈ J, N (h.symm x) + B x (N (h.symm x)) = N s := by
    intro x hx
    have h0 := hpos x hx
    refine Prod.ext ?_ ?_ <;>
      simp [hB, hp, hq, turn] <;> field_simp <;> ring
  refine ⟨J, fun x => -((γ (h.symm x) - γ s) + B x (γ (h.symm x) - γ s)), B, hJo, hlJ,
    (hu.add (hBs.clm_apply hu)).neg, hBs, by simp [hsl], ?_, ?_⟩
  · have h0 := hpos _ hlJ
    rw [hsl] at h0
    have hp1 : p (φ s) = 1 := by
      simp only [hp, hsl]
      rw [div_eq_one_iff_eq h0]
      ring
    have hq0 : q (φ s) = 0 := by simp [hq, hsl, mul_comm]
    simp [hB, hp1, hq0]
  · filter_upwards [h.open_source.mem_nhds hsrc, hI'o.mem_nhds ⟨⟨hs, hNs⟩, hd⟩] with y hy hy'
    have hinv : h.symm (φ y) = y := by rw [← hhφ]; exact h.left_inv hy
    have hyJ : φ y ∈ J := ⟨hhφ y ▸ h.map_source hy, by
      show h.symm (φ y) ∈ I'
      rw [hinv]
      exact hy'⟩
    refine ⟨?_, ?_⟩
    · simp only [hinv]
      abel
    · simpa only [hinv] using hBn _ hyJ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth motion of each plane which is affine near a point and zero at its height, cut off
near the point: it is then contracting in each plane. -/
theorem exists_horizontal_motion [FiniteDimensional ℝ V] {J : Set ℝ} (hJ : IsOpen J) {l : ℝ}
    (hl : l ∈ J) {a : ℝ → V} {B : ℝ → V →L[ℝ] V} (ha : ContDiffOn ℝ ∞ a J)
    (hB : ContDiffOn ℝ ∞ B J) (ha0 : a l = 0) (hB0 : B l = 0) (c : V) {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) :
    ∃ D : ℝ × V → V, ContDiff ℝ ∞ D ∧
      (∀ z : ℝ × V, z.2 ∉ closedBall c R ∨ δ < |z.1 - l| → D z = 0) ∧
      (∀ h, LipschitzWith (1 / 2) fun x => D (h, x)) ∧
      ∀ᶠ z in 𝓝 (l, c), D z = a z.1 + B z.1 (z.2 - c) := by
  let χ : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set P : ℝ × V → V := fun z => χ z.2 • (a z.1 + B z.1 (z.2 - c)) with hP
  have hJU : IsOpen (J ×ˢ (univ : Set V)) := hJ.prod isOpen_univ
  have hPs : ContDiffOn ℝ ∞ P (J ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × V => a z.1) (J ×ˢ univ) :=
      ha.comp contDiffOn_fst fun z hz => hz.1
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × V => B z.1) (J ×ˢ univ) :=
      hB.comp contDiffOn_fst fun z hz => hz.1
    exact (χ.contDiff.comp contDiff_snd).contDiffOn.smul
      (h1.add (h2.clm_apply (contDiffOn_snd.sub contDiffOn_const)))
  set Q : ℝ × V → V →L[ℝ] V :=
    fun z => (fderiv ℝ P z).comp (ContinuousLinearMap.inr ℝ ℝ V) with hQ
  have hQd : ∀ z : ℝ × V, z.1 ∈ J → HasFDerivAt (fun x => P (z.1, x)) (Q z) z.2 := fun z hz =>
    HasFDerivAt.comp (f := fun x : V => (z.1, x)) z.2
      ((hPs.differentiableOn (by simp)).differentiableAt
        (hJU.mem_nhds ⟨hz, mem_univ _⟩)).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
  have hQ0 : ∀ x, Q (l, x) = 0 := by
    intro x
    refine (hQd (l, x) hl).unique ?_
    have : (fun y => P (l, y)) = fun _ => (0 : V) := by
      funext y
      simp [hP, ha0, hB0]
    rw [this]
    exact hasFDerivAt_const _ _
  have hQc : ContinuousOn Q (J ×ˢ univ) :=
    (hPs.continuousOn_fderiv_of_isOpen hJU (by simp)).clm_comp continuousOn_const
  -- near the height `l` the motion is contracting in each plane
  have htube : ∀ᶠ x in 𝓝 l, ∀ y ∈ closedBall c R, x ∈ J ∧ ‖Q (x, y)‖₊ < 1 / 2 := by
    refine (isCompact_closedBall c R).eventually_forall_of_forall_eventually fun y _ => ?_
    have h0 : (l, y) ∈ J ×ˢ (univ : Set V) := ⟨hl, mem_univ _⟩
    filter_upwards [hJU.mem_nhds h0, ((hQc.continuousAt (hJU.mem_nhds h0)).nnnorm).eventually
      (gt_mem_nhds (show ‖Q (l, y)‖₊ < 1 / 2 by simp [hQ0]))] with z hz hz'
    exact ⟨hz.1, hz'⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 htube
  set δ₀ := min δ (η / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ (half_pos hη)
  let θ : ContDiffBump l := ⟨δ₀ / 2, δ₀, half_pos hδ₀0, half_lt_self hδ₀0⟩
  have hnear : ∀ x, |x - l| ≤ δ₀ → x ∈ J ∧ ∀ y ∈ closedBall c R, ‖Q (x, y)‖₊ < 1 / 2 := by
    intro x hx
    have hx' : x ∈ ball l η := by
      rw [Real.ball_eq_Ioo, mem_Ioo]
      have := abs_le.1 (hx.trans (min_le_right _ _))
      constructor <;> linarith
    exact ⟨(hball x hx' c (mem_closedBall_self hR.le)).1, fun y hy => (hball x hx' y hy).2⟩
  have hfar : ∀ x, δ₀ ≤ |x - l| → θ x = 0 := fun x hx =>
    θ.zero_of_le_dist (by rwa [Real.dist_eq])
  refine ⟨fun z => θ z.1 • P z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_, fun x => ?_, ?_⟩
  · by_cases hz : |z.1 - l| ≤ δ₀
    · exact (θ.contDiff.comp contDiff_fst).contDiffAt.smul
        (hPs.contDiffAt (hJU.mem_nhds ⟨(hnear _ hz).1, mem_univ _⟩))
    · refine contDiffAt_const (c := (0 : V)).congr_of_eventuallyEq ?_
      have ho : IsOpen {z : ℝ × V | δ₀ < |z.1 - l|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds (not_le.1 hz)] with w hw
      simp [hfar _ (le_of_lt hw)]
  · rintro z (hz | hz)
    · have hz' : χ z.2 = 0 :=
        χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hz (mem_closedBall.2 h)))
      simp [hP, hz']
    · simp [hfar _ ((min_le_left _ _).trans hz.le)]
  · rcases lt_or_ge |x - l| δ₀ with hx | hx
    · obtain ⟨hxJ, hxQ⟩ := hnear x hx.le
      have hd : ∀ y, HasFDerivAt (fun y => θ x • P (x, y)) (θ x • Q (x, y)) y := fun y =>
        (hQd (x, y) hxJ).const_smul (θ x)
      refine lipschitzWith_of_nnnorm_fderiv_le (fun y => (hd y).differentiableAt) fun y => ?_
      rw [(hd y).fderiv, nnnorm_smul]
      refine (mul_le_of_le_one_left' ?_).trans ?_
      · exact (Real.nnnorm_of_nonneg θ.nonneg).trans_le (Subtype.coe_le_coe.1 θ.le_one)
      by_cases hy : y ∈ closedBall c R
      · exact (hxQ y hy).le
      · have h0 : Q (x, y) = 0 := by
          refine (hQd (x, y) hxJ).unique ((hasFDerivAt_const (0 : V) y).congr_of_eventuallyEq ?_)
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
          have hw' : χ w = 0 :=
            χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hw (mem_closedBall.2 h)))
          simp [hP, hw']
        simp [h0]
    · simp only [hfar x hx, zero_smul]
      exact LipschitzWith.const' 0
  · have h1 : ∀ᶠ z in 𝓝 (l, c), θ z.1 = 1 :=
      (continuous_fst.tendsto (l, c)).eventually θ.eventuallyEq_one
    have h2 : ∀ᶠ z in 𝓝 (l, c), χ z.2 = 1 :=
      (continuous_snd.tendsto (l, c)).eventually χ.eventuallyEq_one
    filter_upwards [h1, h2] with z hz hz'
    simp [hP, hz, hz']

/-- Adding a fraction of a contracting map to the identity gives an injective map. -/
theorem add_smul_injective {g : V → V} (hg : LipschitzWith (1 / 2) g) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : Injective fun x => x + τ • g x := by
  intro x y h
  have h1 : x - y = τ • (g y - g x) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm (τ • g y)]
    exact h
  have h2 : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    calc ‖x - y‖ = |τ| * ‖g y - g x‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ((1 / 2 : ℝ) * ‖x - y‖) := by
        refine mul_le_mul (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩) ?_ (norm_nonneg _) zero_le_one
        have := hg.dist_le_mul y x
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at this
        simpa using this
      _ = (1 / 2 : ℝ) * ‖x - y‖ := one_mul _
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- Adding a fraction of a linear map of norm less than one to the identity of the plane keeps
the orientation. -/
theorem det_id_add_smul_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : ‖L‖ < 1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : 0 < (ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ • L).det := by
  set f : ℝ → ℝ := fun t => (ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • L).det with hf
  have hcont : Continuous f :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero (show LinearMap.det
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
          ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 from h0)).ne'
    have e : v = -(t • L v) := eq_neg_of_add_eq_zero_left (by simpa using hv)
    have h1 : ‖v‖ ≤ ‖L‖ * ‖v‖ := by
      calc ‖v‖ = |t| * ‖L v‖ := (congrArg norm e).trans <| by
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (‖L‖ * ‖v‖) := mul_le_mul (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
            (L.le_opNorm v) (norm_nonneg _) zero_le_one
        _ = ‖L‖ * ‖v‖ := one_mul _
    nlinarith [norm_pos_iff.2 hv0]
  by_contra hneg
  have h0 : f 0 = 1 := by simp [hf, ContinuousLinearMap.det]
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hτ.1 hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (f τ) (f 0) from ⟨not_lt.1 hneg, h0 ▸ zero_le_one⟩)
  exact hne t ⟨ht.1, ht.2.trans hτ.2⟩ ht'

end RibbonGraphB

end
