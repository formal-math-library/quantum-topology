/-
An isotopy that shrinks the plane into a small disc about the centre of the unit square.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMap
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shrinking the plane to the centre of the unit square

The map `p ↦ p₀ + (p - p₀) / √(1 + c² |p - p₀|²)` about the centre `p₀` of the unit square is
the identity for `c = 0`; it is a smooth embedding of the plane, orientation preserving, with
image in the disc of radius `1 / |c|` and with differential the identity at `p₀`.

## Main definitions

* `RibbonGraphB.centreShrink`: the map.

## Main statements

* `RibbonGraphB.dist_centreShrink_lt`: its image is small.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- The square of the distance to the centre of the unit square. -/
def centreSq (p : ℝ × ℝ) : ℝ :=
  (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2

/-- The shrinking of the plane towards the centre of the unit square. -/
def centreShrink (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + (√(1 + c ^ 2 * centreSq p))⁻¹ * (p.1 - 1 / 2),
    1 / 2 + (√(1 + c ^ 2 * centreSq p))⁻¹ * (p.2 - 1 / 2))

theorem centreSq_nonneg (p : ℝ × ℝ) : 0 ≤ centreSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem one_le_shrinkFactor (c : ℝ) (p : ℝ × ℝ) : 1 ≤ 1 + c ^ 2 * centreSq p :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (centreSq_nonneg p))

theorem contDiff_uncurry_centreShrink :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => centreShrink q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (√(1 + q.1 ^ 2 * centreSq q.2))⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt ?_ fun q => ?_) fun q => ?_
    · unfold centreSq
      fun_prop
    · exact (one_pos.trans_le (one_le_shrinkFactor _ _)).ne'
    · exact (Real.sqrt_pos.2 (one_pos.trans_le (one_le_shrinkFactor _ _))).ne'
  unfold centreShrink
  fun_prop

@[simp]
theorem centreShrink_zero : centreShrink 0 = id := by
  funext p
  simp [centreShrink]

@[simp]
theorem centreShrink_centre (c : ℝ) : centreShrink c (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
  simp [centreShrink]

theorem centreSq_centreShrink (c : ℝ) (p : ℝ × ℝ) :
    centreSq (centreShrink c p) = centreSq p / (1 + c ^ 2 * centreSq p) := by
  have h : 0 < 1 + c ^ 2 * centreSq p := one_pos.trans_le (one_le_shrinkFactor c p)
  conv_rhs => rw [← Real.sq_sqrt h.le]
  simp only [centreSq, centreShrink, add_sub_cancel_left]
  field_simp

theorem injective_centreShrink (c : ℝ) : Function.Injective (centreShrink c) := by
  intro p q h
  have hn := congrArg centreSq h
  rw [centreSq_centreShrink, centreSq_centreShrink,
    div_eq_div_iff (one_pos.trans_le (one_le_shrinkFactor c p)).ne'
      (one_pos.trans_le (one_le_shrinkFactor c q)).ne'] at hn
  have e : centreSq p = centreSq q := by linear_combination hn
  simp only [centreShrink, e, Prod.ext_iff, add_right_inj] at h
  have hr : (√(1 + c ^ 2 * centreSq q))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (one_pos.trans_le (one_le_shrinkFactor c q))).ne'
  exact Prod.ext (sub_left_inj.1 (mul_left_cancel₀ hr h.1))
    (sub_left_inj.1 (mul_left_cancel₀ hr h.2))

theorem dist_centreShrink_lt {c ε : ℝ} (hε : 0 < ε) (hc : ε⁻¹ ≤ c) (p : ℝ × ℝ) :
    dist (centreShrink c p) (1 / 2, 1 / 2) < ε := by
  have hc0 : 0 < c := (inv_pos.2 hε).trans_le hc
  have hlt : centreSq (centreShrink c p) < ε ^ 2 := by
    rw [centreSq_centreShrink, div_lt_iff₀ (one_pos.trans_le (one_le_shrinkFactor c p))]
    have h1 : 1 ≤ ε ^ 2 * c ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← inv_mul_cancel₀ hε.ne', mul_comm]; gcongr)
    nlinarith [centreSq_nonneg p, mul_le_mul_of_nonneg_right h1 (centreSq_nonneg p), pow_pos hε 2]
  simp only [centreSq] at hlt
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> refine abs_lt.2 ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg ((centreShrink c p).1 - 1 / 2), sq_nonneg ((centreShrink c p).2 - 1 / 2)]

/-- The differential. -/
theorem hasFDerivAt_centreShrink (c : ℝ) (p : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (centreShrink c) L p ∧ 0 < L.det ∧
      (p = (1 / 2, 1 / 2) → L = ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  set R := 1 + c ^ 2 * centreSq p with hR
  have hR0 : 0 < R := one_pos.trans_le (one_le_shrinkFactor c p)
  set r := √R with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hR0
  set x := p.1 - 1 / 2 with hx
  set y := p.2 - 1 / 2 with hy
  have hX : HasFDerivAt (fun q : ℝ × ℝ => q.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.sub_const _
  have hY : HasFDerivAt (fun q : ℝ × ℝ => q.2 - 1 / 2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.sub_const _
  have hn : HasFDerivAt centreSq ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hX.pow 2).add (hY.pow 2)).congr_fderiv (by simp [hx, hy])
  have ha := (hasDerivAt_inv hr0.ne').comp_hasFDerivAt p
    (((hn.const_mul (c ^ 2)).const_add 1).sqrt hR0.ne')
  refine ⟨_, ((ha.mul hX).const_add (1 / 2)).prodMk ((ha.mul hY).const_add (1 / 2)), ?_, ?_⟩
  · rw [det_plane]
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply, ← hR, ← hr, ← hx, ← hy]
    have hsq : r ^ 2 = 1 + c ^ 2 * (x ^ 2 + y ^ 2) := Real.sq_sqrt hR0.le
    field_simp
    ring_nf
    nlinarith [hsq, hr0, pow_pos hr0 2]
  · rintro rfl
    ext <;> simp [centreSq, hx, hy]

theorem contMDiff_centreShrink (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (centreShrink c) :=
  (contDiff_uncurry_centreShrink.comp (contDiff_const.prodMk contDiff_id)).contMDiff

theorem det_mfderiv_centreShrink_pos (c : ℝ) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  obtain ⟨L, hL, hpos, -⟩ := hasFDerivAt_centreShrink c p
  exact hpos.trans_eq (congrArg ContinuousLinearMap.det hL.hasMFDerivAt.mfderiv.symm)

/-- At the centre the differential is the identity. -/
theorem mfderiv_centreShrink_centre (c : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  obtain ⟨L, hL, -, he⟩ := hasFDerivAt_centreShrink c (1 / 2, 1 / 2)
  exact hL.hasMFDerivAt.mfderiv.trans (he rfl)

end RibbonGraphB

end
