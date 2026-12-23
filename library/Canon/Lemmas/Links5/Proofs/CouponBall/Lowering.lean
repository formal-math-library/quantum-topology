/-
A diffeomorphism of the ball that stretches the upper part of a coupon.
-/
import Canon.Lemmas.Links5.Proofs.CouponBall.Segments
import Canon.Lemmas.Links5.Proofs.CouponBall.Supported
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.BallPoint

/-!
# The lower side of a coupon lowered

In the coordinates of the ball in which the coupon of the proofs is a rectangle, a diffeomorphism of
the ball stretches the upper part of the rectangle over the whole rectangle and fixes all points
above it.

## Main definitions and results

* `Links5.boxPoint`: the point of the ball with given coordinates.
* `Links5.exists_lowering`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon

noncomputable section

namespace Links5

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the open unit ball with the given coordinates. -/
def boxPoint (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ballPoint (ballBox y)

theorem contDiff_boxPoint : ContDiff ℝ ∞ boxPoint := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  exact contDiff_ballPoint.comp (hΦ ▸ Φ.smooth_at 1)

theorem injective_boxPoint : Injective boxPoint := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  exact injective_ballPoint.comp (hΦ ▸ Φ.injective_at 1)

theorem norm_boxPoint_lt (y : EuclideanSpace ℝ (Fin 3)) : ‖boxPoint y‖ < 1 := norm_ballPoint_lt _

theorem bijective_fderiv_boxPoint (y : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ boxPoint y) := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have hs : Differentiable ℝ ballBox := hΦ ▸ (Φ.smooth_at 1).differentiable (by simp)
  have hinj : Injective (fderiv ℝ ballBox y) := by
    have hd := fderiv_comp y (((Φ.smooth_inv_at 1).differentiable (by simp)) (ballBox y)) (hs y)
    rw [show Φ.invFun 1 ∘ ballBox = id from funext fun x => hΦ ▸ Φ.left_inv 1 x, fderiv_id] at hd
    exact LeftInverse.injective (g := fderiv ℝ (Φ.invFun 1) (ballBox y))
      fun v => (DFunLike.congr_fun hd v).symm
  have hi : Injective (fderiv ℝ boxPoint y) := by
    rw [show boxPoint = ballPoint ∘ ballBox from rfl,
      fderiv_comp y (contDiff_ballPoint.differentiable (by simp) _) (hs y)]
    exact (injective_fderiv_ballPoint _).comp hinj
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- **The lower side of a coupon lowered.**  There is a diffeomorphism of space that keeps the unit
ball and its orientation, fixes all points above the rectangle of the coupon with their tangent
spaces, and stretches the part of the rectangle above the height `v₀` over the whole rectangle. -/
theorem exists_lowering {v₀ : ℝ} (h₀ : v₀ ∈ Ioo (0 : ℝ) (2 / 5)) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Ψ ∧
      (∀ x, 1 ≤ ‖x‖ → Ψ x = x) ∧
      (∀ y, 2 / 5 ≤ y 1 → Ψ (boxPoint y) = boxPoint y ∧
        fderiv ℝ Ψ (boxPoint y) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ ψ ∧ (∀ v, 0 < deriv ψ v) ∧ ψ v₀ = -(2 / 5) ∧ ψ (2 / 5) = 2 / 5 ∧
      ∀ x ∈ Icc (-(1 / 20) : ℝ) (1 / 20), ∀ v ∈ Icc v₀ (2 / 5),
        Ψ (boxPoint !₂[x, v, 0]) = boxPoint !₂[x, ψ v, 0] := by
  let e : E3 := EuclideanSpace.single 1 1
  let T : ℝ → ℝ := fun v => Real.smoothTransition ((2 / 5 - v) / (2 / 5 - v₀))
  have hv : 0 < 2 / 5 - v₀ := sub_pos.2 h₀.2
  have hβ : 0 < v₀ + 2 / 5 := by linarith [h₀.1]
  have hT : ContDiff ℝ ∞ T :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hTa : Antitone T := fun a b hab => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hv.le)
  have hT0 : ∀ v, 2 / 5 ≤ v → T v = 0 := fun v h => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)
  have hTd : ∀ v, HasDerivAt T (deriv T v) v := fun v =>
    (hT.differentiable (by simp) v).hasDerivAt
  let F : E3 → E3 := fun y => y - ((v₀ + 2 / 5) * T (y 1)) • e
  have hF : ContDiff ℝ ∞ F := contDiff_id.sub
    ((contDiff_const.mul (hT.comp (contDiff_piLp_apply (p := 2) (i := 1)))).smul contDiff_const)
  have hseg : ∀ (s : ℝ) (y : E3),
      (1 - s) • y + s • F y = y - (s * (v₀ + 2 / 5) * T (y 1)) • e := fun s y => by
    simp only [F]
    module
  have hd : ∀ y v : E3, fderiv ℝ F y v = v - ((v₀ + 2 / 5) * (deriv T (y 1) * v 1)) • e := by
    intro y v
    have h1 : HasFDerivAt (fun y : E3 => T (y 1))
        (deriv T (y 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) y :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => y 1) y (hTd (y 1))
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    exact (DFunLike.congr_fun ((hasFDerivAt_id y).fun_sub
      ((h1.const_mul (v₀ + 2 / 5)).smul_const e)).fderiv v).trans (by simp)
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun v => v - s * (v₀ + 2 / 5) * T v :=
    fun s hs a b hab => by
      have := mul_le_mul_of_nonneg_left (hTa hab.le) (mul_nonneg hs.1 hβ.le)
      show a - _ < b - _
      linarith
  let A : Set E3 := {y | 2 / 5 ≤ y 1}
  have hA : IsClosed A := isClosed_le continuous_const
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  let K : Set E3 := (fun q : ℝ × ℝ => !₂[q.1, q.2, 0]) ''
    (Icc (-(1 / 20) : ℝ) (1 / 20) ×ˢ Icc v₀ (2 / 5))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hcoord : ∀ (y : E3) (c : ℝ), (y - c • e) 0 = y 0 ∧ (y - c • e) 1 = y 1 - c ∧
      (y - c • e) 2 = y 2 := fun y c => by simp [e]
  obtain ⟨Θ, hΘ, hΘK, hΘA, -⟩ := exists_supportedFamily_of_segments hK isOpen_univ
    (subset_univ K) hF.contDiffOn
    (fun s hs y _ z _ h => by
      simp only [hseg] at h
      obtain ⟨a0, a1, a2⟩ := hcoord y (s * (v₀ + 2 / 5) * T (y 1))
      obtain ⟨b0, b1, b2⟩ := hcoord z (s * (v₀ + 2 / 5) * T (z 1))
      rw [h] at a0 a1 a2
      have h1 : y 1 = z 1 := (hmono s hs).injective (a1.symm.trans b1)
      ext i
      fin_cases i
      exacts [a0.symm.trans b0, h1, a2.symm.trans b2])
    (fun s hs y _ v h => by
      have h' : v - (s * ((v₀ + 2 / 5) * (deriv T (y 1) * v 1))) • e = 0 := by
        rw [← h, hd]
        module
      obtain ⟨a0, a1, a2⟩ := hcoord v (s * ((v₀ + 2 / 5) * (deriv T (y 1) * v 1)))
      rw [h'] at a0 a1 a2
      have hle : 0 ≤ s * (v₀ + 2 / 5) * -deriv T (y 1) :=
        mul_nonneg (mul_nonneg hs.1 hβ.le) (neg_nonneg.2 hTa.deriv_nonpos)
      have h1 : v 1 = 0 := (mul_eq_zero.1 (show
        (1 + s * (v₀ + 2 / 5) * -deriv T (y 1)) * v 1 = 0 by
          rw [PiLp.zero_apply] at a1
          linear_combination -a1)).resolve_left (by linarith)
      ext i
      fin_cases i
      exacts [a0.symm, h1, a2.symm]) hA
    (fun y hy => by
      simp only [F]
      rw [hT0 _ hy.1, mul_zero, zero_smul, sub_zero])
    (fun s hs y _ h => by
      simp only [hseg] at h
      have h1 : 2 / 5 ≤ (y - (s * (v₀ + 2 / 5) * T (y 1)) • e) 1 := h
      rw [(hcoord _ _).2.1] at h1
      have := mul_nonneg (mul_nonneg hs.1 hβ.le)
        (Real.smoothTransition.nonneg ((2 / 5 - y 1) / (2 / 5 - v₀)))
      show 2 / 5 ≤ y 1
      linarith)
  obtain ⟨Ψ, hΨ, hΨb, C, hC, -, hΨC⟩ := exists_diffeomorph_of_isSupportedFamily
    contDiff_boxPoint injective_boxPoint bijective_fderiv_boxPoint hΘ
  refine ⟨Ψ, fun v => v - (v₀ + 2 / 5) * T v, hΨ, fun x hx => hΨC x ?_, fun y hy => ⟨?_, ?_⟩,
    contDiff_id.sub (contDiff_const.mul hT), fun v => ?_, ?_, ?_, fun x hx v hv' => ?_⟩
  · rintro ⟨y, -, rfl⟩
    exact absurd (norm_boxPoint_lt y) (not_lt.2 hx)
  · rw [hΨb, hΘA y hy]
  · have hsm : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
    have hc : Continuous fun t : ℝ => fderiv ℝ Ψ (boxPoint (y + t • e)) :=
      (hsm.continuous_fderiv (by simp)).comp (contDiff_boxPoint.continuous.comp (by fun_prop))
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [zero_smul, add_zero] at h0
    refine tendsto_nhds_unique h0 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ho : IsOpen {z : E3 | 2 / 5 < z 1} := isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous
    have hm : y + t • e ∈ {z : E3 | 2 / 5 < z 1} := by
      show 2 / 5 < (y + t • e) 1
      have : (0 : ℝ) < t := ht
      simp [e]
      linarith [show 2 / 5 ≤ y 1 from hy]
    have hev : Ψ =ᶠ[𝓝 (boxPoint (y + t • e))] id := by
      filter_upwards [(isOpenEmbedding_of_bijective_fderiv contDiff_boxPoint injective_boxPoint
        bijective_fderiv_boxPoint).isOpenMap.image_mem_nhds (ho.mem_nhds hm)] with x hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact (hΨb z).trans (congrArg boxPoint (hΘA z (show 2 / 5 ≤ z 1 from le_of_lt hz)))
    rw [hev.fderiv_eq, fderiv_id]
  · have h1 : HasDerivAt (fun v => v - (v₀ + 2 / 5) * T v) (1 - (v₀ + 2 / 5) * deriv T v) v :=
      (hasDerivAt_id' v).fun_sub ((hTd v).const_mul _)
    rw [h1.deriv]
    nlinarith [hTa.deriv_nonpos (x := v)]
  · show v₀ - (v₀ + 2 / 5) * Real.smoothTransition ((2 / 5 - v₀) / (2 / 5 - v₀)) = _
    rw [div_self hv.ne', Real.smoothTransition.one]
    ring
  · show 2 / 5 - (v₀ + 2 / 5) * T (2 / 5) = _
    rw [hT0 _ le_rfl, mul_zero, sub_zero]
  · have hm : !₂[x, v, 0] ∈ K := ⟨(x, v), ⟨hx, hv'⟩, rfl⟩
    rw [hΨb, hΘK.self_of_nhdsSet _ hm]
    congr 1
    ext i
    fin_cases i <;> simp [F, e]

end Links5

end
