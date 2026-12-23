/-
The direction of the framing at the two ends of a band: a band of the thickened half-plane
that lies in a vertical plane cannot point upwards at both of its ends.
-/
import Canon.Lemmas.Skein.HalfTwistBand
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The direction of the framing at the ends of a planar band

A band with two ends in the thickened half-plane `{x ≥ 0} × ℝ` which lies in a vertical plane
`y = y₀` is an immersed rectangle of that plane whose two ends lie on the line `x = 0`.  Such a
rectangle runs along its two ends in opposite directions
(`Skein.HalfPlaneBand.snd_mul_snd_neg_of_rectJac_ne_zero`): if the height increases across the
band at one end, it decreases at the other.  A boundary tangle requires the framing to point
upwards at both ends, so none of its bands with ends lies in a vertical plane.

## Main results

* `Skein.HalfPlaneBand.false_of_vertical_plane_of_monotoneOn_ends`: no immersed rectangle in a
  vertical plane of the thickened half-plane, with its ends on the boundary, has nondecreasing
  heights along both ends.
* `Skein.IsTangleParam.exists_snd_coord_ne`: every rectangle of a boundary tangle of the
  half-plane leaves every vertical plane `y = y₀`.
* `Skein.StatedTangle.ends_eq_empty_of_vertical_plane`: a stated boundary tangle of the
  half-plane that lies in a vertical plane `y = y₀` has no ends.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace HalfPlaneBand

variable {Φ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- A function on the rectangle which is nondecreasing along the line `t = const` has a
nonnegative derivative across the rectangle at the middle point of that line. -/
theorem fderivWithin_apply_snd_nonneg {W : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hW : DifferentiableWithinAt ℝ W bandRect (t, 1 / 2))
    (hmono : MonotoneOn (fun s : ℝ => W (t, s)) (Icc (-1 : ℝ) 1)) :
    0 ≤ fderivWithin ℝ W bandRect (t, 1 / 2) (0, 1) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, by norm_num⟩
  rw [← (hasDerivWithinAt_snd ht hW).derivWithin hu]
  exact hmono.derivWithin_nonneg

/-- A smooth rectangle of the thickened half-plane with injective differential which lies in
the vertical plane `y = y₀`, and whose two ends `t = 0` and `t = 1` lie on the boundary, cannot
have nondecreasing heights along both ends: in its plane it is an immersed rectangle with both
ends on one line, so it runs along them in opposite directions. -/
theorem false_of_vertical_plane_of_monotoneOn_ends
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ bandRect p))
    {y₀ : ℝ} (hplane : ∀ p ∈ bandRect, (Φ p).1.val 1 = y₀)
    (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (Φ p).1.val 0 = 0)
    (h0 : MonotoneOn (fun s : ℝ => (Φ (0, s)).2) (Icc (-1 : ℝ) 1))
    (h1 : MonotoneOn (fun s : ℝ => (Φ (1, s)).2) (Icc (-1 : ℝ) 1)) : False := by
  have hX := contDiffOn_fst_val hΦ 0
  have hY := contDiffOn_snd hΦ
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      rectJac (fun q => (Φ q).1.val 0) (fun q => (Φ q).2) (t, 1 / 2) ≠ 0 := by
    intro t ht hdet
    have hp := mk_half_mem_bandRect ht
    obtain ⟨v, hv, hv0, hv2⟩ := exists_ne_zero_of_det_eq_zero hdet
    refine hv (eq_zero_of_fderivWithin_coord_eq_zero hΦ hp (hinj _ hp) hv0 ?_ hv2)
    rw [fderivWithin_congr hplane (hplane _ hp), fderivWithin_const_apply]
    rfl
  have hneg := snd_mul_snd_neg_of_rectJac_ne_zero hX hY hJ (fun p _ => (Φ p).1.property) hends
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha := fderivWithin_apply_snd_nonneg h01
    (hY.differentiableOn one_ne_zero _ (mk_half_mem_bandRect h01)) h0
  have hb := fderivWithin_apply_snd_nonneg h11
    (hY.differentiableOn one_ne_zero _ (mk_half_mem_bandRect h11)) h1
  exact absurd hneg (not_lt.2 (mul_nonneg ha hb))

end HalfPlaneBand

variable {X : Set (EuclideanHalfSpace 2)} {L : Type*} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- Every rectangle of a boundary tangle of the thickened half-plane leaves every vertical plane
`y = y₀`: a band in such a plane with its two ends on the boundary would be framed upwards at
one end and downwards at the other. -/
theorem IsTangleParam.exists_snd_coord_ne (h : IsTangleParam (𝓡∂ 2) X c a) (j : Fin m)
    (y₀ : ℝ) : ∃ p ∈ bandRect, (a j p).1.val 1 ≠ y₀ := by
  by_contra hcon
  push Not at hcon
  refine HalfPlaneBand.false_of_vertical_plane_of_monotoneOn_ends (h.1.2.1 j) (h.1.2.2.1 j)
    hcon (fun p hp hp01 => ?_) (h.2.2.1 j 0 (Or.inl rfl)).monotoneOn
    (h.2.2.1 j 1 (Or.inr rfl)).monotoneOn
  exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).1
    (TangleStack.mem_boundary_prod_real_iff.1 ((h.1.2.2.2.2.1 j p hp).2 hp01))

/-- A stated boundary tangle of the thickened half-plane that lies in a vertical plane `y = y₀`
has no ends: it consists of closed components only. -/
theorem StatedTangle.ends_eq_empty_of_vertical_plane (T : StatedTangle (𝓡∂ 2) X L) {y₀ : ℝ}
    (hT : ∀ q ∈ T.1.1, q.1.val 1 = y₀) (l : L) : T.1.2 l = ∅ := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  rw [he] at hp
  obtain ⟨j, -⟩ := hp
  obtain ⟨q, hq, hne⟩ := h.exists_snd_coord_ne j y₀
  exact hne (hT _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩)))

end Skein
