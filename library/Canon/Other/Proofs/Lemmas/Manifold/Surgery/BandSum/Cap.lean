import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cap of a band sum

In the model of a band the cap leaves the side `x = -1` at height `y = -1`, going up, and arrives
at the side `x = 1` at the same height, going down. Its opposite closes the band sum at the top.

## Main definitions

* `Canon.bandCap`: the cap, a smooth curve in the plane `z = 0`.
* `Canon.IsBandCap`: what a band sum needs of a curve in the place of the cap.

## Main results

* `Canon.bandCap_injOn`, `Canon.deriv_bandCap_ne_zero`: it is embedded.
* `Canon.bandCap_bounds`: it lies in the square below the middle line of the band.
* `Canon.isBandCap_bandCap`: it serves as a cap.
-/

noncomputable section

open Set Real Filter
open scoped ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The share of the far side at the parameter `u`. -/
def capShare (u : ℝ) : ℝ := smoothTransition (64 * u - 3 / 2)

lemma capShare_of_le {u : ℝ} (h : u ≤ 3 / 128) : capShare u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma capShare_of_ge {u : ℝ} (h : 5 / 128 ≤ u) : capShare u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma contDiff_capShare : ContDiff ℝ ∞ capShare :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The cap below the middle line of a band, for `u ∈ [0, 1/16]`, in its straight continuation
for the other parameters. -/
def bandCap (u : ℝ) : E3 :=
  !₂[-1 + 2 * capShare u, -1 + 16 * ((1 - capShare u) * u + capShare u * (1 / 16 - u)), 0]

lemma bandCap_of_le {u : ℝ} (h : u ≤ 3 / 128) : bandCap u = !₂[-1, 16 * u - 1, 0] := by
  rw [bandCap, capShare_of_le h]
  ext k
  fin_cases k <;> simp
  ring

lemma bandCap_of_ge {u : ℝ} (h : 5 / 128 ≤ u) : bandCap u = !₂[1, -(16 * u), 0] := by
  rw [bandCap, capShare_of_ge h]
  ext k
  fin_cases k <;> norm_num
  ring

lemma contDiff_bandCap : ContDiff ℝ ∞ bandCap := by
  refine contDiff_euclidean.2 fun k => ?_
  have hs := contDiff_capShare
  fin_cases k
  · exact contDiff_const.add (contDiff_const.mul hs)
  · exact contDiff_const.add (contDiff_const.mul (((contDiff_const.sub hs).mul contDiff_id).add
      (hs.mul (contDiff_const.sub contDiff_id))))
  · exact contDiff_const

@[simp] lemma bandCap_apply_two (u : ℝ) : bandCap u 2 = 0 := by simp [bandCap]

/-- The cap has nowhere zero velocity. -/
lemma deriv_bandCap_ne_zero (u : ℝ) : deriv bandCap u ≠ 0 := by
  intro h
  have hd := (contDiff_bandCap.differentiable (by simp) u).hasDerivAt
  rw [h] at hd
  have hk : ∀ k, HasDerivAt (fun x => bandCap x k) 0 u := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u hd
  have hw : HasDerivAt (fun x : ℝ => 64 * x - 3 / 2) 64 u := by
    simpa using ((hasDerivAt_id u).const_mul (64 : ℝ)).sub_const (3 / 2)
  have hs := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (64 * u - 3 / 2)).hasDerivAt.comp u hw
  change HasDerivAt capShare _ u at hs
  have e0 := (hk 0).unique (show HasDerivAt (fun x => bandCap x 0) _ u by
    simpa [bandCap] using (hs.const_mul 2).const_add (-1))
  have e1 := (hk 1).unique ((((((hs.const_sub 1).fun_mul (hasDerivAt_id' u)).fun_add
      (hs.fun_mul ((hasDerivAt_id' u).const_sub (1 / 16)))).const_mul 16).const_add
        (-1)).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [bandCap]))
  have ed : deriv smoothTransition (64 * u - 3 / 2) = 0 := by linarith
  have hout : capShare u = 0 ∨ capShare u = 1 := by
    rcases le_or_gt (64 * u - 3 / 2) 0 with h0 | h0
    · exact .inl (smoothTransition.zero_of_nonpos h0)
    rcases le_or_gt 1 (64 * u - 3 / 2) with h1 | h1
    · exact .inr (smoothTransition.one_of_one_le h1)
    · exact absurd ed (deriv_smoothTransition_pos h0 h1).ne'
  simp only [ed] at e1
  rcases hout with e | e <;> rw [e] at e1 <;> norm_num at e1

/-- The cap stays in the lower middle of the square, and meets the height `y = -1` only at its
start. -/
lemma bandCap_bounds {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 16)) :
    |bandCap u 0| ≤ 1 ∧ -1 ≤ bandCap u 1 ∧ bandCap u 1 ≤ -(1 / 2) ∧
      (bandCap u 1 = -1 → bandCap u 0 = -1) := by
  have s0 : 0 ≤ capShare u := smoothTransition.nonneg _
  have s1 : capShare u ≤ 1 := smoothTransition.le_one _
  obtain ⟨u0, u1⟩ := hu
  have hx : bandCap u 0 = -1 + 2 * capShare u := by simp [bandCap]
  have hy : bandCap u 1 = -1 + 16 * ((1 - capShare u) * u + capShare u * (1 / 16 - u)) := by
    simp [bandCap]
  have n1 : 0 ≤ (1 - capShare u) * u := mul_nonneg (by linarith) u0
  have n2 : 0 ≤ capShare u * (1 / 16 - u) := mul_nonneg s0 (by linarith)
  refine ⟨by rw [hx, abs_le]; constructor <;> linarith, by linarith, ?_, fun h => ?_⟩
  · rcases le_total u (1 / 32) with h32 | h32
    · have : capShare u ≤ 1 / 2 ∨ 1 / 2 ≤ capShare u := le_total _ _
      rcases this with hs | hs
      · nlinarith [mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ 1 / 16 - 2 * u by linarith)]
      · have : (64 * u - 3 / 2) ≤ 1 / 2 := by linarith
        have hhalf : capShare u ≤ 1 / 2 := by
          refine (smoothTransition.monotone this).trans ?_
          rw [smoothTransition_half]
        nlinarith [mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ 1 / 16 - 2 * u by linarith)]
    · have hhalf : 1 / 2 ≤ capShare u := by
        refine le_trans ?_ (smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 64 * u - 3 / 2 by
          linarith))
        rw [smoothTransition_half]
      nlinarith [mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ 2 * u - 1 / 16 by linarith)]
  · have hz : capShare u * (1 / 16 - u) = 0 := by linarith
    rcases mul_eq_zero.1 hz with e | e
    · rw [hx, e]; ring
    · linarith

/-- The cap has no double point. -/
lemma bandCap_injOn : InjOn bandCap (Ico (0 : ℝ) (1 / 16)) := by
  intro u _ v _ e
  have e0 : capShare u = capShare v := by
    have h := congrArg (fun q : E3 => q 0) e
    simp [bandCap] at h
    linarith
  have e1 : (1 - capShare u) * u + capShare u * (1 / 16 - u) =
      (1 - capShare v) * v + capShare v * (1 / 16 - v) := by
    have h := congrArg (fun q : E3 => q 1) e
    simp [bandCap] at h
    linarith
  rw [← e0] at e1
  have hprod : (1 - 2 * capShare u) * (u - v) = 0 := by linarith
  rcases mul_eq_zero.1 hprod with h | h
  · have hmid : ∀ {w : ℝ}, capShare w = 1 / 2 → w = 1 / 32 := fun {w} hw => by
      have hm : 64 * w - 3 / 2 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> by_contra hc
        · exact absurd hw (by rw [capShare_of_le (by linarith)]; norm_num)
        · exact absurd hw (by rw [capShare_of_ge (by linarith)]; norm_num)
      have := smoothTransition_strictMonoOn.injOn hm
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
        (hw.trans smoothTransition_half.symm)
      linarith
    rw [hmid (by linarith : capShare u = 1 / 2), hmid (by linarith : capShare v = 1 / 2)]
  · linarith

/-- A curve that can close a band sum below the middle line: it is regular and flat, follows the
sides of the band near its two ends, stays in the lower part of the cube and meets the height
`y = -1` only on the side `x = -1`. -/
structure IsBandCap (c : ℝ → E3) : Prop where
  contDiff : ContDiff ℝ ∞ c
  deriv_ne_zero : ∀ u, deriv c u ≠ 0
  eq_of_le : ∀ u, u ≤ 3 / 128 → c u = !₂[-1, 16 * u - 1, 0]
  eq_of_ge : ∀ u, 5 / 128 ≤ u → c u = !₂[1, -(16 * u), 0]
  apply_two : ∀ u, c u 2 = 0
  bounds : ∀ u ∈ Ico (0 : ℝ) (1 / 16),
    |c u 0| ≤ 2 ∧ -1 ≤ c u 1 ∧ c u 1 ≤ -(1 / 2) ∧ (c u 1 = -1 → c u 0 = -1)
  injOn : InjOn c (Ico (0 : ℝ) (1 / 16))

lemma isBandCap_bandCap : IsBandCap bandCap where
  contDiff := contDiff_bandCap
  deriv_ne_zero := deriv_bandCap_ne_zero
  eq_of_le _ := bandCap_of_le
  eq_of_ge _ := bandCap_of_ge
  apply_two := bandCap_apply_two
  bounds _ hu :=
    ⟨(bandCap_bounds hu).1.trans one_le_two, (bandCap_bounds hu).2⟩
  injOn := bandCap_injOn

namespace IsBandCap

variable {d : ℝ → E3} (hd : IsBandCap d) {u : ℝ}
include hd

/-- The beginning of the opposite of a cap. -/
lemma neg_of_le (h : u ≤ 3 / 128) : -d u = !₂[1, 1 - 16 * u, 0] := by
  rw [hd.eq_of_le u h]
  ext k
  fin_cases k <;> simp

/-- The end of the opposite of a cap. -/
lemma neg_of_ge (h : 5 / 128 ≤ u) : -d u = !₂[-1, 16 * u, 0] := by
  rw [hd.eq_of_ge u h]
  ext k
  fin_cases k <;> simp

end IsBandCap

end Canon

end
