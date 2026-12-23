/-
A homeomorphism of the half-line with breakpoints accumulating at its end point.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Breakpoints accumulating at a boundary point

Adding to `x` half of its distance to the set of `0` and the powers `2⁻ⁿ` gives a homeomorphism of
the line that fixes `0` and so one of the closed half-line.  Near every positive point it is a
selection among finitely many affine functions; near `0` it has infinitely many pieces.
-/

open Set Filter Topology
open scoped Manifold

namespace PL

/-- `0` and the powers `2⁻ⁿ`. -/
def dyadicPoints : Set ℝ := insert 0 (range fun n : ℕ => ((1 : ℝ) / 2) ^ n)

/-- The set of `0` and the powers `2⁻ⁿ` is compact. -/
theorem isCompact_dyadicPoints : IsCompact dyadicPoints :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).isCompact_insert_range

/-- `x` plus half its distance to `dyadicPoints`. -/
noncomputable def accumFun (x : ℝ) : ℝ := x + Metric.infDist x dyadicPoints / 2

/-- `accumFun` is strictly increasing. -/
theorem strictMono_accumFun : StrictMono accumFun := by
  intro x y hxy
  have h := Metric.infDist_le_infDist_add_dist (s := dyadicPoints) (x := x) (y := y)
  rw [Real.dist_eq, abs_of_neg (by linarith : x - y < 0)] at h
  unfold accumFun
  linarith

/-- `accumFun` is continuous. -/
theorem continuous_accumFun : Continuous accumFun :=
  continuous_id.add ((Metric.continuous_infDist_pt _).div_const 2)

/-- `accumFun` fixes `0`. -/
theorem accumFun_zero : accumFun 0 = 0 := by
  simp [accumFun, Metric.infDist_zero_of_mem (show (0:ℝ) ∈ dyadicPoints from mem_insert _ _)]

/-- `accumFun` takes every real value. -/
theorem surjective_accumFun : Function.Surjective accumFun := by
  refine continuous_accumFun.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := Metric.infDist_nonneg (x := x) (s := dyadicPoints)
    simp only [id, accumFun]
    linarith
  · have h : Tendsto (fun x : ℝ => x / 2) atBot atBot :=
      tendsto_id.atBot_div_const (by norm_num)
    refine tendsto_atBot_mono' _ ?_ h
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have := Metric.infDist_le_dist_of_mem (x := x) (show (0:ℝ) ∈ dyadicPoints from mem_insert _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hx] at this
    unfold accumFun
    linarith

/-- The homeomorphism of the line given by `accumFun`. -/
noncomputable def accum : ℝ ≃ₜ ℝ :=
  (strictMono_accumFun.orderIsoOfSurjective accumFun surjective_accumFun).toHomeomorph

/-- `accum` applies `accumFun`. -/
theorem accum_apply (x : ℝ) : accum x = accumFun x := rfl

/-- The inverse of `accum` preserves the half-line. -/
theorem accum_symm_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ accum.symm z := by
  refine strictMono_accumFun.le_iff_le.mp ?_
  rw [accumFun_zero, ← accum_apply, accum.apply_symm_apply]
  exact hz

/-- `accum` preserves the half-line. -/
theorem accum_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ accum x := by
  rw [← accumFun_zero]; exact strictMono_accumFun.monotone hx

/-- `accum` as a homeomorphism of the closed half-line. -/
noncomputable def accumHalfLine : EuclideanHalfSpace 1 ≃ₜ EuclideanHalfSpace 1 where
  toFun v := ⟨WithLp.toLp 2 fun _ => accum (v.1 0), accum_nonneg v.2⟩
  invFun v := ⟨WithLp.toLp 2 fun _ => accum.symm (v.1 0), accum_symm_nonneg v.2⟩
  left_inv v := by
    apply Subtype.ext; ext i; fin_cases i; simp
  right_inv v := by
    apply Subtype.ext; ext i; fin_cases i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- On `[2⁻⁽ⁿ⁺¹⁾, 3 · 2⁻⁽ⁿ⁺²⁾]` the nearest point is the left end. -/
theorem accumFun_of_mem {n : ℕ} {y : ℝ} (h1 : ((1:ℝ)/2) ^ (n+1) ≤ y)
    (h2 : y ≤ 3/2 * ((1:ℝ)/2) ^ (n+1)) : accumFun y = 3/2 * y - ((1:ℝ)/2)^(n+1) / 2 := by
  set a := ((1:ℝ)/2) ^ (n+1) with ha
  have hapos : 0 < a := by positivity
  have hd : Metric.infDist y dyadicPoints = y - a := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem (mem_insert_of_mem _ (mem_range_self (n+1)))).trans_eq ?_
      rw [Real.dist_eq]; exact abs_of_nonneg (by simp only [← ha]; linarith)
    · refine (Metric.le_infDist ⟨0, mem_insert _ _⟩).mpr fun s hs => ?_
      rw [Real.dist_eq]
      have key : s ≤ a ∨ 2 * a ≤ s := by
        rcases hs with rfl | ⟨m, rfl⟩
        · exact Or.inl hapos.le
        · rcases le_or_gt (n+1) m with h | h
          · exact Or.inl (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
          · refine Or.inr ((le_of_eq ?_).trans
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.mp h)))
            rw [ha, pow_succ]; ring
      rcases key with h | h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
  rw [accumFun, hd]; ring

/-- Near a positive point, `accumFun` and its inverse use finitely many breakpoints. -/
theorem exists_finset_accumFun {x : ℝ} (hx : 0 < x) :
    ∃ S : Finset ℝ, ∀ y, x / 2 < y → ∃ s ∈ S,
      accumFun y = 3/2 * y - s / 2 ∨ accumFun y = 1/2 * y + s / 2 := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < x/4 by linarith)
    (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨insert 0 ((Finset.range (N+1)).image fun n => ((1:ℝ)/2)^n), fun y hy => ?_⟩
  obtain ⟨s, hs, hd⟩ := isCompact_dyadicPoints.exists_infDist_eq_dist ⟨0, mem_insert _ _⟩ y
  refine ⟨s, ?_, ?_⟩
  · rcases hs with rfl | ⟨n, rfl⟩
    · exact Finset.mem_insert_self _ _
    · by_cases hn : n ≤ N
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      · exfalso
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hsmall : ((1:ℝ)/2)^(m+1) < x/4 := lt_of_le_of_lt
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hN
        have h2 := Metric.infDist_le_dist_of_mem (x := y)
          (show ((1:ℝ)/2)^m ∈ dyadicPoints from mem_insert_of_mem _ (mem_range_self m))
        have hpos : (0:ℝ) < (1/2)^m := by positivity
        rw [hd, Real.dist_eq, Real.dist_eq] at h2
        simp only [pow_succ] at hsmall h2
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h2
        linarith
  · rw [Real.dist_eq] at hd
    rcases le_total s y with h | h
    · left; rw [accumFun, hd, abs_of_nonneg (by linarith)]; ring
    · right; rw [accumFun, hd, abs_of_nonpos (by linarith)]; ring

end PL
