/-
Clocks that stop, and functions on the product of the line with a three-manifold in a new time.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Clocks that stop

A function of the time becomes constant at late times if its clock stops. This changes the
derivatives of the function by bounded factors, for clocks that stop at any time.

## Main results

* `SeibergWitten.VortexSurface.exists_clock`: the clocks.
* `SeibergWitten.VortexSurface.exists_abs_pathDerivs_comp_le`: functions after a change of time.
-/

open Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Continuous functions that are constant off an interval are bounded. -/
private theorem exists_abs_le {F : ℝ → ℝ} (hF : Continuous F) {c : ℝ} (h0 : ∀ x < 0, F x = 0)
    (h1 : ∀ x, 1 < x → F x = c) : ∃ K, 0 ≤ K ∧ ∀ x, |F x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hF.continuousOn
  refine ⟨|K| + |c|, by positivity, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · rw [h0 x hx, abs_zero]
    positivity
  rcases lt_or_ge 1 x with hx' | hx'
  · rw [h1 x hx']
    exact le_add_of_nonneg_left (abs_nonneg K)
  · exact ((hK x ⟨hx, hx'⟩).trans (le_abs_self K)).trans (le_add_of_nonneg_right (abs_nonneg c))

/-- **A clock that stops** at the times `R` and `-R`. -/
theorem exists_clock : ∃ K : ℝ, ∀ R : ℝ, 0 ≤ R →
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ R → ψ t = t) ∧
      (∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t, R ≤ ς * t → R ≤ ς * ψ t ∧ ς * ψ t ≤ ς * t ∧
        (R + 1 ≤ ς * t → ς * ψ t = R)) ∧ ∀ t, |deriv ψ t - 1| ≤ K ∧ |deriv (deriv ψ) t| ≤ K := by
  set w : ℝ → ℝ := fun x => x * Real.smoothTransition x
  have hw : ContDiff ℝ ∞ w := contDiff_id.mul Real.smoothTransition.contDiff
  have hw' := (contDiff_infty_iff_deriv.1 hw).2
  have hw0 (x : ℝ) (hx : x ≤ 0) : w x = 0 := by
    simp [w, Real.smoothTransition.zero_of_nonpos hx]
  have hw1 (x : ℝ) (hx : 1 ≤ x) : w x = x := by
    simp [w, Real.smoothTransition.one_of_one_le hx]
  have hw2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ w x ∧ w x ≤ x :=
    ⟨mul_nonneg hx (Real.smoothTransition.nonneg x),
      mul_le_of_le_one_right hx (Real.smoothTransition.le_one x)⟩
  have hd0 (x : ℝ) (hx : x < 0) : deriv w x = 0 := by
    refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const x (0 : ℝ))
    filter_upwards [Iio_mem_nhds hx] with z hz using hw0 z hz.le
  have hd1 (x : ℝ) (hx : 1 < x) : deriv w x = 1 := by
    refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_id x)
    filter_upwards [Ioi_mem_nhds hx] with z hz using hw1 z hz.le
  obtain ⟨K₁, hK₁, h1⟩ := exists_abs_le hw'.continuous hd0 hd1
  obtain ⟨K₂, hK₂, h2⟩ := exists_abs_le ((contDiff_infty_iff_deriv.1 hw').2).continuous (c := 0)
    (fun x hx => by
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const x (0 : ℝ))
      filter_upwards [Iio_mem_nhds hx] with z hz using hd0 z hz)
    fun x hx => by
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const x (1 : ℝ))
      filter_upwards [Ioi_mem_nhds hx] with z hz using hd1 z hz
  refine ⟨2 * K₁ + 2 * K₂, fun R hR => ⟨fun t => t - w (t - R) + w (-t - R), ?_, fun t ht => ?_,
    fun ς hς t ht => ?_, fun t => ?_⟩⟩
  · exact (contDiff_id.sub (hw.comp (contDiff_id.sub contDiff_const))).add
      (hw.comp (contDiff_id.neg.sub contDiff_const))
  · rw [abs_le] at ht
    simp only [hw0 (t - R) (by linarith), hw0 (-t - R) (by linarith), sub_zero, add_zero]
  · rcases hς with rfl | rfl
    · have h3 := hw2 (t - R) (by linarith)
      simp only [one_mul, hw0 (-t - R) (by linarith), add_zero] at ht ⊢
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      rw [hw1 _ (by linarith)]
      ring
    · have h3 := hw2 (-t - R) (by linarith)
      simp only [neg_one_mul, hw0 (t - R) (by linarith), sub_zero] at ht ⊢
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      rw [hw1 _ (by linarith)]
      ring
  · have h3 (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
        HasDerivAt (fun s => f (s - R)) (deriv f (s - R)) s ∧
          HasDerivAt (fun s => f (-s - R)) (-deriv f (-s - R)) s := by
      have h4 (x : ℝ) := (hf.differentiable (by simp) x).hasDerivAt
      exact ⟨((h4 (s - R)).comp s ((hasDerivAt_id s).sub_const R)).congr_deriv (mul_one _),
        ((h4 (-s - R)).comp s ((hasDerivAt_neg s).sub_const R)).congr_deriv (mul_neg_one _)⟩
    have h4 : deriv (fun t => t - w (t - R) + w (-t - R)) =
        fun t => 1 - deriv w (t - R) + -deriv w (-t - R) :=
      funext fun s => (((hasDerivAt_id s).sub (h3 w hw s).1).add (h3 w hw s).2).deriv
    have h5 := ((((h3 _ hw' t).1).const_sub 1).add (h3 _ hw' t).2.neg).deriv
    rw [h4]
    constructor
    · refine (abs_le.2 ?_)
      have := abs_le.1 (h1 (t - R))
      have := abs_le.1 (h1 (-t - R))
      constructor <;> linarith
    · refine (congrArg abs h5).trans_le (abs_le.2 ?_)
      have := abs_le.1 (h2 (t - R))
      have := abs_le.1 (h2 (-t - R))
      constructor <;> linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Products of a function in a new time and a function of the time. -/
private theorem pathDeriv_mul_comp {F : ℝ → Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2) {c ψ : ℝ → ℝ}
    (hc : Differentiable ℝ c) (hψ : Differentiable ℝ ψ) (t : ℝ) (y : Y) :
    pathDeriv e (fun t y => c t * F (ψ t) y) t y (unit 0) = deriv c t * F (ψ t) y +
        c t * (deriv ψ t * pathDeriv e F (ψ t) y (unit 0)) ∧ ∀ k : Fin 3,
      pathDeriv e (fun t y => c t * F (ψ t) y) t y (unit k.succ) =
        c t * pathDeriv e F (ψ t) y (unit k.succ) := by
  obtain ⟨h1, h2⟩ := differentiableAt_and_mdifferentiableAt (hF.mdifferentiableAt (by simp) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => F p.1 p.2) (ψ t, y))
  constructor
  · have h3 := (hc t).hasDerivAt.mul (h1.hasDerivAt.comp t (hψ t).hasDerivAt)
    rw [pathDeriv_unit_zero, pathDeriv_unit_zero]
    refine h3.deriv.trans ?_
    simp only [Function.comp_apply]
    ring
  · intro k
    rw [pathDeriv_unit_succ, pathDeriv_unit_succ]
    exact frameDeriv_clm_apply e k (.mul ℝ ℝ (c t)) h2

/-- **Functions after a change of time**: the gradient, and bounds up to the second order. -/
theorem exists_abs_pathDerivs_comp_le [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθl : ∀ l : List (Fin 4), ∃ C, ∀ t y, |pathDerivs e θ l t y| ≤ C) (K : ℝ) :
    ∃ C, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ t, |deriv ψ t - 1| ≤ K ∧ |deriv (deriv ψ) t| ≤ K) →
      ∀ t y, pathGradient e (fun t => θ (ψ t)) t y = pathGradient e θ (ψ t) y +
        (((deriv ψ t - 1) * deriv (fun s => θ s y) (ψ t) : ℝ) : ℍ[ℝ]) ∧
        ∀ l : List (Fin 4), l.length ≤ 2 → |pathDerivs e (fun t => θ (ψ t)) l t y| ≤ C := by
  choose C hC using hθl
  have hB (l : List (Fin 4)) (t : ℝ) (y : Y) : |pathDerivs e θ l t y| ≤ |C l| :=
    (hC l t y).trans (le_abs_self _)
  set B := |C []| + ∑ j, (|C [j]| + ∑ k, |C [k, j]|)
  have hB0 : |C []| ≤ B := le_add_of_nonneg_right (by positivity)
  have hB1 (j : Fin 4) : |C [j]| + ∑ k, |C [k, j]| ≤ B :=
    (Finset.single_le_sum (f := fun j => |C [j]| + ∑ k, |C [k, j]|) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hB2 (k j : Fin 4) : |C [k, j]| ≤ ∑ k, |C [k, j]| :=
    Finset.single_le_sum (f := fun k => |C [k, j]|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  refine ⟨(1 + |K|) ^ 2 * B, fun ψ hψ hψK t y => ?_⟩
  have hψ1 := hψ.differentiable (by simp)
  have hψ2 := (contDiff_infty_iff_deriv.1 hψ).2.differentiable (by simp)
  -- the first derivatives
  set c : Fin 4 → ℝ → ℝ := Fin.cons (deriv ψ) fun _ _ => 1
  have h1 (j : Fin 4) : (fun t y => pathDeriv e (fun t => θ (ψ t)) t y (unit j)) =
      fun t y => c j t * pathDerivs e θ [j] (ψ t) y := by
    funext t y
    have h2 := pathDeriv_mul_comp (e := e) hθ (differentiable_const (1 : ℝ)) hψ1 t y
    simp only [one_mul, deriv_const, zero_mul, zero_add] at h2
    refine Fin.cases h2.1 (fun k => ?_) j
    exact (h2.2 k).trans (one_mul _).symm
  have hK (t : ℝ) : |deriv ψ t| ≤ 1 + |K| := by
    have h2 := (hψK t).1.trans (le_abs_self K)
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  have hc (j : Fin 4) : Differentiable ℝ (c j) ∧ |c j t| ≤ 1 + |K| ∧ |deriv (c j) t| ≤ |K| := by
    refine Fin.cases ⟨hψ2, hK t, (hψK t).2.trans (le_abs_self K)⟩ (fun k => ?_) j
    refine ⟨differentiable_const _, ?_, ?_⟩
    · exact abs_one.trans_le (le_add_of_nonneg_right (abs_nonneg K))
    · exact (congrArg abs (deriv_const t (1 : ℝ))).trans_le (by simp)
  have hK1 : 1 ≤ 1 + |K| := le_add_of_nonneg_right (abs_nonneg K)
  refine ⟨?_, fun l hl => ?_⟩
  · have h2 (x : ℝ) : (x : ℍ[ℝ]) = x • unit 0 := by
      rw [show unit 0 = ((1 : ℝ) : ℍ[ℝ]) from Quaternion.coe_one.symm, Quaternion.smul_coe, mul_one]
    have h3 (j : Fin 4) : pathDeriv e (fun t => θ (ψ t)) t y (unit j) =
        c j t * pathDeriv e θ (ψ t) y (unit j) := congrFun (congrFun (h1 j) t) y
    rw [h2, ← pathDeriv_unit_zero (e := e), pathGradient, pathGradient, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [h3]
    rw [show c 0 t = deriv ψ t from rfl, show c 1 t = 1 from rfl, show c 2 t = 1 from rfl,
      show c 3 t = 1 from rfl]
    module
  · match l with
    | [] => exact (hB [] (ψ t) y).trans (hB0.trans (le_mul_of_one_le_left
        ((abs_nonneg _).trans hB0) (one_le_pow₀ hK1)))
    | [j] =>
      refine (congrArg abs (congrFun (congrFun (h1 j) t) y)).trans_le ?_
      rw [abs_mul]
      refine mul_le_mul ((hc j).2.1.trans (le_self_pow₀ hK1 two_ne_zero)) ((hB _ _ _).trans
        ((le_add_of_nonneg_right (by positivity)).trans (hB1 j))) (abs_nonneg _) (by positivity)
    | [k, j] =>
      obtain ⟨h2, h3, h4⟩ := hc j
      obtain ⟨h5, h6⟩ := pathDeriv_mul_comp (e := e) (F := pathDerivs e θ [j])
        (contMDiff_pathDeriv he hθ (unit j)) h2 hψ1 t y
      rw [pathDerivs, show pathDerivs e (fun t => θ (ψ t)) [j] = _ from h1 j]
      have h7 : |C [j]| + |C [k, j]| ≤ B := (add_le_add le_rfl (hB2 k j)).trans (hB1 j)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 (by positivity))
      revert h7
      refine Fin.cases (fun _ => ?_) (fun k _ => ?_) k
      · refine (congrArg abs h5).trans_le ((abs_add_le _ _).trans ?_)
        have h7 := mul_le_mul h4 (hB [j] (ψ t) y) (abs_nonneg _) (abs_nonneg K)
        have h8 := mul_le_mul h3 (mul_le_mul (hK t) (hB [0, j] (ψ t) y) (abs_nonneg _)
          (by positivity)) (by positivity) (by positivity)
        have h9 : |K| * |C [j]| ≤ (1 + |K|) ^ 2 * |C [j]| :=
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg K]) (abs_nonneg _)
        rw [abs_mul, abs_mul, abs_mul]
        refine (add_le_add h7 h8).trans ?_
        linarith
      · refine (congrArg abs (h6 k)).trans_le ?_
        rw [abs_mul]
        exact mul_le_mul (h3.trans (le_self_pow₀ hK1 two_ne_zero)) ((hB [k.succ, j] (ψ t) y).trans
          (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _) (by positivity)

end SeibergWitten.VortexSurface
