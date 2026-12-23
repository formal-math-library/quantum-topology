/-
The functions `t + c χ(t)` as framed functions on a box.
-/
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Published5.FramedFunction
import Canon.Lemmas.Published5.GraphFamily
import Canon.Tangle.Higher.Framing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Functions that slide the height

The height of a box can be changed by `c χ`, where `χ` is a function of the height with compact
support, without critical points.

## Main definitions

* `Published5.boxEquiv`: the space `ℝ^(m+1)`, as the space `ℝ^0 × ℝ^(m+1)` that contains the boxes.
* `Published5.cubeBord`, `Published5.intervalBord`: a cube and an interval as bordisms.

## Main results

* `Published5.exists_bump`: a smooth function with compact support that changes slowly.
* `Published5.exists_framedFunction_slide`: the function `x_m + c(x_0, …, x_(m-1)) χ(x_m)` as a
  framed function.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

/-- A smooth function that vanishes for `|t| ≥ 1`, is not zero at `0`, is at most `1`, and changes
slowly. -/
theorem exists_bump : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, |deriv χ t| < 1) ∧ χ 0 ≠ 0 ∧
    (∀ t, 1 ≤ |t| → χ t = 0) ∧ ∀ t, |χ t| ≤ 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h1 : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    (h1.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨fun t => (C + 1)⁻¹ * f t, contDiff_const.mul h1, fun t => ?_, ?_, fun t ht => ?_,
    fun t => ?_⟩
  · rw [deriv_const_mul _ (h1.differentiable (by simp) t), abs_mul, abs_inv,
      abs_of_pos (by positivity : 0 < C + 1), inv_mul_lt_iff₀ (by positivity), mul_one]
    exact (hC t).trans_lt (lt_add_one C)
  · refine mul_ne_zero (inv_ne_zero (by positivity)) ?_
    rw [f.one_of_mem_closedBall (by simp [f])]
    exact one_ne_zero
  · exact mul_eq_zero_of_right _ (f.zero_of_le_dist (by simpa [f] using ht))
  · rw [abs_of_nonneg (mul_nonneg (by positivity) f.nonneg)]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ (le_add_of_nonneg_left hC0)) f.nonneg f.le_one

section Slide

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, |deriv χ t| < 1)

include hχ hχ'

theorem hasDerivAt_slide {c : ℝ} (hc : |c| ≤ 1) (t : ℝ) :
    HasDerivAt (fun t => t + c * χ t) (1 + c * deriv χ t) t ∧ 0 < 1 + c * deriv χ t := by
  refine ⟨(hasDerivAt_id t).add (((hχ.differentiable (by simp) t).hasDerivAt).const_mul c), ?_⟩
  have h := neg_abs_le (c * deriv χ t)
  rw [abs_mul] at h
  nlinarith [abs_nonneg (deriv χ t), hχ' t, abs_nonneg c]

theorem strictMono_slide {c : ℝ} (hc : |c| ≤ 1) : StrictMono fun t => t + c * χ t :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_slide hχ hχ' hc t).1.deriv]
    exact (hasDerivAt_slide hχ hχ' hc t).2

/-- The function `x_m + c(x_0, …, x_(m-1)) χ(x_m)` as a framed function on `ℝ^(m+1)`, without
critical points. -/
theorem exists_framedFunction_slide {m : ℕ} {c : (Fin m → ℝ) → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ y, |c y| ≤ 1) : ∃ G : FramedFunction (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))),
      (∀ x, G.toFun x = x (Fin.last m) + c (fun i => x i.castSucc) * χ (x (Fin.last m))) ∧
        ∀ x, IsRegularPoint (𝓡 (m + 1)) 𝓘(ℝ) G.toFun x := by
  let p (i : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj i
  let g : C^∞⟮𝓡 (m + 1), EuclideanSpace ℝ (Fin (m + 1)); 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => x (Fin.last m) + c (fun i => x i.castSucc) * χ (x (Fin.last m)),
      ((p (Fin.last m)).contDiff.add ((hc.comp (contDiff_pi.2 fun i => (p i.castSucc).contDiff)).mul
        (hχ.comp (p (Fin.last m)).contDiff))).contMDiff⟩
  have h1 : ∀ x, IsRegularPoint (𝓡 (m + 1)) 𝓘(ℝ) g x := fun x => by
    have hg := g.contMDiff.contDiff.differentiable (by simp) x
    rw [isRegularPoint_iff_fderiv_ne_zero hg]
    intro h
    -- the derivative in the direction of the last coordinate
    let v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
    have h2 : HasDerivAt (fun t : ℝ => g (x + t • v)) 0 0 := by
      have h3 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h4 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero, ← h]
        exact hg.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h3
    have h3 := hasDerivAt_slide hχ hχ' (hc' fun i => x i.castSucc) (x (Fin.last m) + 0)
    have h4 := h3.1.comp_const_add (x (Fin.last m)) 0
    have h5 : (fun t : ℝ => g (x + t • v)) = fun t => x (Fin.last m) + t +
        c (fun i => x i.castSucc) * χ (x (Fin.last m) + t) := funext fun t => by
      have h6 : ∀ i : Fin m, (x + t • v) i.castSucc = x i.castSucc := fun i => by
        simp [v, i.castSucc_ne_last]
      have h7 : (x + t • v) (Fin.last m) = x (Fin.last m) + t := by simp [v]
      change (x + t • v) (Fin.last m) + c (fun i => (x + t • v) i.castSucc) *
        χ ((x + t • v) (Fin.last m)) = _
      simp only [h6, h7]
    exact h3.2.ne (h2.unique (h5 ▸ h4))
  exact ⟨⟨g, fun x => Or.inl (h1 x), fun x hx => (hx (h1 x)).elim, fun x hx => (hx (h1 x)).elim⟩,
    fun _ => rfl, h1⟩

end Slide

/-- The space `ℝ^(m+1)`, as the space `ℝ^0 × ℝ^(m+1)` that contains the boxes. -/
def boxEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.emptySum (Fin 0) (Fin (m + 1))).symm

theorem boxEquiv_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    boxEquiv m x (Sum.inr i) = x i := rfl

theorem isSmoothEmbedding_boxEquiv (m : ℕ) : IsSmoothEmbedding (𝓡 (m + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 1))) ∞ (boxEquiv m) :=
  isSmoothEmbedding_of_section (π := (boxEquiv m).symm.toContinuousLinearEquiv)
    (boxEquiv m).contDiff (boxEquiv m).symm_apply_apply

section Cube

open HigherBord HigherTangle

/-- The cube with coordinates from `-2` to `2`, cut over `[-2, -1]` and `[1, 2]` in every
direction. -/
def cubeBord (d l : ℕ) : PBordSimplex 0 (d + 1) (d + 1) (fun _ => 1) l :=
  PBordSimplex.box fun _ => IntSimplex.constPair l (-2) (-1) 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The interval from `-2` to `2`, cut over `[-2, -1]` and `[1, 2]`. -/
abbrev intervalBord (l : ℕ) : PBordSimplex 0 1 (0 + 1) (fun _ => 1) l := cubeBord 0 l

variable {d l : ℕ} {s : ExtSimplex l} {b : EuclideanSpace ℝ (Fin 0 ⊕ Fin (d + 1))}

theorem mem_fibre_cubeBord :
    b ∈ fibre (cubeBord d l).M s ↔ ∀ i, b (Sum.inr i) ∈ Ioo (-2) 2 := Iff.rfl

/-- The cube is an open part of `ℝ^(d+1)`. -/
theorem eventually_mem_fibre_cubeBord (hb : b ∈ fibre (cubeBord d l).M s) :
    ∀ᶠ u in 𝓝 b, u ∈ fibre (cubeBord d l).M s ↔ u ∈ range (boxEquiv d) := by
  have h : ∀ᶠ u in 𝓝 b, ∀ i, u (Sum.inr i) ∈ Ioo (-2) 2 := eventually_all.2 fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i : Fin 0 ⊕ Fin (d + 1))).continuous.continuousAt
      |>.preimage_mem_nhds (Ioo_mem_nhds (hb i).1 (hb i).2)
  filter_upwards [h] with u hu using iff_of_true hu ((boxEquiv d).surjective u)

end Cube

end Published5
