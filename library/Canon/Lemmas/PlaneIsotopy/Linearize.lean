import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linearising isotopies of the plane

A smooth map `g` defined near the origin of the plane, fixing the origin, with derivative the
identity there and preserving the two coordinate axes, can be replaced near the origin by the
identity through an isotopy of the plane with small support that preserves the four quadrants:
this is `PlaneIsotopy.exists_linearizing_isotopy`. The isotopy is
`h t x = x + Real.smoothTransition t • χ x • (g x - x)` for a cut-off function `χ` of small
support.

## Main statements

* `PlaneIsotopy.bijective_id_add_of_lipschitzWith`,
  `PlaneIsotopy.exists_equiv_hasFDerivAt_id_add`: the sum of the identity and a contraction of a
  Banach space is a bijection with invertible derivative.
* `PlaneIsotopy.exists_cutoff`: smooth cut-off functions at all scales `ρ` with Lipschitz
  constant `C / ρ`.
* `PlaneIsotopy.exists_cutoff_perturbation`: a smooth map that vanishes at the origin together
  with its derivative becomes, after a cut-off near the origin, a smooth contraction.
* `PlaneIsotopy.exists_linearizing_isotopy`: the linearising isotopy.
-/

open Metric Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace PlaneIsotopy

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- The sum of the identity and a contraction of a complete normed group is a bijection. -/
theorem bijective_id_add_of_lipschitzWith {u : E → E} {K : ℝ≥0} (hK : K < 1)
    (hu : LipschitzWith K u) : Function.Bijective fun x => x + u x := by
  constructor
  · intro x y hxy
    have h1 : x - y = u y - u x := by
      have : x + u x = y + u y := hxy
      rw [sub_eq_sub_iff_add_eq_add]
      rw [this]
      abel
    have h2 : dist x y ≤ K * dist x y := by
      calc dist x y = dist (u y) (u x) := by rw [dist_eq_norm, h1, ← dist_eq_norm]
        _ ≤ K * dist y x := hu.dist_le_mul y x
        _ = K * dist x y := by rw [dist_comm]
    have h3 : dist x y ≤ 0 := by
      have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
      nlinarith [dist_nonneg (x := x) (y := y)]
    exact dist_le_zero.1 h3
  · intro y
    have hT : ContractingWith K fun x => y - u x := by
      refine ⟨hK, ?_⟩
      exact (LipschitzWith.const y).sub hu |>.weaken (by simp)
    refine ⟨ContractingWith.fixedPoint _ hT, ?_⟩
    have h1 : y - u (ContractingWith.fixedPoint _ hT) = ContractingWith.fixedPoint _ hT :=
      hT.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.1 h1).symm

variable [NormedSpace ℝ E]

/-- The derivative of the sum of the identity and a differentiable contraction of a Banach space
is invertible at every point. -/
theorem exists_equiv_hasFDerivAt_id_add {u : E → E} {K : ℝ≥0} (hK : K < 1)
    (hu : LipschitzWith K u) (hdu : Differentiable ℝ u) (x : E) :
    ∃ f' : E ≃L[ℝ] E, HasFDerivAt (fun x => x + u x) (f' : E →L[ℝ] E) x := by
  have hA : ‖fderiv ℝ u x‖ < 1 := by
    have h1 : ‖fderiv ℝ u x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hu
    have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
    linarith
  have hA' : ‖-fderiv ℝ u x‖ < 1 := by rwa [norm_neg]
  refine ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ u x) hA'), ?_⟩
  have hcoe : ((ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ u x) hA') : E ≃L[ℝ] E) :
      E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ u x := by
    ext v
    simp [ContinuousLinearEquiv.ofUnit, Units.val_oneSub]
  rw [hcoe]
  exact (hasFDerivAt_id x).add (hdu x).hasFDerivAt

end Contraction

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of a Lipschitz cut-off function vanishing outside `B` with a map that is bounded
and Lipschitz on `B` is Lipschitz: a bound for the increments. -/
theorem norm_cutoff_smul_sub_le {χ : E → ℝ} {φ : E → E} {B : Set E} {L M ε : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hχ_lip : ∀ x y, |χ x - χ y| ≤ L * ‖x - y‖) (hχ_le : ∀ x, |χ x| ≤ 1)
    (hχ_zero : ∀ x, x ∉ B → χ x = 0) (hφ_norm : ∀ x ∈ B, ‖φ x‖ ≤ M)
    (hφ_lip : ∀ x ∈ B, ∀ y ∈ B, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (x y : E) :
    ‖χ x • φ x - χ y • φ y‖ ≤ (L * M + ε) * ‖x - y‖ := by
  have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · have e : χ x • φ x - χ y • φ y = (χ x - χ y) • φ x + χ y • (φ x - φ y) := by
        rw [sub_smul, smul_sub]
        abel
      rw [e]
      calc ‖(χ x - χ y) • φ x + χ y • (φ x - φ y)‖
          ≤ ‖(χ x - χ y) • φ x‖ + ‖χ y • (φ x - φ y)‖ := norm_add_le _ _
        _ = |χ x - χ y| * ‖φ x‖ + |χ y| * ‖φ x - φ y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (L * ‖x - y‖) * M + 1 * (ε * ‖x - y‖) := by
          gcongr
          · exact hχ_lip x y
          · exact hφ_norm x hx
          · exact hχ_le y
          · exact hφ_lip x hx y hy
        _ = (L * M + ε) * ‖x - y‖ := by ring
    · rw [hχ_zero y hy, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      have h1 : |χ x| ≤ L * ‖x - y‖ := by
        have := hχ_lip x y
        rwa [hχ_zero y hy, sub_zero] at this
      calc |χ x| * ‖φ x‖ ≤ (L * ‖x - y‖) * M := by
            gcongr
            exact hφ_norm x hx
        _ ≤ (L * M + ε) * ‖x - y‖ := by nlinarith
  · by_cases hy : y ∈ B
    · rw [hχ_zero x hx, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      have h1 : |χ y| ≤ L * ‖x - y‖ := by
        have := hχ_lip x y
        rwa [hχ_zero x hx, zero_sub, abs_neg] at this
      calc |χ y| * ‖φ y‖ ≤ (L * ‖x - y‖) * M := by
            gcongr
            exact hφ_norm y hy
        _ ≤ (L * M + ε) * ‖x - y‖ := by nlinarith
    · rw [hχ_zero x hx, hχ_zero y hy, zero_smul, zero_smul, sub_zero, norm_zero]
      positivity

/-- The product of a smooth cut-off function vanishing outside a closed set `B` with a map that
is smooth on an open set containing `B` is smooth. -/
theorem contDiff_cutoff_smul {χ : E → ℝ} {φ : E → E} {U B : Set E} (hU : IsOpen U)
    (hB : IsClosed B) (hBU : B ⊆ U) (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ_zero : ∀ x, x ∉ B → χ x = 0) : ContDiff ℝ ∞ (fun x => χ x • φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffOn.smul hφ).contDiffAt (hU.mem_nhds hx)
  · have hxB : x ∉ B := fun h => hx (hBU h)
    have hev : (fun x => χ x • φ x) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
      rw [hχ_zero y hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Cutoff

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth cut-off functions at all scales with a uniform Lipschitz bound: there is a constant
`C` such that for every `ρ > 0` there is a smooth function with values in `[0, 1]` that is `1`
on the closed ball of radius `ρ`, vanishes outside the closed ball of radius `2 * ρ`, and is
Lipschitz with constant `C / ρ`. -/
theorem exists_cutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ (∀ x ∈ closedBall (0 : E) ρ, χ x = 1) ∧
      (∀ x, x ∉ closedBall (0 : E) (2 * ρ) → χ x = 0) ∧
      ∀ x y, |χ x - χ y| ≤ C / ρ * ‖x - y‖ := by
  let χ₁ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) χ₁.hasCompactSupport
    (χ₁.contDiff (n := 1)) one_ne_zero
  refine ⟨C, C.coe_nonneg, fun ρ hρ => ⟨fun x => χ₁ (ρ⁻¹ • x), ?_, fun x => χ₁.nonneg,
    fun x => χ₁.le_one, fun x hx => ?_, fun x hx => ?_, fun x y => ?_⟩⟩
  · exact (χ₁.contDiff (n := ⊤)).comp (contDiff_id.const_smul ρ⁻¹)
  · apply χ₁.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    show ρ⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hρ]
    linarith
  · apply χ₁.zero_of_le_dist
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    show 2 ≤ ρ⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hρ]
    linarith
  · have h1 := hC.dist_le_mul (ρ⁻¹ • x) (ρ⁻¹ • y)
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ)] at h1
    calc |χ₁ (ρ⁻¹ • x) - χ₁ (ρ⁻¹ • y)| ≤ C * (ρ⁻¹ * ‖x - y‖) := h1
      _ = C / ρ * ‖x - y‖ := by ring

/-- A map `φ` that is smooth near the origin and vanishes there together with its derivative can
be cut off to a globally defined smooth contraction: there are a radius `ρ` and a cut-off
function `χ`, equal to `1` on the ball of radius `ρ` and to `0` outside the ball of radius
`2 * ρ`, such that `χ • φ` is smooth and Lipschitz with constant `1 / 2`. Moreover `φ` itself is
Lipschitz with constant `1 / 2` on the ball of radius `2 * ρ`. -/
theorem exists_cutoff_perturbation {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {φ : E → E}
    (hφ : ContDiffOn ℝ ∞ φ U) (hφ0 : φ 0 = 0) (hφ' : HasFDerivAt φ (0 : E →L[ℝ] E) 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ R ∧ closedBall (0 : E) (2 * ρ) ⊆ U ∧
      (∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
        ‖φ x - φ y‖ ≤ 1 / 2 * ‖x - y‖) ∧
      ∃ χ : E → ℝ, (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x ∈ closedBall (0 : E) ρ, χ x = 1) ∧
        (∀ x, x ∉ closedBall (0 : E) (2 * ρ) → χ x = 0) ∧
        ContDiff ℝ ∞ (fun x => χ x • φ x) ∧ LipschitzWith (1 / 2) (fun x => χ x • φ x) := by
  obtain ⟨C, hC0, hC⟩ := exists_cutoff E
  set ε : ℝ := 1 / (2 * (2 * C + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε_def]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hεK : 2 * C * ε + ε = 1 / 2 := by
    rw [hε_def]
    field_simp
  have hcont : ContinuousAt (fderiv ℝ φ) 0 :=
    (hφ.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0)
  have hfd0 : fderiv ℝ φ 0 = 0 := hφ'.fderiv
  have hev : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ φ x‖ < ε ∧ x ∈ U := by
    have h2 : ‖fderiv ℝ φ 0‖ < ε := by rw [hfd0, norm_zero]; exact hε
    exact (hcont.norm.eventually_lt continuousAt_const h2).and (hU.mem_nhds h0)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ : ℝ := min δ R / 4 with hρ_def
  have hmin : 0 < min δ R := lt_min hδ hR
  have hρ : 0 < ρ := by positivity
  have hρδ : 2 * ρ < δ := by
    have := min_le_left δ R
    rw [hρ_def]
    linarith
  have hρR : 2 * ρ ≤ R := by
    have := min_le_right δ R
    rw [hρ_def]
    linarith
  have hB : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖fderiv ℝ φ x‖ ≤ ε ∧ x ∈ U := by
    intro x hx
    have hx' : x ∈ ball (0 : E) δ := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.1 hx).trans_lt hρδ
    exact ⟨(hδsub x hx').1.le, (hδsub x hx').2⟩
  have hBU : closedBall (0 : E) (2 * ρ) ⊆ U := fun x hx => (hB x hx).2
  have hlip : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖φ x - φ y‖ ≤ ε * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : E) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hφ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hBU hz)))
      (fun z hz => (hB z hz).1) hy hx
  have hnorm : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖φ x‖ ≤ 2 * ρ * ε := by
    intro x hx
    have h1 := hlip x hx 0 (mem_closedBall_self (by positivity))
    rw [hφ0, sub_zero, sub_zero] at h1
    have hx' : ‖x‖ ≤ 2 * ρ := mem_closedBall_zero_iff.1 hx
    nlinarith
  obtain ⟨χ, hχs, hχ0, hχ1, hχin, hχout, hχlip⟩ := hC ρ hρ
  refine ⟨ρ, hρ, hρR, hBU, fun x hx y hy => (hlip x hx y hy).trans (by gcongr), χ, hχ0, hχ1,
    hχin, hχout, ?_, ?_⟩
  · exact contDiff_cutoff_smul hU isClosed_closedBall hBU hχs hφ hχout
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := norm_cutoff_smul_sub_le (L := C / ρ) (M := 2 * ρ * ε) (ε := ε) (by positivity)
      (by positivity) hε.le hχlip (fun x => abs_le.2 ⟨by linarith [hχ0 x], hχ1 x⟩) hχout hnorm
      hlip x y
    have e : C / ρ * (2 * ρ * ε) + ε = 1 / 2 := by
      rw [← hεK]
      field_simp
    rw [e] at h1
    simpa using h1

end InnerProduct

section Plane

/-- Adding to a real number `a` a multiple, with a factor in `[0, 1]`, of a number of absolute
value at most half that of `a` does not change the sign. -/
theorem sign_add_mul_eq {a b c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hb : |b| ≤ 1 / 2 * |a|) :
    SignType.sign (a + c * b) = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h1 : a + c * b < 0 := by
      rw [abs_of_neg ha] at hb
      have hb' := (abs_le.1 hb).2
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 hb'),
        mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 ha.le)]
    rw [sign_neg h1, sign_neg ha]
  · have hb0 : b = 0 := by simpa using hb
    simp [hb0]
  · have h1 : 0 < a + c * b := by
      rw [abs_of_pos ha] at hb
      have hb' := (abs_le.1 hb).1
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 hc1) ha.le]
    rw [sign_pos h1, sign_pos ha]

/-- If a map of Euclidean space is Lipschitz with constant `c` on a ball around the origin and
its `i`-th coordinate vanishes on the hyperplane where the `i`-th coordinate vanishes, then on
the ball its `i`-th coordinate is bounded by `c` times the `i`-th coordinate of the point. -/
theorem abs_apply_le_of_lipschitz_of_axis {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hlip : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ‖φ x - φ y‖ ≤ c * ‖x - y‖)
    (i : Fin n)
    (hax : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, x i = 0 → φ x i = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :
    |φ x i| ≤ c * |x i| := by
  set x' : EuclideanSpace ℝ (Fin n) := x - x i • EuclideanSpace.single i (1 : ℝ) with hx'_def
  have hx'i : x' i = 0 := by
    simp [hx'_def]
  have hsub : x - x' = x i • EuclideanSpace.single i (1 : ℝ) := by
    rw [hx'_def]
    abel
  have hnorm : ‖x - x'‖ = |x i| := by
    rw [hsub, norm_smul, Real.norm_eq_abs]
    simp
  have hx'B : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    refine le_trans ?_ hx
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst hj
      rw [hx'i]
      simp
      positivity
    · have : x' j = x j := by
        simp [hx'_def, hj]
      rw [this]
  have h1 := hlip x hx x' hx'B
  rw [hnorm] at h1
  have h2 : ‖(φ x - φ x') i‖ ≤ ‖φ x - φ x'‖ := PiLp.norm_apply_le (φ x - φ x') i
  rw [PiLp.sub_apply, hax x' hx'B hx'i, sub_zero, Real.norm_eq_abs] at h2
  exact h2.trans h1

/-- **Linearising isotopy.** Let `g` be a smooth map defined on a neighbourhood `U` of the
origin of the plane, with `g 0 = 0`, with derivative the identity at the origin, and preserving
each of the two coordinate axes. Then for every `R > 0` there are a radius `r > 0` and an
isotopy `G` of the plane, written as a diffeomorphism of `ℝ × ℝ²` preserving the time
coordinate, that starts at the identity, is stationary outside the ball of radius `R`, agrees at
time `1` with `g` on the ball of radius `r`, and preserves the sign of each coordinate at all
times. -/
theorem exists_linearizing_isotopy {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiffOn ℝ ∞ g U)
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0)
    (hax : ∀ x ∈ U, ∀ i : Fin 2, x i = 0 → g x i = 0) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2),
        𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ q, (G q).1 = q.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ t, ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, G (t, x) = (t, x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, G (1, x) = (1, g x)) ∧
      ∀ t x, ∀ i : Fin 2, SignType.sign ((G (t, x)).2 i) = SignType.sign (x i) := by
  have hφ : ContDiffOn ℝ ∞ (fun x => g x - x) U := hg.sub contDiffOn_id
  have hφ0 : (fun x : EuclideanSpace ℝ (Fin 2) => g x - x) 0 = 0 := by simp [hg0]
  have hφ' : HasFDerivAt (fun x => g x - x)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have h1 : HasFDerivAt (fun x => g x - x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
      hg'.sub (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2)))
    rwa [sub_self] at h1
  obtain ⟨ρ, hρ, hρR, hBU, hlip, χ, hχ0, hχ1, hχin, hχout, hψs, hψl⟩ :=
    exists_cutoff_perturbation hU h0 hφ hφ0 hφ' hR
  have hs0 : ∀ t, 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg
  have hs1 : ∀ t, Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one
  have hlipt : ∀ t, LipschitzWith (1 / 2)
      (fun x => Real.smoothTransition t • (χ x • (g x - x))) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs0 t),
      ← dist_eq_norm]
    calc Real.smoothTransition t * dist (χ x • (g x - x)) (χ y • (g y - y))
        ≤ 1 * dist (χ x • (g x - x)) (χ y • (g y - y)) := by
          gcongr
          exact hs1 t
      _ = dist (χ x • (g x - x)) (χ y • (g y - y)) := one_mul _
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y := hψl.dist_le_mul x y
  have hK : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hdiff : ∀ t, Differentiable ℝ
      (fun x => Real.smoothTransition t • (χ x • (g x - x))) := fun t =>
    (hψs.differentiable (by simp)).const_smul (Real.smoothTransition t)
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective (E' := EuclideanSpace ℝ (Fin 2))
    (h := fun t x => x + Real.smoothTransition t • (χ x • (g x - x)))
    (contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hψs.comp contDiff_snd)))
    (fun t => bijective_id_add_of_lipschitzWith hK (hlipt t))
    (fun t x => exists_equiv_hasFDerivAt_id_add hK (hlipt t) (hdiff t) x)
  refine ⟨ρ, hρ, G, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩
    rw [hG]
  · intro x
    rw [hG]
    simp [Real.smoothTransition.zero]
  · intro t x hx
    have hx' : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ρ) :=
      fun h => hx (closedBall_subset_closedBall hρR h)
    rw [hG]
    simp [hχout x hx']
  · intro x hx
    rw [hG]
    simp [hχin x hx, Real.smoothTransition.one]
  · intro t x i
    rw [hG]
    show SignType.sign ((x + Real.smoothTransition t • (χ x • (g x - x))) i) =
      SignType.sign (x i)
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ρ)
    · have hb : |(g x - x) i| ≤ 1 / 2 * |x i| :=
        abs_apply_le_of_lipschitz_of_axis (φ := fun x => g x - x) hlip i
          (fun y hy hyi => by simp [hax y (hBU hy) i hyi, hyi]) hx
      have e : (x + Real.smoothTransition t • (χ x • (g x - x))) i =
          x i + (Real.smoothTransition t * χ x) * (g x - x) i := by
        simp [mul_assoc]
      rw [e]
      exact sign_add_mul_eq (mul_nonneg (hs0 t) (hχ0 x)) (mul_le_one₀ (hs1 t) (hχ0 x) (hχ1 x)) hb
    · simp [hχout x hx]

end Plane

end PlaneIsotopy
