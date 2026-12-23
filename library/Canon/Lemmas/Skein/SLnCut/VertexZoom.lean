/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.VertexLinear
import Canon.Lemmas.Skein.SLnCut.FoldPicture
import Canon.Lemmas.Skein.SLnCut.StraightenPath

/-!
# A linear vertex in its two standard positions

In a small box around the vertex straight edges are joined by segments of patches to the two
models: the vertex is pushed across the level along `x`, and the edges are bent to the models as
graphs over `x`.  Along a segment the place along the wall keeps the order of the edges.

## Main definitions

* `Skein.SLnCut.vertexShift`, `Skein.SLnCut.vertexGraph`, `Skein.SLnCut.vertexZoom`: the bent edges.

## Main results

* `Skein.SLnCut.IsLinearVertex.exists_models`: straight edges are joined to the models.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

open WebPicture

variable {n : ℕ} {γ φ P Φ M M' : Fin n → ℝ → Coords} {ρ R r d K σ σ' μ τ : ℝ} {B : Set Coords}
  {z : Coords} {k s t : Fin n → ℝ}

/-- The coordinate across of an edge pushed by `σ` near the vertex. -/
def vertexShift (K σ q : ℝ) : ℝ :=
  q + σ * foldBump K q

/-- The graph `M` over `x` in the box, continued by the line with the slopes `s`, `t`. -/
def vertexGraph (M : Fin n → ℝ → Coords) (s t : Fin n → ℝ) (i : Fin n) (a : ℝ) : Coords :=
  a • !₂[1, s i, t i] + smoothTransition ((8 - a) / 3) • (M i a - a • !₂[1, s i, t i])

/-- The combination with the weight `τ` of a straight edge and the bent one, in the box. -/
def vertexBlend (K σ : ℝ) (M : Fin n → ℝ → Coords) (s t : Fin n → ℝ) (τ : ℝ) (i : Fin n)
    (q : ℝ) : Coords :=
  q • !₂[1, s i, t i] + τ • (vertexGraph M s t i (vertexShift K σ q) - q • !₂[1, s i, t i])

/-- The curves `P` changed with the weight `τ` in the box of the size `μ`. -/
def vertexZoom (K σ : ℝ) (M : Fin n → ℝ → Coords) (k s t : Fin n → ℝ) (μ : ℝ)
    (P : Fin n → ℝ → Coords) (τ : ℝ) (i : Fin n) (u : ℝ) : Coords :=
  P i u + (τ * μ) • (vertexGraph M s t i (vertexShift K σ (k i * u / μ)) -
    (k i * u / μ) • !₂[1, s i, t i])

/-- A graph over `x` which fans out of the point `(σ, 0, 0)` along the wall. -/
structure IsFanGraph (σ : ℝ) (M : Fin n → ℝ → Coords) : Prop where
  /-- The side. -/
  abs_eq : |σ| = 1
  /-- It is smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (M i)
  /-- It is a graph. -/
  apply_zero : ∀ i a, M i a 0 = a
  /-- The fan. -/
  apply_one : ∀ i a, M i a 1 = strandPos n i * fan (a - σ)
  /-- The vertex is at the height `0`. -/
  apply_two : ∀ i, M i σ 2 = 0

/-- The model in front is a fan graph from `(1, 0, 0)`. -/
theorem isFanGraph_vertexFront : IsFanGraph 1 (vertexFront (n := n)) where
  abs_eq := abs_one
  contDiff i := contDiff_euclidean.2 fun l => by
    fin_cases l
    exacts [contDiff_id, contDiff_const.mul (contDiff_fan.comp (contDiff_id.sub contDiff_const)),
      contDiff_const]
  apply_zero _ _ := rfl
  apply_one _ _ := rfl
  apply_two _ := rfl

/-- The model behind is a fan graph from `(-1, 0, 0)`. -/
theorem isFanGraph_vertexBehind : IsFanGraph (-1) (vertexBehind (n := n)) where
  abs_eq := by simp
  contDiff i := contDiff_euclidean.2 fun l => by
    fin_cases l
    exacts [contDiff_id, contDiff_const.mul (contDiff_fan.comp (contDiff_id.add contDiff_const)),
      (contDiff_const.mul (contDiff_fan.comp (contDiff_id.add contDiff_const))).mul
        (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))]
  apply_zero _ _ := rfl
  apply_one i a := by simp [vertexBehind, sub_neg_eq_add]
  apply_two i := by simp [vertexBehind, fan_zero]

/-- The two models agree right of `5/2`. -/
theorem vertexBehind_eq_vertexFront {a : ℝ} (h : 5 / 2 ≤ a) (i : Fin n) :
    vertexBehind i a = vertexFront i a := by
  simp [vertexBehind, vertexFront, fan_of_one_le (show (1 : ℝ) ≤ a - 1 by linarith),
    fan_of_one_le (show (1 : ℝ) ≤ a + 1 by linarith),
    smoothTransition.zero_of_nonpos (show 5 / 2 - a ≤ 0 by linarith)]

/-- A box with three equal sizes is a translated scaling. -/
theorem foldBox_eq_smul (z : Coords) (μ : ℝ) (m : Coords) : foldBox z μ μ μ m = z + μ • m := by
  ext l
  fin_cases l <;> simp [foldBox]

/-- Up to `5` the bent edge is the model. -/
theorem vertexGraph_of_le {a : ℝ} (h : a ≤ 5) (i : Fin n) : vertexGraph M s t i a = M i a := by
  rw [vertexGraph, smoothTransition.one_of_one_le (by linarith), one_smul]
  abel

/-- From `8` on the bent edge is the straight one. -/
theorem vertexGraph_of_ge {a : ℝ} (h : 8 ≤ a) (i : Fin n) :
    vertexGraph M s t i a = a • !₂[1, s i, t i] := by
  rw [vertexGraph, smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

/-- Near the vertex the shift translates by `σ`. -/
theorem vertexShift_of_le (hK : 0 < K) {q : ℝ} (h : |q| ≤ K / 2) : vertexShift K σ q = q + σ := by
  rw [vertexShift, foldBump_eq_one hK h, mul_one]

/-- Far from the vertex the shift does nothing. -/
theorem vertexShift_of_ge (hK : 0 < K) {q : ℝ} (h : 3 / 4 * K ≤ |q|) : vertexShift K σ q = q := by
  rw [vertexShift, foldBump_eq_zero_of_three_quarters hK h, mul_zero, add_zero]

/-- The shift is smooth. -/
theorem contDiff_vertexShift : ContDiff ℝ ∞ (vertexShift K σ) :=
  contDiff_id.add (contDiff_const.mul (contDiff_foldBump K))

namespace IsFanGraph

variable (hM : IsFanGraph σ M)
include hM

/-- A bent edge is smooth. -/
theorem contDiff_vertexGraph (i : Fin n) : ContDiff ℝ ∞ (vertexGraph M s t i) :=
  (contDiff_id.smul contDiff_const).add
    ((smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)).smul
      ((hM.contDiff i).sub (contDiff_id.smul contDiff_const)))

/-- A blended edge is smooth. -/
theorem contDiff_vertexBlend (i : Fin n) : ContDiff ℝ ∞ (vertexBlend K σ M s t τ i) :=
  (contDiff_id.smul contDiff_const).add
    ((((hM.contDiff_vertexGraph i).comp contDiff_vertexShift).sub
      (contDiff_id.smul contDiff_const)).const_smul τ)

/-- A bent edge is a graph over `x`. -/
theorem vertexGraph_apply_zero (i : Fin n) (a : ℝ) : vertexGraph M s t i a 0 = a := by
  simp [vertexGraph, hM.apply_zero]

/-- The `x` coordinate of a blended edge is the shifted parameter. -/
theorem vertexBlend_apply_zero (i : Fin n) (q : ℝ) :
    vertexBlend K σ M s t τ i q 0 = q + τ * (σ * foldBump K q) := by
  simp [vertexBlend, hM.vertexGraph_apply_zero, vertexShift]

/-- Near the vertex the blend interpolates the straight edge and the model. -/
theorem vertexBlend_of_le (hK : 24 ≤ K) {q : ℝ} (h : |q| ≤ 4) (i : Fin n) :
    vertexBlend K σ M s t τ i q = (1 - τ) • q • !₂[1, s i, t i] + τ • M i (q + σ) := by
  rw [vertexBlend, vertexShift_of_le (by linarith) (by linarith),
    vertexGraph_of_le (by linarith [le_abs_self q, le_abs_self σ, hM.abs_eq])]
  module

/-- The position along the wall of a blended edge, for non-negative parameters. -/
theorem vertexBlend_apply_one (hK : 24 ≤ K) {q : ℝ} (hq : 0 ≤ q) (i : Fin n) :
    vertexBlend K σ M s t τ i q 1 =
      ((1 - τ) * q + τ * (1 - smoothTransition ((8 - vertexShift K σ q) / 3)) *
        vertexShift K σ q) * s i +
      τ * smoothTransition ((8 - vertexShift K σ q) / 3) * fan q * strandPos n i := by
  have hθ : smoothTransition ((8 - vertexShift K σ q) / 3) * fan (vertexShift K σ q - σ) =
      smoothTransition ((8 - vertexShift K σ q) / 3) * fan q := by
    rcases le_or_gt q 12 with h | h
    · rw [vertexShift_of_le (by linarith) (by rw [abs_of_nonneg hq]; linarith),
        add_sub_cancel_right]
    · rw [smoothTransition.zero_of_nonpos, zero_mul, zero_mul]
      have h1 : |σ * foldBump K q| ≤ 1 := by
        rw [abs_mul, hM.abs_eq, one_mul, abs_of_nonneg (foldBump_mem K q).1]
        exact (foldBump_mem K q).2
      linarith [(abs_le.1 h1).1, show vertexShift K σ q = q + σ * foldBump K q from rfl]
  simp [vertexBlend, vertexGraph, hM.apply_one]
  linear_combination τ * strandPos n i * hθ

/-- Along a segment the place along the wall keeps the order of the edges. -/
theorem vertexBlend_one_lt (hK : 24 ≤ K) (hs : StrictMono s) (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ}
    (hq : 0 < q) {i j : Fin n} (hij : i < j) :
    vertexBlend K σ M s t τ i q 1 < vertexBlend K σ M s t τ j q 1 := by
  rw [hM.vertexBlend_apply_one hK hq.le, hM.vertexBlend_apply_one hK hq.le]
  set a := vertexShift K σ q
  set θ := smoothTransition ((8 - a) / 3)
  have hθ0 := smoothTransition.nonneg ((8 - a) / 3)
  have hθ1 := smoothTransition.le_one ((8 - a) / 3)
  have ha : 0 ≤ (1 - θ) * a := by
    rcases le_or_gt a 5 with h | h
    · rw [show θ = 1 from smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.2 hθ1) (by linarith)
  have hs' := hs hij
  have hp := strandPos_lt hij
  have h1 : 0 ≤ (1 - τ) * q := mul_nonneg (sub_nonneg.2 hτ.2) hq.le
  have h2 : 0 ≤ τ * (1 - θ) * a := by rw [mul_assoc]; exact mul_nonneg hτ.1 ha
  have h3 : 0 ≤ τ * θ * fan q := mul_nonneg (mul_nonneg hτ.1 hθ0) (fan_pos hq).le
  have hne : 0 < (1 - τ) * q + τ * (1 - θ) * a ∨ 0 < τ * θ * fan q := by
    rcases hτ.2.eq_or_lt with rfl | hτ1
    · rcases le_or_gt a 5 with h | h
      · refine .inr ?_
        rw [show θ = 1 from smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
        exact fan_pos hq
      · rcases hθ1.eq_or_lt with h' | h'
        · refine .inr ?_
          rw [show θ = 1 from h', one_mul, one_mul]
          exact fan_pos hq
        · exact .inl (by nlinarith)
    · exact .inl (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hτ1) hq) h2)
  rcases hne with h | h <;>
    nlinarith [mul_le_mul_of_nonneg_left hs'.le (add_nonneg h1 h2),
      mul_le_mul_of_nonneg_left hp.le h3, mul_lt_mul_of_pos_left hs' h, mul_lt_mul_of_pos_left hp h]

/-- At the vertex the slopes along the wall are apart. -/
theorem hasDerivAt_vertexBlend_one (hK : 24 ≤ K) (i : Fin n) :
    HasDerivAt (fun q => vertexBlend K σ M s t τ i q 1) ((1 - τ) * s i + τ * strandPos n i) 0 := by
  have hev : (fun q => vertexBlend K σ M s t τ i q 1) =ᶠ[𝓝 (0 : ℝ)]
      fun q => (1 - τ) * (q * s i) + τ * (strandPos n i * fan q) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 4 by norm_num)] with q hq
    rw [hM.vertexBlend_of_le hK (by simpa using hq)]
    simp [hM.apply_one]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const (s i)).const_mul (1 - τ)).add
    ((hasDerivAt_fan_zero.const_mul (strandPos n i)).const_mul τ)).congr_deriv (by simp)

/-- With a flat bump the coordinate across increases. -/
theorem deriv_vertexBlend_zero_pos (hK' : ∀ q, |deriv (foldBump K) q| < 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (i : Fin n) (q : ℝ) : 0 < deriv (vertexBlend K σ M s t τ i) q 0 := by
  have h1 : HasDerivAt (fun q => vertexBlend K σ M s t τ i q 0)
      (deriv (vertexBlend K σ M s t τ i) q 0) q :=
    hasDerivAt_apply ((hM.contDiff_vertexBlend i).differentiable (by simp) q).hasDerivAt 0
  have h2 : HasDerivAt (fun q => vertexBlend K σ M s t τ i q 0)
      (1 + τ * (σ * deriv (foldBump K) q)) q := by
    simp only [hM.vertexBlend_apply_zero]
    exact (hasDerivAt_id q).add
      ((((contDiff_foldBump K).differentiable (by simp) q).hasDerivAt.const_mul σ).const_mul τ)
  rw [h1.unique h2]
  have h3 : |τ * (σ * deriv (foldBump K) q)| < 1 := by
    rw [abs_mul, abs_mul, hM.abs_eq, one_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt (hK' q)
  linarith [(abs_lt.1 h3).1]

/-- For a gentle shift the `x` coordinate of a blended edge increases. -/
theorem strictMono_vertexBlend_zero (hK' : ∀ q, |deriv (foldBump K) q| < 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin n) : StrictMono fun q => vertexBlend K σ M s t τ i q 0 :=
  strictMono_of_deriv_pos fun q => by
    rw [(hasDerivAt_apply
      ((hM.contDiff_vertexBlend i).differentiable (by simp) q).hasDerivAt 0).deriv]
    exact hM.deriv_vertexBlend_zero_pos hK' hτ i q

end IsFanGraph

/-- Convex combinations with equal weights keep strict inequalities. -/
theorem vertexWeights_lt {a a' b b' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : a < a') (hb : b < b') :
    (1 - τ) * a + τ * b < (1 - τ) * a' + τ * b' := by
  rcases hτ.2.eq_or_lt with rfl | h
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left ha (sub_pos.2 h), mul_le_mul_of_nonneg_left hb.le hτ.1]

/-- The sizes of a box at a linear vertex. -/
structure IsVertexScale (r K μ : ℝ) : Prop where
  /-- The box has a size. -/
  width_pos : 0 < μ
  /-- The bump is wide. -/
  bump_le : 24 ≤ K
  /-- And flat. -/
  bump_flat : ∀ q, |deriv (foldBump K) q| < 1
  /-- The changes are in the straight parts. -/
  le_radius : K * μ ≤ r

/-- Outside the small box the curves are unchanged. -/
theorem IsVertexScale.vertexZoom_of_ge (hS : IsVertexScale r K μ) {i : Fin n}
    {u : ℝ} (h : 3 / 4 * K ≤ k i * u / μ) (τ : ℝ) :
    vertexZoom K σ M k s t μ P τ i u = P i u := by
  rw [vertexZoom, vertexShift_of_ge (by linarith [hS.bump_le]) (h.trans (le_abs_self _)),
    vertexGraph_of_ge (by linarith [hS.bump_le]), sub_self, smul_zero, add_zero]

/-- Outside the small box the velocities are unchanged. -/
theorem IsVertexScale.derivWithin_vertexZoom_of_ge (hS : IsVertexScale r K μ) {i : Fin n}
    {u : ℝ} (h : K ≤ k i * u / μ) (τ : ℝ) :
    derivWithin (vertexZoom K σ M k s t μ P τ i) (Ico 0 ρ) u =
      derivWithin (P i) (Ico 0 ρ) u := by
  have hK := hS.bump_le
  refine EventuallyEq.derivWithin_eq ?_ (hS.vertexZoom_of_ge (by linarith) τ)
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [((continuous_const.mul continuous_id).div_const
    μ).continuousAt.eventually_const_lt
    (show 3 / 4 * K < k i * id u / μ by simp only [id]; linarith)] with x hx
  exact hS.vertexZoom_of_ge hx.le τ

namespace IsLinearVertex

variable (hs : IsVertexStart γ φ ρ R B z k s t)
  (hP : IsLinearVertex γ φ ρ R B z k s t r P Φ) (hS : IsVertexScale r K μ)
include hs hP hS

/-- A parameter inside the small box is in the domain and within `r`. -/
theorem mem_Ico_of_lt {i : Fin n} {u : ℝ} (hu : 0 ≤ u) (h : k i * u / μ < K) :
    u ∈ Ico 0 ρ ∧ k i * u ≤ r := by
  have h1 : k i * u < K * μ := (div_lt_iff₀ hS.width_pos).1 h
  have h2 : k i * u < k i * R := by linarith [hS.le_radius, hP.radius_lt i]
  exact ⟨⟨hu, (lt_of_mul_lt_mul_left h2 (hs.speed_pos i).le).trans hs.lt⟩,
    by linarith [hS.le_radius]⟩

omit hs in
/-- Within `r` the changed curve is the blend, scaled into the box. -/
theorem vertexZoom_of_le {i : Fin n} {u : ℝ} (hu : 0 ≤ u) (h : k i * u ≤ r) (τ : ℝ) :
    vertexZoom K σ M k s t μ P τ i u = z + μ • vertexBlend K σ M s t τ i (k i * u / μ) := by
  rw [vertexZoom, (hP.linear i u hu h).1, vertexBlend, smul_add, smul_smul μ (k i * u / μ),
    mul_div_cancel₀ _ hS.width_pos.ne', smul_smul μ τ, mul_comm μ τ, add_assoc]

/-- Inside the small box the velocity is that of the blend, times the speed. -/
theorem derivWithin_vertexZoom_of_lt (hM : IsFanGraph σ M) {i : Fin n} {u : ℝ} (hu : 0 ≤ u)
    (h : k i * u / μ < K) (τ : ℝ) :
    derivWithin (vertexZoom K σ M k s t μ P τ i) (Ico 0 ρ) u =
      k i • deriv (vertexBlend K σ M s t τ i) (k i * u / μ) := by
  have huρ := (hP.mem_Ico_of_lt hs hS hu h).1
  have hev : vertexZoom K σ M k s t μ P τ i =ᶠ[𝓝[Ico 0 ρ] u]
      fun x => z + μ • vertexBlend K σ M s t τ i (k i * x / μ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (((continuous_const.mul continuous_id).div_const
      μ).continuousAt.eventually_lt_const (show k i * id u / μ < K from h)), self_mem_nhdsWithin]
      with x hx hxI
    exact hP.vertexZoom_of_le hS hxI.1 (hP.mem_Ico_of_lt hs hS hxI.1 hx).2 τ
  have hd : HasDerivAt (fun x => z + μ • vertexBlend K σ M s t τ i (k i * x / μ))
      (μ • ((k i / μ) • deriv (vertexBlend K σ M s t τ i) (k i * u / μ))) u :=
    ((((hM.contDiff_vertexBlend i).differentiable (by simp) _).hasDerivAt.scomp u
      ((((hasDerivAt_id u).const_mul (k i)).div_const μ).congr_deriv (by simp))).const_smul
        μ).const_add z
  rw [hev.derivWithin_eq_of_mem huρ, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 ρ u huρ),
    smul_smul, mul_div_cancel₀ _ hS.width_pos.ne']

/-- Beyond the small box the original curve has `x ≥ K μ`. -/
theorem le_apply_zero {i : Fin n} {u : ℝ} (hu : u ∈ Ico 0 ρ) (h : K ≤ k i * u / μ) :
    K * μ ≤ P i u 0 := by
  have hμ := hS.width_pos
  have hK := hS.bump_le
  set w := K * μ / k i
  have hk := hs.speed_pos i
  have hw : 0 ≤ w := by positivity
  have hwr : k i * w ≤ r := by rw [mul_div_cancel₀ _ hk.ne']; exact hS.le_radius
  have hwu : w ≤ u := by rwa [div_le_iff₀ hk, mul_comm u, ← le_div_iff₀ hμ]
  have h1 : P i w 0 ≤ P i u 0 :=
    (hP.curves.strictMonoOn_zero i).monotoneOn ⟨hw, hwu.trans_lt hu.2⟩ hu hwu
  rw [(hP.linear i w hw hwr).1, mul_div_cancel₀ _ hk.ne'] at h1
  simpa [hs.level] using h1

/-- **The changed edges are vertex curves.** -/
theorem isVertexCurves_vertexZoom (hM : IsFanGraph σ M)
    (hB : ∀ i, ∀ q ∈ Icc 0 K, z + μ • vertexGraph M s t i (vertexShift K σ q) ∈ B)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsVertexCurves γ φ ρ R B (vertexZoom K σ M k s t μ P τ) Φ := by
  have hμ := hS.width_pos
  have hK := hS.bump_le
  have hflat := hS.bump_flat
  set Γ := vertexZoom K σ M k s t μ P τ
  have hq : ∀ i, ∀ u : ℝ, 0 ≤ u → 0 ≤ k i * u / μ := fun i u hu =>
    div_nonneg (mul_nonneg (hs.speed_pos i).le hu) hμ.le
  have hX : ∀ i q, q < K → vertexBlend K σ M s t τ i q 0 < K := fun i q hq => by
    refine (hM.strictMono_vertexBlend_zero hflat hτ i hq).trans_eq ?_
    simp only [hM.vertexBlend_apply_zero,
      foldBump_eq_zero (r := K) (s := K) (by linarith) (le_abs_self K), mul_zero, add_zero]
  have hsplit : ∀ i, ∀ u ∈ Ico 0 ρ, k i * u / μ < K →
      Γ i u = z + μ • vertexBlend K σ M s t τ i (k i * u / μ) := fun i u hu h =>
    hP.vertexZoom_of_le hS hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2 τ
  refine ⟨fun i => ?_, hP.curves.continuousOn, fun i u hu => ?_, fun i u hu => ?_,
    fun i u hu hR => ?_, fun i u hu => ?_, fun i j u hu u' hu' e => ?_, fun i j => ?_,
    fun i j hij a c _ => ?_⟩
  · exact (hP.curves.contDiffOn i).add ((((hM.contDiff_vertexGraph i).comp
      (contDiff_vertexShift.comp ((contDiff_const.mul contDiff_id).div_const μ))).sub
        (((contDiff_const.mul contDiff_id).div_const μ).smul contDiff_const)).const_smul
          (τ * μ)).contDiffOn
  · rcases lt_or_ge (k i * u / μ) K with h | h
    · rw [hP.derivWithin_vertexZoom_of_lt hs hS hM hu.1 h]
      simpa using mul_pos (hs.speed_pos i) (hM.deriv_vertexBlend_zero_pos hflat hτ i _)
    · rw [hS.derivWithin_vertexZoom_of_ge h]
      exact hP.curves.forward i u hu
  · rcases lt_or_ge (k i * u / μ) K with h | h
    · rw [(hP.linear i u hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2).2]
      refine linearIndependent_single_two ?_
      rw [hP.derivWithin_vertexZoom_of_lt hs hS hM hu.1 h]
      simpa using (mul_pos (hs.speed_pos i) (hM.deriv_vertexBlend_zero_pos hflat hτ i _)).ne'
    · rw [hS.derivWithin_vertexZoom_of_ge h]
      exact hP.curves.indep i u hu
  · refine ⟨?_, (hP.curves.eq_of_le i u hu hR).2⟩
    rw [show Γ i u = P i u from hS.vertexZoom_of_ge ?_ τ]
    · exact (hP.curves.eq_of_le i u hu hR).1
    · rw [le_div_iff₀ hμ]
      nlinarith [hP.radius_lt i, hS.le_radius, mul_le_mul_of_nonneg_left hR (hs.speed_pos i).le]
  · rcases lt_or_ge (k i * u / μ) K with h | h
    · have h1 := hs.convex (hP.curves.mem i u hu) (hB i _ ⟨hq i u hu.1, h.le⟩) (sub_nonneg.2 hτ.2)
        hτ.1 (sub_add_cancel 1 τ)
      refine Eq.mp (congrArg (· ∈ B) ?_) h1
      have e : (k i * u) • (!₂[1, s i, t i] : Coords) = μ • (k i * u / μ) • !₂[1, s i, t i] := by
        rw [smul_smul, mul_div_cancel₀ _ hμ.ne']
      rw [hsplit i u ⟨hu.1, hu.2.trans hs.lt⟩ h,
        (hP.linear i u hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2).1, e, vertexBlend]
      module
    · rw [show Γ i u = P i u from hS.vertexZoom_of_ge (by linarith) τ]
      exact hP.curves.mem i u hu
  · have key : ∀ i j, ∀ u ∈ Ico 0 ρ, ∀ u' ∈ Ico 0 ρ, k i * u / μ < K → Γ i u = Γ j u' →
        (i = j ∧ u = u') ∨ (u = 0 ∧ u' = 0) := by
      intro i j u hu u' hu' h e
      rcases lt_or_ge (k j * u' / μ) K with h' | h'
      swap
      · have e0 : Γ i u 0 = Γ j u' 0 := by rw [e]
        rw [hsplit i u hu h, show Γ j u' = P j u' from hS.vertexZoom_of_ge (by linarith) τ]
          at e0
        simp [hs.level] at e0
        nlinarith [hX i _ h, hP.le_apply_zero hs hS hu' h']
      rw [hsplit i u hu h, hsplit j u' hu' h', add_right_inj, smul_right_inj hμ.ne'] at e
      have e0 := congrArg (fun w : Coords => w 0) e
      simp only [hM.vertexBlend_apply_zero] at e0
      have hqq : k i * u / μ = k j * u' / μ :=
        (hM.strictMono_vertexBlend_zero (s := s) (t := t) hflat hτ i).injective
          (by simpa only [hM.vertexBlend_apply_zero] using e0)
      rcases (hq i u hu.1).eq_or_lt with h0 | h0
      · refine .inr ⟨?_, ?_⟩
        · simpa [(hs.speed_pos i).ne', hμ.ne'] using h0.symm
        · simpa [(hs.speed_pos j).ne', hμ.ne'] using (h0.trans hqq).symm
      obtain rfl : i = j := by
        rw [← hqq] at e
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt <;>
          have h1 := hM.vertexBlend_one_lt (t := t) hK hs.strictMono_s hτ h0 hlt <;>
          rw [e] at h1 <;> exact lt_irrefl _ h1
      exact .inl ⟨rfl, by simpa [div_left_inj' hμ.ne', (hs.speed_pos i).ne'] using hqq⟩
    rcases lt_or_ge (k i * u / μ) K with h | h
    · exact key i j u hu u' hu' h e
    rcases lt_or_ge (k j * u' / μ) K with h' | h'
    · exact (key j i u' hu' u hu h' e.symm).imp (fun p => ⟨p.1.symm, p.2.symm⟩) And.symm
    · rw [show Γ i u = P i u from hS.vertexZoom_of_ge (by linarith) τ,
        show Γ j u' = P j u' from hS.vertexZoom_of_ge (by linarith) τ] at e
      exact hP.curves.injOn i j u hu u' hu' e
  · refine ⟨?_, (hP.curves.frame i j).2⟩
    have h0 : ∀ i, Γ i 0 = z + μ • (τ • (!₂[σ, 0, 0] : Coords)) := fun i => by
      rw [hsplit i 0 hs.zero_mem (by simpa using (by linarith : (0 : ℝ) < K))]
      simp only [mul_zero, zero_div]
      rw [hM.vertexBlend_of_le hK (by norm_num)]
      congr 2
      ext l
      fin_cases l <;> simp [hM.apply_zero, hM.apply_one, hM.apply_two, fan_zero]
    rw [h0, h0]
  · intro h0
    have hd : ∀ i, derivWithin (Γ i) (Ico 0 ρ) 0 =
        k i • deriv (vertexBlend K σ M s t τ i) 0 := fun i => by
      rw [hP.derivWithin_vertexZoom_of_lt hs hS hM le_rfl
          (by simpa using (by linarith : (0 : ℝ) < K)),
        mul_zero, zero_div]
    have hy : ∀ i, deriv (vertexBlend K σ M s t τ i) 0 1 = (1 - τ) * s i + τ * strandPos n i :=
      fun i => (hasDerivAt_apply ((hM.contDiff_vertexBlend i).differentiable (by simp)
        (0 : ℝ)).hasDerivAt 1).unique (hM.hasDerivAt_vertexBlend_one hK i)
    have hx : ∀ i, deriv (vertexBlend K σ M s t τ i) 0 0 = 1 := fun i => by
      refine (hasDerivAt_apply ((hM.contDiff_vertexBlend i).differentiable (by simp)
        (0 : ℝ)).hasDerivAt 0).unique ?_
      refine ((hasDerivAt_id (0 : ℝ)).add_const (τ * σ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 4 by norm_num)] with q hq
      rw [hM.vertexBlend_apply_zero, foldBump_eq_one (by linarith) (by
        simp at hq; linarith), mul_one]
      rfl
    rw [hd, hd, (hP.linear j 0 le_rfl (by simpa using hP.radius_pos.le)).2] at h0
    have e0 := congrArg (fun w : Coords => w 0) h0
    have e1 := congrArg (fun w : Coords => w 1) h0
    simp [hx, hy] at e0 e1
    have e2 : (1 - τ) * s i + τ * strandPos n i = (1 - τ) * s j + τ * strandPos n j := by
      refine mul_left_cancel₀ (hs.speed_pos i).ne' ?_
      rw [e1, e0]
      ring
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      linarith [vertexWeights_lt hτ (hs.strictMono_s hlt) (strandPos_lt hlt)]

/-- Right of the box the two changed curves run along each other. -/
theorem runsAlong_vertexZoom (hM : IsFanGraph σ M) (hM' : IsFanGraph σ' M')
    (hagree : ∀ i a, 5 / 2 ≤ a → M i a = M' i a) :
    RunsAlong ρ μ Φ (vertexZoom K σ M k s t μ P 1) (vertexZoom K σ' M' k s t μ P 1) := by
  have hμ := hS.width_pos
  have hK := hS.bump_le
  intro i u hu h3
  have hk := hs.speed_pos i
  rcases lt_or_ge (k i * u / μ) K with h | h
  swap
  · refine ⟨u, hu, ?_, rfl, 1, one_pos, ?_⟩
    · rw [hS.vertexZoom_of_ge (by linarith), hS.vertexZoom_of_ge (by linarith)]
    · rw [hS.derivWithin_vertexZoom_of_ge h, hS.derivWithin_vertexZoom_of_ge h,
        one_smul]
  set q := k i * u / μ
  have hsplit := hP.vertexZoom_of_le (σ := σ) (M := M) hS hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2
  set a := vertexShift K σ q
  have hblend : ∀ {σ : ℝ} {M : Fin n → ℝ → Coords} (q : ℝ),
      vertexBlend K σ M s t 1 i q = vertexGraph M s t i (vertexShift K σ q) := fun q => by
    rw [vertexBlend]
    module
  have ha : 3 < a := by
    rw [hsplit, hblend] at h3
    simp [hM.vertexGraph_apply_zero, hs.level] at h3
    exact (mul_lt_mul_iff_right₀ hμ).1 (by linarith)
  -- the time on the other curve
  have haK : a < K := by
    have h1 := hM.strictMono_vertexBlend_zero (s := s) (t := t) hS.bump_flat
      (right_mem_Icc.2 zero_le_one) i h
    simp only [hblend, hM.vertexGraph_apply_zero,
      vertexShift_of_ge (show (0 : ℝ) < K by linarith) (show 3 / 4 * K ≤ |K| by
        rw [abs_of_pos (by linarith)]; linarith)] at h1
    exact h1
  obtain ⟨q', hq', hq'a⟩ : a ∈ vertexShift K σ' '' Ioo 0 K := by
    refine intermediate_value_Ioo (by linarith) contDiff_vertexShift.continuous.continuousOn
      ⟨?_, ?_⟩
    · rw [vertexShift_of_le (by linarith) (by rw [abs_zero]; linarith), zero_add]
      linarith [le_abs_self σ', hM'.abs_eq]
    · rwa [vertexShift_of_ge (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)]
  set u' := μ * q' / k i
  have hu'q : k i * u' / μ = q' := by
    rw [show k i * u' = μ * q' from mul_div_cancel₀ _ hk.ne', mul_div_cancel_left₀ _ hμ.ne']
  have hu'0 : 0 ≤ u' := div_nonneg (mul_nonneg hμ.le hq'.1.le) hk.le
  obtain ⟨hu'I, hu'r⟩ := hP.mem_Ico_of_lt hs hS hu'0 (hu'q ▸ hq'.2)
  have hev : vertexGraph M s t i =ᶠ[𝓝 a] vertexGraph M' s t i := by
    filter_upwards [eventually_gt_nhds (show 5 / 2 < a by linarith)] with b hb
    rw [vertexGraph, vertexGraph, hagree i b hb.le]
  have hder : ∀ {σ : ℝ} {M : Fin n → ℝ → Coords}, IsFanGraph σ M → ∀ x,
      deriv (vertexBlend K σ M s t 1 i) x =
        deriv (vertexShift K σ) x • deriv (vertexGraph M s t i) (vertexShift K σ x) := by
    intro σ M hM x
    rw [show vertexBlend K σ M s t 1 i = vertexGraph M s t i ∘ vertexShift K σ from funext hblend]
    exact (((hM.contDiff_vertexGraph i).differentiable (by simp) _).hasDerivAt.scomp x
      (contDiff_vertexShift.differentiable (by simp) x).hasDerivAt).deriv
  have hpos : ∀ {σ : ℝ} {M : Fin n → ℝ → Coords}, IsFanGraph σ M → ∀ x,
      0 < deriv (vertexShift K σ) x := by
    intro σ M hM x
    have h1 := hM.deriv_vertexBlend_zero_pos (s := s) (t := t) hS.bump_flat
      (right_mem_Icc.2 zero_le_one) i x
    have h2 : deriv (vertexGraph M s t i) (vertexShift K σ x) 0 = 1 := by
      refine (hasDerivAt_apply ((hM.contDiff_vertexGraph i).differentiable (by simp)
        _).hasDerivAt 0).unique ?_
      simp only [hM.vertexGraph_apply_zero]
      exact hasDerivAt_id _
    rw [hder hM] at h1
    simpa [h2] using h1
  refine ⟨u', hu'I, ?_, ?_, deriv (vertexShift K σ') q' / deriv (vertexShift K σ) q,
    div_pos (hpos hM' q') (hpos hM q), ?_⟩
  · rw [hsplit, hP.vertexZoom_of_le hS hu'0 hu'r, hblend, hblend, hu'q, hq'a]
    exact congrArg (fun m => z + μ • m) hev.self_of_nhds.symm
  · rw [(hP.linear i u' hu'0 hu'r).2, (hP.linear i u hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2).2]
  · rw [hP.derivWithin_vertexZoom_of_lt hs hS hM' hu'0 (hu'q ▸ hq'.2),
      hP.derivWithin_vertexZoom_of_lt hs hS hM hu.1 h, hu'q, hder hM', hder hM, hq'a,
      ← hev.deriv_eq, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [show k i * u / μ = q from rfl]
    field_simp [(hpos hM q).ne']

end IsLinearVertex

/-- The segment to the bent edges at the level `0` consists of the bent edges of all weights. -/
theorem vertexData_zoom (v : ℝ) (P Φ : Fin n → ℝ → Coords) (τ : ℝ) :
    (1 - τ) • ((v, P, Φ) : VertexData n) + τ • (0, vertexZoom K σ M k s t μ P 1, Φ) =
      ((1 - τ) * v, vertexZoom K σ M k s t μ P τ, Φ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (1 - τ) * v + τ * 0 = (1 - τ) * v
    ring
  · funext i u
    show (1 - τ) • P i u + τ • vertexZoom K σ M k s t μ P 1 i u = _
    simp only [vertexZoom]
    module
  · funext i u
    show (1 - τ) • Φ i u + τ • Φ i u = Φ i u
    module

/-- **The two standard positions.**  Straight edges at a small level are joined by a segment of
patches to the model of the vertex on the other side of it. -/
theorem IsLinearVertex.exists_models (hs : IsVertexStart γ φ ρ R B z k s t)
    (hP : IsLinearVertex γ φ ρ R B z k s t r P Φ) (hd : 0 < d) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ Tp Tm, IsVertexModels ρ μ z k Φ Tp Tm ∧
      (∀ m ∈ foldCube, foldBox z μ μ μ m ∈ B) ∧ 8 * μ < d ∧
      VertexStep γ φ ρ R B z d (-μ, P, Φ) (0, Tm, Φ) ∧
      VertexStep γ φ ρ R B z d (μ, P, Φ) (0, Tp, Φ) := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_foldBump_bound
  set K := C + 24 with hKdef
  have hK : 24 ≤ K := by linarith
  have hflat : ∀ q, |deriv (foldBump K) q| < 1 := fun q => by
    nlinarith [(hC K (by linarith) q).2, abs_nonneg (deriv (foldBump K) q)]
  have hin : ∀ F : ℝ → Coords, Continuous F → ∀ S : Set ℝ, IsCompact S →
      ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ q ∈ S, z + μ • F q ∈ B := fun F hF S hS =>
    hS.eventually_forall_of_forall_eventually fun q _ =>
      (continuous_const.add (continuous_fst.smul (hF.comp continuous_snd))).continuousAt
        (x := ((0 : ℝ), q)) |>.preimage_mem_nhds (by simpa using hs.mem_nhds)
  have hcube : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ m ∈ Metric.closedBall (0 : Coords) 9, z + μ • m ∈ B :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun m _ =>
      (continuous_const.add (continuous_fst.smul continuous_snd)).continuousAt
        (x := ((0 : ℝ), m)) |>.preimage_mem_nhds (by simpa using hs.mem_nhds)
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ K * μ ≤ r ∧ 8 * μ < d ∧
      (∀ m ∈ Metric.closedBall (0 : Coords) 9, z + μ • m ∈ B) ∧ ∀ i, μ * (|t i| + 1) < d ∧
      (∀ q ∈ Icc 0 K, z + μ • vertexGraph vertexFront s t i (vertexShift K 1 q) ∈ B) ∧
      ∀ q ∈ Icc 0 K, z + μ • vertexGraph vertexBehind s t i (vertexShift K (-1) q) ∈ B := by
    refine eventually_and.2 ⟨self_mem_nhdsWithin, Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
        (eventually_le_nhds (show K * id 0 < r by simpa using hP.radius_pos))).and
      ((((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
        (eventually_lt_nhds (show (8 : ℝ) * id 0 < d by simpa using hd))).and
      (hcube.and (eventually_all.2 fun i => ?_))))⟩
    exact (((continuous_id.mul continuous_const).tendsto (0 : ℝ)).eventually
      (eventually_lt_nhds (show id (0 : ℝ) * (|t i| + 1) < d by simpa using hd))).and
        ((hin _ ((isFanGraph_vertexFront.contDiff_vertexGraph i).continuous.comp
          contDiff_vertexShift.continuous) _ isCompact_Icc).and
        (hin _ ((isFanGraph_vertexBehind.contDiff_vertexGraph i).continuous.comp
          contDiff_vertexShift.continuous) _ isCompact_Icc))
  filter_upwards [hev] with μ ⟨hμ, hμr, hμd, hμB, hμi⟩
  have hS : IsVertexScale r K μ := ⟨hμ, hK, hflat, hμr⟩
  have hcurP := fun τ hτ => hP.isVertexCurves_vertexZoom hs hS isFanGraph_vertexFront
    (fun i => (hμi i).2.1) (τ := τ) hτ
  have hcurM := fun τ hτ => hP.isVertexCurves_vertexZoom hs hS isFanGraph_vertexBehind
    (fun i => (hμi i).2.2) (τ := τ) hτ
  have hbox : ∀ {σ : ℝ} {M : Fin n → ℝ → Coords}, IsFanGraph σ M → ∀ i u, 0 ≤ u →
      k i * u ≤ 4 * μ → vertexZoom K σ M k s t μ P 1 i u =
        foldBox z μ μ μ (M i (k i * u / μ + σ)) := by
    intro σ M hM i u hu h4
    have h := (div_le_iff₀ hμ).2 h4
    rw [hP.vertexZoom_of_le hS hu (by nlinarith), hM.vertexBlend_of_le hK (by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (hs.speed_pos i).le hu) hμ.le)]; exact h),
      foldBox_eq_smul]
    simp
  have hfar : ∀ {σ : ℝ} {M : Fin n → ℝ → Coords}, IsFanGraph σ M → ∀ i, ∀ u ∈ Ico 0 ρ,
      4 * μ < k i * u → 3 * μ < vertexZoom K σ M k s t μ P 1 i u 0 := by
    intro σ M hM i u hu h4
    rcases lt_or_ge (k i * u / μ) K with h | h
    · rw [hP.vertexZoom_of_le hS hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2]
      have h4' : 4 < k i * u / μ := (lt_div_iff₀ hμ).2 h4
      have h1 := hM.strictMono_vertexBlend_zero (s := s) (t := t) hflat
        (right_mem_Icc.2 zero_le_one) i h4'
      simp only [hM.vertexBlend_apply_zero, foldBump_eq_one (r := K) (s := (4 : ℝ)) (by linarith)
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith), one_mul, mul_one] at h1
      simp [hM.vertexBlend_apply_zero, hs.level]
      nlinarith [neg_abs_le σ, hM.abs_eq]
    · rw [hS.vertexZoom_of_ge (by linarith)]
      nlinarith [hP.le_apply_zero hs hS hu h]
  refine ⟨vertexZoom K 1 vertexFront k s t μ P 1, vertexZoom K (-1) vertexBehind k s t μ P 1,
    ⟨hs.level, hμ, hs.speed_pos, fun i u hu h4 => ?_,
      fun i u hu h4 => ⟨hfar isFanGraph_vertexBehind i u hu h4,
        hfar isFanGraph_vertexFront i u hu h4⟩,
      hP.runsAlong_vertexZoom hs hS isFanGraph_vertexFront isFanGraph_vertexBehind
        fun i a ha => (vertexBehind_eq_vertexFront ha i).symm,
      hP.runsAlong_vertexZoom hs hS isFanGraph_vertexBehind isFanGraph_vertexFront
        fun i a ha => vertexBehind_eq_vertexFront ha i⟩,
    fun m hm => ?_, hμd, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨hI, hr⟩ := hP.mem_Ico_of_lt hs hS hu (i := i)
      (lt_of_le_of_lt ((div_le_iff₀ hμ).2 h4) (by linarith))
    exact ⟨hI.2, (hP.linear i u hu hr).2,
      by rw [hbox isFanGraph_vertexBehind i u hu h4, sub_eq_add_neg],
      hbox isFanGraph_vertexFront i u hu h4⟩
  · rw [foldBox_eq_smul]
    refine hμB m ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← abs_norm m,
      ← abs_of_pos (show (0 : ℝ) < 9 by norm_num), ← sq_le_sq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [hm 0, hm 1, hm 2, abs_nonneg (m 0), abs_nonneg (m 1), abs_nonneg (m 2)]
  · rw [vertexData_zoom]
    have hx : ∀ i, ∀ u ∈ Ico 0 ρ,
        vertexZoom K (-1) vertexBehind k s t μ P τ i u 0 + (1 - τ) * -μ = 0 →
        k i * u / μ = 1 ∧ vertexZoom K (-1) vertexBehind k s t μ P τ i u 2 - z 2 =
          μ * ((1 - τ) * t i + τ * strandPos n i) := by
      intro i u hu e
      rcases lt_or_ge (k i * u / μ) K with h | h
      swap
      · rw [hS.vertexZoom_of_ge (by linarith)] at e
        nlinarith [hP.le_apply_zero hs hS hu h, hτ.1, hτ.2]
      rw [hP.vertexZoom_of_le hS hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2] at e ⊢
      have h1 : k i * u / μ = 1 := by
        refine (isFanGraph_vertexBehind.strictMono_vertexBlend_zero (s := s) (t := t) hflat
          hτ i).injective ?_
        simp only [isFanGraph_vertexBehind.vertexBlend_apply_zero, foldBump_eq_one (r := K)
          (s := (1 : ℝ)) (by linarith) (by rw [abs_one]; linarith)]
        simp [isFanGraph_vertexBehind.vertexBlend_apply_zero, hs.level] at e
        refine mul_left_cancel₀ hμ.ne' ?_
        linarith
      refine ⟨h1, ?_⟩
      rw [h1, isFanGraph_vertexBehind.vertexBlend_of_le hK (by norm_num)]
      simp [vertexBehind, fan_of_one_le, smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ 5 / 2 by norm_num)]
      ring
    refine ⟨hcurM τ hτ, ⟨fun i => ?_, fun i u hu e => ?_,
      fun i j u hu u' hu' e e' e2 => ?_⟩, ?_⟩
    · show vertexZoom K (-1) vertexBehind k s t μ P τ i 0 0 + (1 - τ) * -μ ≠ 0
      rw [hP.vertexZoom_of_le hS le_rfl (by simpa using hP.radius_pos.le)]
      simp [isFanGraph_vertexBehind.vertexBlend_apply_zero, hs.level,
        foldBump_eq_one (r := K) (s := (0 : ℝ)) (by linarith) (by rw [abs_zero]; linarith)]
      nlinarith
    · show |vertexZoom K (-1) vertexBehind k s t μ P τ i u 2 - z 2| < d
      rw [(hx i u ⟨hu.1.le, hu.2⟩ e).2, abs_mul, abs_of_pos hμ]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hμ.le) (hμi i).1
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.2 hτ.2)]
      nlinarith [abs_nonneg (t i), hτ.1, hτ.2, abs_strandPos_lt_one i, abs_nonneg (strandPos n i)]
    · obtain ⟨h1, h2⟩ := hx i u ⟨hu.1.le, hu.2⟩ e
      obtain ⟨h1', h2'⟩ := hx j u' ⟨hu'.1.le, hu'.2⟩ e'
      have hH : (1 - τ) * t i + τ * strandPos n i = (1 - τ) * t j + τ * strandPos n j := by
        refine mul_left_cancel₀ hμ.ne' ?_
        rw [← h2, ← h2']
        exact congrArg (· - z 2) e2
      obtain rfl : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt <;>
          linarith [vertexWeights_lt hτ (hs.strictMono_t hlt) (strandPos_lt hlt)]
      exact ⟨rfl, by simpa [div_left_inj' hμ.ne', (hs.speed_pos i).ne'] using h1.trans h1'.symm⟩
    · show |(1 - τ) * -μ| < d
      rw [abs_mul, abs_neg, abs_of_pos hμ, abs_of_nonneg (sub_nonneg.2 hτ.2)]
      nlinarith [hτ.1]
  · rw [vertexData_zoom]
    have hx : ∀ i, ∀ u ∈ Ico 0 ρ,
        0 < vertexZoom K 1 vertexFront k s t μ P τ i u 0 + (1 - τ) * μ := by
      intro i u hu
      rcases lt_or_ge (k i * u / μ) K with h | h
      swap
      · rw [hS.vertexZoom_of_ge (by linarith)]
        nlinarith [hP.le_apply_zero hs hS hu h, hτ.1, hτ.2]
      rw [hP.vertexZoom_of_le hS hu.1 (hP.mem_Ico_of_lt hs hS hu.1 h).2]
      have h1 := (isFanGraph_vertexFront.strictMono_vertexBlend_zero (s := s) (t := t) hflat
        hτ i).monotone (show 0 ≤ k i * u / μ from
          div_nonneg (mul_nonneg (hs.speed_pos i).le hu.1) hμ.le)
      simp only [isFanGraph_vertexFront.vertexBlend_apply_zero, foldBump_eq_one (r := K)
        (s := (0 : ℝ)) (by linarith) (by rw [abs_zero]; linarith), one_mul, mul_one, zero_add]
        at h1
      simp [isFanGraph_vertexFront.vertexBlend_apply_zero, hs.level]
      nlinarith
    refine ⟨hcurP τ hτ, ⟨fun i => (hx i 0 hs.zero_mem).ne',
      fun i u hu e => absurd e (hx i u ⟨hu.1.le, hu.2⟩).ne',
      fun i j u hu u' _ e => absurd e (hx i u ⟨hu.1.le, hu.2⟩).ne'⟩, ?_⟩
    show |(1 - τ) * μ| < d
    rw [abs_mul, abs_of_pos hμ, abs_of_nonneg (sub_nonneg.2 hτ.2)]
    nlinarith [hτ.1]

end Skein.SLnCut
