/-
The distinct roots in `y` of a holomorphic function of two variables over a punctured disc.
-/
import Canon.Lemmas.PlaneCurve.Branches.Contour
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The distinct roots of a germ

Let `g` be holomorphic in `(x, y)` near the origin and not identically zero on the `y`-axis.  Over
a small punctured disc in `x` the zeros `y` near the origin are the values of a constant number of
local holomorphic functions with distinct values, and they tend to `0` with `x`.  The number is
found as the order of a non-vanishing Hankel determinant of the power sums of the zeros, which are
holomorphic in `x`, so that the points with fewer distinct zeros are isolated.

## Main results

* `PlaneCurve.exists_sheets`.
-/

open Metric Filter Topology Set
open scoped Real Matrix

namespace PlaneCurve

/-- The Hankel matrix of the weighted power sums of fewer than `e` points is singular. -/
theorem det_hankel_eq_zero {Z : Finset ℂ} (m : ℂ → ℕ) {e : ℕ} (h : Z.card < e) :
    (Matrix.of fun i j : Fin e => ∑ b ∈ Z, (m b : ℂ) * b ^ ((i : ℕ) + j)).det = 0 := by
  let V : Matrix Z (Fin e) ℂ := Matrix.of fun b j => (b : ℂ) ^ (j : ℕ)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := V.mulVecLin)
      (by simpa [Module.finrank_pi] using h))
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, funext fun i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hvb : ∑ j : Fin e, b ^ (j : ℕ) * v j = 0 := by
    simpa [V, Matrix.mulVec, dotProduct] using congrFun hv ⟨b, hb⟩
  calc ∑ j : Fin e, (m b : ℂ) * b ^ ((i : ℕ) + j) * v j
      = ((m b : ℂ) * b ^ (i : ℕ)) * ∑ j : Fin e, b ^ (j : ℕ) * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hvb, mul_zero]

/-- The Hankel matrix of the power sums of `e` points with non-zero weights is invertible. -/
theorem det_hankel_ne_zero {Z : Finset ℂ} {m : ℂ → ℕ} {e : ℕ} (h : Z.card = e)
    (hm : ∀ b ∈ Z, 1 ≤ m b) :
    (Matrix.of fun i j : Fin e => ∑ b ∈ Z, (m b : ℂ) * b ^ ((i : ℕ) + j)).det ≠ 0 := by
  let σ : Fin e ≃ Z := (Z.equivFinOfCardEq h).symm
  let V : Matrix (Fin e) (Fin e) ℂ := Matrix.vandermonde fun k => ((σ k : ℂ))
  have hV : (Matrix.of fun i j : Fin e => ∑ b ∈ Z, (m b : ℂ) * b ^ ((i : ℕ) + j)) =
      Vᵀ * Matrix.diagonal (fun k => (m (σ k) : ℂ)) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_coe_sort Z, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    simp [V, Matrix.vandermonde_apply, pow_add]
    ring
  have hdetV : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.2 (Subtype.val_injective.comp σ.injective)
  have hdiag : (Matrix.diagonal fun k => (m (σ k) : ℂ)).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun k _ => Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hm _ (σ k).2))
  rw [hV, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hdetV hdiag) hdetV

section Germ

variable {g g' : ℂ → ℂ → ℂ} {R : ℝ}

/-- Non-vanishing on a compact set of the `y`-line persists near the value of `x`. -/
theorem eventually_forall_ne_zero
    (hc : ContinuousOn (fun z : ℂ × ℂ => g z.1 z.2) (ball 0 R ×ˢ ball 0 R)) {x₀ : ℂ}
    (hx₀ : x₀ ∈ ball (0 : ℂ) R) {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ ball 0 R)
    (h : ∀ y ∈ K, g x₀ y ≠ 0) : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, g x y ≠ 0 :=
  hK.eventually_forall_of_forall_eventually fun y hy =>
    (hc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hx₀, hKR hy⟩)).eventually_ne (h y hy)

/-- The zeros in a disc of the `y`-line, with multiplicities that compute the moments. -/
theorem exists_zeros_moments
    (hg : ∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball (0 : ℂ) R, HasDerivAt (g x) (g' x y) y) {x c : ℂ}
    {η : ℝ} (hx : x ∈ ball (0 : ℂ) R) (hη : 0 ≤ η) (hc : ‖c‖ + η < R)
    (h0 : ∀ y ∈ sphere c η, g x y ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ), (∀ z, z ∈ Z ↔ z ∈ closedBall c η ∧ g x z = 0) ∧
      (∀ b ∈ Z, 1 ≤ m b) ∧ ∀ w : ℂ → ℂ, Differentiable ℂ w →
        (2 * π * Complex.I)⁻¹ * (∮ y in C(c, η), w y * (g' x y / g x y)) =
          ∑ b ∈ Z, (m b : ℂ) * w b := by
  have hsub : ball c (R - ‖c‖) ⊆ ball (0 : ℂ) R := ball_subset_ball' (by simp)
  have hd : DifferentiableOn ℂ (g x) (ball c (R - ‖c‖)) := fun y hy =>
    (hg x hx y (hsub hy)).differentiableAt.differentiableWithinAt
  have hfin := Complex.finite_zeros_closedBall hη (by linarith) hd h0
  obtain ⟨m, hm, hw⟩ := Complex.exists_circleIntegral_mul_logDeriv_eq_sum hη (by linarith)
    hfin.toFinset hd (fun z => hfin.mem_toFinset) h0
  refine ⟨hfin.toFinset, m, fun z => hfin.mem_toFinset, hm, fun w hwd => ?_⟩
  rw [circleIntegral.integral_congr hη (g := fun y => w y * logDeriv (g x) y) fun y hy => ?_,
    hw w hwd.differentiableOn, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  simp only
  rw [logDeriv_apply, (hg x hx y (hsub (sphere_subset_closedBall.trans
    (closedBall_subset_ball (by linarith)) hy))).deriv]

/-- The moments are holomorphic in `x` where no zero meets the circle. -/
theorem differentiableOn_moment
    (hgc : ContinuousOn (fun z : ℂ × ℂ => g z.1 z.2) (ball 0 R ×ˢ ball 0 R))
    (hg'c : ContinuousOn (fun z : ℂ × ℂ => g' z.1 z.2) (ball 0 R ×ˢ ball 0 R))
    (hgx : ∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g · y) (ball 0 R))
    (hg'x : ∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g' · y) (ball 0 R))
    {U : Set ℂ} (hU : IsOpen U) (hUR : U ⊆ ball 0 R) {c : ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hc : ‖c‖ + η < R) (h0 : ∀ x ∈ U, ∀ y ∈ sphere c η, g x y ≠ 0) {w : ℂ → ℂ}
    (hw : Continuous w) :
    DifferentiableOn ℂ
      (fun x => (2 * π * Complex.I)⁻¹ * ∮ y in C(c, η), w y * (g' x y / g x y)) U := by
  have hs : sphere c η ⊆ ball (0 : ℂ) R :=
    sphere_subset_closedBall.trans (closedBall_subset_ball' (by simpa [add_comm] using hc))
  refine (Complex.differentiableOn_circleIntegral_param hU hη ?_ fun y hy => ?_).const_mul _
  · exact (hw.comp continuous_snd).continuousOn.mul
      ((hg'c.mono (prod_mono hUR hs)).div (hgc.mono (prod_mono hUR hs))
        fun z hz => h0 z.1 hz.1 z.2 hz.2)
  · exact (((hg'x y (hs hy)).mono hUR).div ((hgx y (hs hy)).mono hUR)
      fun x hx => h0 x hx y hy).const_mul _

/-- Over a small punctured disc the distinct zeros near the origin form a fixed number of local
holomorphic sheets, and they tend to `0`. -/
theorem exists_sheets
    (hgc : ContinuousOn (fun z : ℂ × ℂ => g z.1 z.2) (ball 0 R ×ˢ ball 0 R))
    (hg'c : ContinuousOn (fun z : ℂ × ℂ => g' z.1 z.2) (ball 0 R ×ˢ ball 0 R))
    (hgx : ∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g · y) (ball 0 R))
    (hg'x : ∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g' · y) (ball 0 R))
    (hg : ∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball (0 : ℂ) R, HasDerivAt (g x) (g' x y) y)
    (hR : 0 < R) (hne : ∀ᶠ y in 𝓝[≠] (0 : ℂ), g 0 y ≠ 0) :
    ∃ (ρ δ : ℝ) (e : ℕ), 0 < ρ ∧ 0 < δ ∧ δ ≤ R ∧ ρ ≤ R ∧ (g 0 0 = 0 → 1 ≤ e) ∧
      (∀ x₀ : ℂ, x₀ ≠ 0 → ‖x₀‖ < δ → ∃ V ∈ 𝓝 x₀, ∃ β : Fin e → ℂ → ℂ,
        (∀ i, DifferentiableOn ℂ (β i) V) ∧ (∀ x ∈ V, Function.Injective (β · x)) ∧
        ∀ x ∈ V, ∀ y, y ∈ ball (0 : ℂ) ρ ∧ g x y = 0 ↔ ∃ i, β i x = y) ∧
      ∀ ρ' > 0, ∃ δ' > 0, ∀ x : ℂ, ‖x‖ < δ' → ∀ y ∈ ball (0 : ℂ) ρ, g x y = 0 → ‖y‖ < ρ' := by
  classical
  obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  set ρ := min d R / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρR : ρ < R := by have := min_le_right d R; linarith [lt_min hd0 hR]
  have hρd : ρ < d := by have := min_le_left d R; linarith [lt_min hd0 hR]
  have hg0 : ∀ y : ℂ, ‖y‖ ≤ ρ → y ≠ 0 → g 0 y ≠ 0 := fun y hy hy0 =>
    hd (by rw [dist_zero_right]; linarith) hy0
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hρR' : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.1 (eventually_forall_ne_zero hgc h0R
    (isCompact_sphere 0 ρ) (sphere_subset_closedBall.trans hρR') fun y hy =>
      hg0 y (by rw [mem_sphere_zero_iff_norm.1 hy])
        (ne_of_mem_sphere hy hρ.ne'))
  set δ₁ := min δ₀ R with hδ₁_def
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hR
  have hU₁ : ball (0 : ℂ) δ₁ ⊆ ball 0 R := ball_subset_ball (min_le_right _ _)
  have hs₁ : ∀ x ∈ ball (0 : ℂ) δ₁, ∀ y ∈ sphere (0 : ℂ) ρ, g x y ≠ 0 := fun x hx =>
    hδ₀' (lt_of_lt_of_le hx (min_le_left _ _))
  set S : ℕ → ℂ → ℂ := fun j x =>
    (2 * π * Complex.I)⁻¹ * ∮ y in C(0, ρ), y ^ j * (g' x y / g x y) with hS_def
  have hSd : ∀ j, DifferentiableOn ℂ (S j) (ball 0 δ₁) := fun j =>
    differentiableOn_moment hgc hg'c hgx hg'x isOpen_ball hU₁ hρ.le (by simpa using hρR) hs₁
      (continuous_pow j)
  choose! Z m hZ hm hmom using fun x (hx : x ∈ ball (0 : ℂ) δ₁) =>
    exists_zeros_moments hg (hU₁ hx) hρ.le (by simpa using hρR) (hs₁ x hx)
  have hSsum : ∀ x ∈ ball (0 : ℂ) δ₁, ∀ j, S j x = ∑ b ∈ Z x, (m x b : ℂ) * b ^ j :=
    fun x hx j => hmom x hx (fun y => y ^ j) (differentiable_pow j)
  have hZball : ∀ x ∈ ball (0 : ℂ) δ₁, ∀ y, y ∈ Z x ↔ y ∈ ball (0 : ℂ) ρ ∧ g x y = 0 := by
    intro x hx y
    rw [hZ x hx]
    refine ⟨fun h => ⟨mem_ball.2 (lt_of_le_of_ne h.1 fun hy => hs₁ x hx y hy h.2), h.2⟩,
      fun h => ⟨ball_subset_closedBall h.1, h.2⟩⟩
  set N := ∑ b ∈ Z 0, m 0 b with hN
  have hδ₁0 : (0 : ℂ) ∈ ball (0 : ℂ) δ₁ := mem_ball_self hδ₁
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.1
    (((hSd 0).continuousOn.continuousAt (isOpen_ball.mem_nhds hδ₁0)).eventually
      (ball_mem_nhds (S 0 0) one_half_pos))
  set δ₃ := min δ₂ δ₁ with hδ₃_def
  have hδ₃ : 0 < δ₃ := lt_min hδ₂ hδ₁
  have hU₃ : ball (0 : ℂ) δ₃ ⊆ ball 0 δ₁ := ball_subset_ball (min_le_right _ _)
  have hcount : ∀ x ∈ ball (0 : ℂ) δ₃, ∑ b ∈ Z x, m x b = N := by
    intro x hx
    have h : dist (S 0 x) (S 0 0) < 1 / 2 := hδ₂' (lt_of_lt_of_le hx (min_le_left _ _))
    simp only [hSsum x (hU₃ hx), hSsum 0 hδ₁0, pow_zero, mul_one, ← Nat.cast_sum] at h
    rw [← hN] at h
    rw [Complex.dist_eq, ← Int.cast_natCast, ← Int.cast_natCast N, ← Int.cast_sub,
      Complex.norm_intCast] at h
    by_contra hne'
    have h1 : (1 : ℤ) ≤ |((∑ b ∈ Z x, m x b : ℕ) : ℤ) - N| :=
      Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne'))
    have : (1 : ℝ) ≤ |((((∑ b ∈ Z x, m x b : ℕ) : ℤ) - N : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast h1
    linarith
  have hcard : ∀ x ∈ ball (0 : ℂ) δ₃, (Z x).card ≤ N := fun x hx =>
    (Finset.card_eq_sum_ones (Z x)).trans_le <| (Finset.sum_le_sum (hm x (hU₃ hx))).trans_eq
      (hcount x hx)
  set P : ℕ → Prop := fun k => ∃ x ∈ ball (0 : ℂ) δ₃, (Z x).card = k with hP
  set e := Nat.findGreatest P N with he
  have hPe : P e := Nat.findGreatest_spec (hcard 0 (mem_ball_self hδ₃))
    ⟨0, mem_ball_self hδ₃, rfl⟩
  have hle : ∀ x ∈ ball (0 : ℂ) δ₃, (Z x).card ≤ e := fun x hx =>
    Nat.le_findGreatest (hcard x hx) ⟨x, hx, rfl⟩
  set D : ℂ → ℂ := fun x => (Matrix.of fun i j : Fin e => S ((i : ℕ) + j) x).det with hD_def
  have hD : ∀ x ∈ ball (0 : ℂ) δ₃, D x ≠ 0 ↔ (Z x).card = e := by
    intro x hx
    simp only [D, hSsum x (hU₃ hx)]
    rcases (hle x hx).lt_or_eq with h | h
    · simp [det_hankel_eq_zero _ h, h.ne]
    · simp [det_hankel_ne_zero h (hm x (hU₃ hx)), h]
  have hDd : DifferentiableOn ℂ D (ball 0 δ₃) := by
    simp only [D, Matrix.det_apply, Matrix.of_apply]
    exact DifferentiableOn.fun_sum fun σ _ =>
      (DifferentiableOn.fun_finsetProd fun i _ => (hSd _).mono hU₃).const_smul _
  obtain ⟨δ, hδ, hδD, hδ₃'⟩ : ∃ δ > 0, (∀ x : ℂ, x ≠ 0 → ‖x‖ < δ → D x ≠ 0) ∧ δ ≤ δ₃ := by
    have han := hDd.analyticOnNhd isOpen_ball
    rcases (han 0 (mem_ball_self hδ₃)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨x, hx, hxe⟩ := hPe
      exact absurd (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball _ _).isPreconnected (mem_ball_self hδ₃)
        (h.filter_mono nhdsWithin_le_nhds).frequently hx) ((hD x hx).2 hxe)
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
      exact ⟨min δ δ₃, lt_min hδ hδ₃, fun x hx0 hx => hδ'
        (by rw [dist_zero_right]; exact lt_of_lt_of_le hx (min_le_left _ _)) hx0, min_le_right _ _⟩
  refine ⟨ρ, δ, e, hρ, hδ, hδ₃'.trans ((min_le_right _ _).trans (min_le_right _ _)), hρR.le,
    fun h00 => ?_, fun x₀ hx₀0 hx₀ => ?_, fun ρ' hρ' => ?_⟩
  · have h0Z : (0 : ℂ) ∈ Z 0 := (hZball 0 hδ₁0 0).2 ⟨mem_ball_self hρ, h00⟩
    exact le_trans (Finset.card_pos.2 ⟨0, h0Z⟩) (hle 0 (mem_ball_self hδ₃))
  · have hx₀₃ : x₀ ∈ ball (0 : ℂ) δ₃ := mem_ball_zero_iff.2 (hx₀.trans_le hδ₃')
    have hx₀R := hU₁ (hU₃ hx₀₃)
    set b : Fin e → ℂ := fun i =>
      ((Z x₀).equivFinOfCardEq ((hD x₀ hx₀₃).1 (hδD x₀ hx₀0 hx₀))).symm i with hb_def
    have hbinj : Function.Injective b := Subtype.val_injective.comp (Equiv.injective _)
    have hbmem : ∀ i, b i ∈ ball (0 : ℂ) ρ ∧ g x₀ (b i) = 0 := fun i =>
      (hZball x₀ (hU₃ hx₀₃) _).1 (Subtype.coe_prop _)
    have hbsurj : ∀ y ∈ ball (0 : ℂ) ρ, g x₀ y = 0 → ∃ i, b i = y := fun y hy hy0 =>
      ⟨_, congrArg Subtype.val (Equiv.symm_apply_apply _
        (⟨y, (hZball x₀ (hU₃ hx₀₃) y).2 ⟨hy, hy0⟩⟩ : Z x₀))⟩
    obtain ⟨η, ⟨hηsep, hηin⟩, hη⟩ : ∃ η : ℝ, ((∀ i j, i ≠ j → η + η < dist (b i) (b j)) ∧
        ∀ i, ‖b i‖ + η < ρ) ∧ 0 < η := by
      refine ((Filter.Eventually.and ?_ ?_).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
      · refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).filter_mono
          nhdsWithin_le_nhds
        rcases eq_or_ne i j with h | h
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · filter_upwards [((continuous_id.add continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
            (eventually_lt_nhds (dist_pos.2 (hbinj.ne h)))] with η hη _ using hη
      · refine (eventually_all.2 fun i => ?_).filter_mono nhdsWithin_le_nhds
        exact ((continuous_const.add continuous_id).tendsto' (0 : ℝ) ‖b i‖ (by simp)).eventually
          (eventually_lt_nhds (mem_ball_zero_iff.1 (hbmem i).1))
    have hsub : ∀ i, closedBall (b i) η ⊆ ball (0 : ℂ) ρ := fun i =>
      closedBall_subset_ball' (by simpa [add_comm] using hηin i)
    have hηR : ∀ i, ‖b i‖ + η < R := fun i => (hηin i).trans hρR
    have hdisj : ∀ i j y, y ∈ closedBall (b i) η → y ∈ closedBall (b j) η → i = j := by
      intro i j y hi hj
      by_contra hij
      have := dist_triangle_right (b i) (b j) y
      linarith [hηsep i j hij, mem_closedBall'.1 hi, mem_closedBall'.1 hj]
    have honly : ∀ i, ∀ y ∈ closedBall (b i) η, g x₀ y = 0 → y = b i := by
      intro i y hy hy0
      obtain ⟨j, rfl⟩ := hbsurj y (hsub i hy) hy0
      rw [hdisj i j (b j) hy (mem_closedBall_self hη.le)]
    have hsne : ∀ i, ∀ y ∈ sphere (b i) η, g x₀ y ≠ 0 := fun i y hy hy0 =>
      ne_of_mem_sphere hy hη.ne' (honly i y (sphere_subset_closedBall hy) hy0)
    set T : Fin e → ℕ → ℂ → ℂ := fun i j x =>
      (2 * π * Complex.I)⁻¹ * ∮ y in C(b i, η), y ^ j * (g' x y / g x y) with hT_def
    choose Z₀ k hZ₀ hk hmom₀ using fun i =>
      exists_zeros_moments hg hx₀R hη.le (hηR i) (hsne i)
    have hZ₀' : ∀ i, Z₀ i = {b i} := fun i => by
      ext y
      rw [hZ₀, Finset.mem_singleton]
      exact ⟨fun h => honly i y h.1 h.2, fun h => by subst h; exact ⟨mem_closedBall_self hη.le, (hbmem i).2⟩⟩
    set n : Fin e → ℕ := fun i => k i (b i) with hn_def
    have hn : ∀ i, 1 ≤ n i := fun i => hk i _ (by simp [hZ₀'])
    have hT₀ : ∀ i, T i 0 x₀ = n i := fun i => by
      have h : T i 0 x₀ = ∑ c ∈ Z₀ i, (k i c : ℂ) * c ^ 0 :=
        hmom₀ i (fun y => y ^ 0) (differentiable_pow 0)
      simpa [hZ₀' i, n] using h
    obtain ⟨W, hWsub, hW, hxW⟩ := _root_.eventually_nhds_iff.1
      (Filter.Eventually.and (isOpen_ball.mem_nhds hx₀₃) (eventually_all.2 fun i => eventually_forall_ne_zero hgc
        hx₀R (isCompact_sphere (b i) η) (sphere_subset_closedBall.trans
          ((hsub i).trans (ball_subset_ball hρR.le))) (hsne i)) :
        ∀ᶠ x in 𝓝 x₀, x ∈ ball (0 : ℂ) δ₃ ∧ ∀ i, ∀ y ∈ sphere (b i) η, g x y ≠ 0)
    have hTd : ∀ i j, DifferentiableOn ℂ (T i j) W := fun i j =>
      differentiableOn_moment hgc hg'c hgx hg'x hW (fun x hx => hU₁ (hU₃ (hWsub x hx).1)) hη.le
        (hηR i) (fun x hx => (hWsub x hx).2 i) (continuous_pow j)
    obtain ⟨V, hVsub, hV, hxV⟩ := _root_.eventually_nhds_iff.1
      (Filter.Eventually.and (hW.mem_nhds hxW) (eventually_all.2 fun i =>
        ((hTd i 0).continuousOn.continuousAt (hW.mem_nhds hxW)).eventually
          (ball_mem_nhds (T i 0 x₀) one_half_pos)) :
        ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ ∀ i, T i 0 x ∈ ball (T i 0 x₀) (1 / 2))
    refine ⟨V, hV.mem_nhds hxV, fun i x => T i 1 x / n i,
      fun i => ((hTd i 1).mono fun x hx => (hVsub x hx).1).div_const _, ?_⟩
    have key : ∀ x ∈ V, ∀ i, ∃ y, T i 1 x / n i = y ∧ y ∈ closedBall (b i) η ∧
        ∀ z, z ∈ closedBall (b i) η ∧ g x z = 0 ↔ z = y := by
      intro x hx
      obtain ⟨hxW', hT⟩ := hVsub x hx
      obtain ⟨hx₃, hxs⟩ := hWsub x hxW'
      choose Zx kx hZx hkx hmomx using fun i =>
        exists_zeros_moments hg (hU₁ (hU₃ hx₃)) hη.le (hηR i) (hxs i)
      have hTx : ∀ i j, T i j x = ∑ c ∈ Zx i, (kx i c : ℂ) * c ^ j := fun i j =>
        hmomx i (fun y => y ^ j) (differentiable_pow j)
      have hsum : ∀ i, ∑ c ∈ Zx i, kx i c = n i := by
        intro i
        have h := mem_ball.1 (hT i)
        simp only [hTx, hT₀, pow_zero, mul_one, ← Nat.cast_sum] at h
        rw [Complex.dist_eq, ← Int.cast_natCast, ← Int.cast_natCast (n i), ← Int.cast_sub,
          Complex.norm_intCast, ← Int.cast_abs] at h
        by_contra hne'
        have h1 : (1 : ℤ) ≤ |((∑ c ∈ Zx i, kx i c : ℕ) : ℤ) - n i| :=
          Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne'))
        have : (1 : ℝ) ≤ ((|((∑ c ∈ Zx i, kx i c : ℕ) : ℤ) - n i| : ℤ) : ℝ) := by exact_mod_cast h1
        linarith
      have hnonempty : ∀ i, (Zx i).Nonempty := fun i =>
        Finset.nonempty_of_sum_ne_zero (f := kx i) (by have := hn i; have := hsum i; omega)
      choose y hy using hnonempty
      have hyZ : ∀ i, y i ∈ Z x := fun i => (hZball x (hU₃ hx₃) _).2
        ⟨hsub i ((hZx i _).1 (hy i)).1, ((hZx i _).1 (hy i)).2⟩
      have hyinj : Function.Injective y := fun i j h =>
        hdisj i j (y i) ((hZx i _).1 (hy i)).1 (h ▸ ((hZx j _).1 (hy j)).1)
      have hyimg : Finset.univ.image y = Z x :=
        Finset.eq_of_subset_of_card_le (fun z hz => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
          exact hyZ i) (by simpa [Finset.card_image_of_injective _ hyinj] using hle x hx₃)
      intro i
      have hsingle : Zx i = {y i} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hy i, fun z hz => ?_⟩
        have hz' := (hZx i z).1 hz
        have : z ∈ Finset.univ.image y := by
          rw [hyimg]
          exact (hZball x (hU₃ hx₃) z).2 ⟨hsub i hz'.1, hz'.2⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
        rw [hdisj i j (y j) hz'.1 ((hZx j _).1 (hy j)).1]
      refine ⟨y i, ?_, ((hZx i _).1 (hy i)).1, fun z => ?_⟩
      · have h1 : kx i (y i) = n i := by simpa [hsingle] using hsum i
        have hn0 : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hn i; omega)
        rw [hTx, hsingle, Finset.sum_singleton, pow_one, h1, mul_div_cancel_left₀ _ hn0]
      · rw [← hZx i z, hsingle, Finset.mem_singleton]
    refine ⟨fun x hx i j hij => ?_, fun x hx y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨y, hy, hymem, -⟩ := key x hx i
      obtain ⟨y', hy', hy'mem, -⟩ := key x hx j
      exact hdisj i j y hymem (by rwa [← hy, show T i 1 x / n i = T j 1 x / n j from hij, hy'])
    · have hx₃ := (hWsub x (hVsub x hx).1).1
      choose z hz hzmem hziff using key x hx
      have hzinj : Function.Injective z := fun i j h => hdisj i j _ (hzmem i) (h ▸ hzmem j)
      have hzimg : Finset.univ.image z = Z x :=
        Finset.eq_of_subset_of_card_le (fun u hu => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
          exact (hZball x (hU₃ hx₃) _).2 ⟨hsub i (hzmem i), ((hziff i _).2 rfl).2⟩)
          (by simpa [Finset.card_image_of_injective _ hzinj] using hle x hx₃)
      have : y ∈ Finset.univ.image z := by
        rw [hzimg]
        exact (hZball x (hU₃ hx₃) y).2 hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨i, hz i⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨z, hz, hzmem, hziff⟩ := key x hx i
      simp only [hz]
      exact ⟨hsub i hzmem, ((hziff z).2 rfl).2⟩
  · have hKR : closedBall (0 : ℂ) ρ \ ball 0 ρ' ⊆ ball 0 R := sdiff_subset.trans hρR'
    obtain ⟨δ', hδ', hδ''⟩ := Metric.eventually_nhds_iff.1 (eventually_forall_ne_zero hgc h0R
      ((isCompact_closedBall (0 : ℂ) ρ).diff isOpen_ball) hKR fun y hy => hg0 y
        (mem_closedBall_zero_iff.1 hy.1) fun h => hy.2 (h ▸ mem_ball_self hρ'))
    refine ⟨δ', hδ', fun x hx y hy hy0 => ?_⟩
    by_contra hy'
    exact hδ'' (by simpa using hx) y ⟨ball_subset_closedBall hy,
      fun h => hy' (mem_ball_zero_iff.1 h)⟩ hy0

end Germ

end PlaneCurve
